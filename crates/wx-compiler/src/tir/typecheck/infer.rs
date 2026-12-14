//! Function-scoped inference variables: a union-find table over
//! `InferVarIdx`, structural unification and deep resolution.
//!
//! A finished body keeps its types as checking stored them, `InferVar`s
//! included, and keeps this table, settled: every variable is bound to a
//! type free of variables, or to `ERROR` once reported unresolved
//! (`flatten`). A reader of a body's types resolves them through it
//! (`Body::resolve_ty`, `TypeFormatter::with_infer`).

use smallvec::SmallVec;
use string_interner::symbol::SymbolU32;

use crate::ast::Ownership;
use crate::diagnostics::TextSpan;
use crate::tir::body::ExprIdx;
use crate::tir::types::{InferVarIdx, Type, TypeIndex, TypeInterner, TypeList};

/// One slot in the union-find table. All three states are mutually exclusive,
/// so one 8-byte enum replaces separate `parent`, `rank`, and `binding` arrays.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
enum InferVarState {
	/// Canonical root of an unresolved equivalence class.
	Unbound { rank: u16 },
	/// Unified with another variable; follow to the root.
	Link(InferVarIdx),
	/// Unified with a non-variable (or compound) type.
	Bound(TypeIndex),
}

/// Why an inference variable was created: what E2003 names if it is still
/// unbound when the body settles.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(in crate::tir) enum InferVarOrigin {
	/// An omitted or `_` generic argument for parameter `name`.
	TypeParam { name: SymbolU32 },
	/// A written `_` in a type annotation or array length.
	Placeholder,
	/// The element type of an empty array literal with no context to give it.
	ArrayElement,
}

#[derive(Clone, Copy)]
pub(super) struct InferVarInfo {
	pub(super) origin: InferVarOrigin,
	pub(super) span: TextSpan,
	pub(super) ty: TypeIndex,
}

/// A check that met an unresolved `InferVar` and waits until the body settles
/// to run once. Never binds any variable.
#[derive(Clone, Copy)]
pub(super) enum PendingCheck {
	/// `expr` held to `expected` (equality through a projection over an
	/// `InferVar`, or an untyped literal waiting for its target type).
	Settle { expr: ExprIdx, expected: TypeIndex },
	/// `ty` must be a `StackValue`, checked at `span`.
	StackValue { ty: TypeIndex, span: TextSpan },
	/// Expression statement whose type was still an `InferVar` when built:
	/// once resolved, must be `()` / `!` / `ERROR` (or report unused value).
	UnusedValue { expr: ExprIdx },
}

/// Per-body inference variable table, indexed directly by `InferVarIdx`.
/// Owned by `BodyBuilder` during checking and moved onto `Body` once settled
/// so consumers can inspect or resolve inference variables lazily on demand.
#[derive(Default)]
pub struct InferenceTable {
	states: Vec<InferVarState>,
	infos: Vec<InferVarInfo>,
}

impl InferenceTable {
	pub fn is_empty(&self) -> bool {
		self.states.is_empty()
	}

	/// Read-only lookup of why `var` was created.
	pub(in crate::tir) fn origin(&self, var: InferVarIdx) -> InferVarOrigin {
		self.infos[usize::from(var)].origin
	}

	/// Read-only lookup of `var`'s bound type, if any. Follows `Link`s without
	/// path compression so it works on `&self` (e.g. for formatting and LSP).
	pub fn get(&self, mut var: InferVarIdx) -> Option<TypeIndex> {
		loop {
			match self.states.get(usize::from(var))? {
				InferVarState::Link(parent) => var = *parent,
				InferVarState::Bound(ty) => return Some(*ty),
				InferVarState::Unbound { .. } => return None,
			}
		}
	}

	/// Read-only shallow resolution of `ty` at the outermost constructor.
	pub fn shallow_resolve_readonly(
		&self,
		types: &TypeInterner,
		mut ty: TypeIndex,
	) -> TypeIndex {
		while let Type::InferVar(var) = *types.resolve(ty) {
			match self.get(var) {
				Some(bound) => ty = bound,
				None => return ty,
			}
		}
		ty
	}

	/// Read-only deep resolution of `ty`, interning substituted compound types
	/// into `types` on demand.
	pub fn resolve_readonly(
		&self,
		types: &mut TypeInterner,
		ty: TypeIndex,
	) -> TypeIndex {
		if self.states.is_empty() || !types.has_infer_var(ty) {
			return ty;
		}
		let ty = self.shallow_resolve_readonly(types, ty);
		if !types.has_infer_var(ty) {
			return ty;
		}
		match *types.resolve(ty) {
			Type::InferVar(_) => ty,
			Type::Tuple { elements } => {
				match self.resolve_list_readonly(types, elements) {
					Some(list) => types.intern_tuple(&list),
					None => ty,
				}
			}
			Type::Struct {
				struct_index,
				type_args,
			} => match self.resolve_list_readonly(types, type_args) {
				Some(list) => types.intern_struct(struct_index, &list),
				None => ty,
			},
			Type::Enum {
				enum_index,
				type_args,
			} => match self.resolve_list_readonly(types, type_args) {
				Some(list) => types.intern_enum(enum_index, &list),
				None => ty,
			},
			Type::Memory {
				memory_index,
				type_args,
			} => match self.resolve_list_readonly(types, type_args) {
				Some(list) => types.intern_memory(memory_index, &list),
				None => ty,
			},
			Type::Global {
				global_index,
				type_args,
			} => match self.resolve_list_readonly(types, type_args) {
				Some(list) => types.intern_global(global_index, &list),
				None => ty,
			},
			Type::Function {
				func_index,
				type_args,
			} => match self.resolve_list_readonly(types, type_args) {
				Some(list) => types.intern_function(func_index, &list),
				None => ty,
			},
			Type::ConstRef {
				constant,
				type_args,
			} => match self.resolve_list_readonly(types, type_args) {
				Some(list) => types.intern_const_ref(constant, &list),
				None => ty,
			},
			Type::Alias { alias, args } => {
				match self.resolve_list_readonly(types, args) {
					Some(list) => types.intern_alias(alias, &list),
					None => ty,
				}
			}
			Type::TypedFuncref { param, result } => {
				let next_param = self.resolve_readonly(types, param);
				let next_result = self.resolve_readonly(types, result);
				if next_param == param && next_result == result {
					ty
				} else {
					types.intern(Type::TypedFuncref {
						param: next_param,
						result: next_result,
					})
				}
			}
			Type::Pointer {
				to,
				memory,
				ownership,
			} => {
				let next_to = self.resolve_readonly(types, to);
				let next_memory = self.resolve_readonly(types, memory);
				if next_to == to && next_memory == memory {
					ty
				} else {
					types.intern(Type::Pointer {
						to: next_to,
						memory: next_memory,
						ownership,
					})
				}
			}
			Type::Slice { of } => {
				let next_of = self.resolve_readonly(types, of);
				if next_of == of {
					ty
				} else {
					types.intern(Type::Slice { of: next_of })
				}
			}
			Type::Singleton { value } => {
				let next_value = self.resolve_readonly(types, value);
				if next_value == value {
					ty
				} else {
					types.intern(Type::Singleton { value: next_value })
				}
			}
			Type::Array { of, length } => {
				let next_of = self.resolve_readonly(types, of);
				let next_length = self.resolve_readonly(types, length);
				if next_of == of && next_length == length {
					ty
				} else {
					types.intern(Type::Array {
						of: next_of,
						length: next_length,
					})
				}
			}
			Type::Error
			| Type::Never
			| Type::ConstInt
			| Type::ConstFloat
			| Type::ConstChar
			| Type::U8
			| Type::I8
			| Type::U16
			| Type::I16
			| Type::U32
			| Type::I32
			| Type::U64
			| Type::I64
			| Type::F32
			| Type::F64
			| Type::Funcref
			| Type::V128
			| Type::Vector { .. }
			| Type::GenericParam { .. }
			| Type::IntValue { .. }
			| Type::CharValue(_) => ty,
		}
	}

	fn resolve_list_readonly(
		&self,
		types: &mut TypeInterner,
		list: TypeList,
	) -> Option<SmallVec<[TypeIndex; 4]>> {
		let len = list.len();
		let mut changed: Option<SmallVec<[TypeIndex; 4]>> = None;
		for index in 0..len {
			let original = types.list(list)[index];
			let next = self.resolve_readonly(types, original);
			if next != original {
				changed.get_or_insert_with(|| {
					SmallVec::from_slice(types.list(list))
				})[index] = next;
			}
		}
		changed
	}

	/// Flattens every settled slot in `self.states` directly to its final,
	/// `InferVar`-free `TypeIndex` (collapsing errors). Called once after
	/// `settle_unbound()` so subsequent `get()` lookups are O(1) and final.
	pub(super) fn flatten(&mut self, types: &mut TypeInterner) {
		for idx in 0..self.states.len() {
			let ty = self.infos[idx].ty;
			let resolved = self.resolve(types, ty);
			let resolved = types.collapse_error(resolved);
			debug_assert!(
				!types.has_infer_var(resolved),
				"settled InferVar still contains an InferVar"
			);
			self.states[idx] = InferVarState::Bound(resolved);
		}
	}

	/// Allocates a fresh unbound inference variable in this body.
	pub(in crate::tir) fn fresh(
		&mut self,
		types: &mut TypeInterner,
		origin: InferVarOrigin,
		span: TextSpan,
	) -> (InferVarIdx, TypeIndex) {
		let var = InferVarIdx::new(
			u32::try_from(self.states.len())
				.expect("inference variables exceeded u32"),
		);
		let ty = types.intern(Type::InferVar(var));
		self.states.push(InferVarState::Unbound { rank: 0 });
		self.infos.push(InferVarInfo { origin, span, ty });
		(var, ty)
	}

	/// Canonical root of `var`, with path compression.
	pub(super) fn find_root(&mut self, var: InferVarIdx) -> InferVarIdx {
		let idx = usize::from(var);
		match self.states[idx] {
			InferVarState::Link(parent) => {
				let root = self.find_root(parent);
				self.states[idx] = InferVarState::Link(root);
				root
			}
			InferVarState::Unbound { .. } | InferVarState::Bound(_) => var,
		}
	}

	/// Follows variable links and bindings at the outermost type constructor.
	/// Returns either a non-`InferVar` type, or the canonical `Unbound` root's
	/// `Type::InferVar`.
	pub(super) fn shallow_resolve(
		&mut self,
		types: &TypeInterner,
		mut ty: TypeIndex,
	) -> TypeIndex {
		while let Type::InferVar(var) = *types.resolve(ty) {
			let root = self.find_root(var);
			let idx = usize::from(root);
			match self.states[idx] {
				InferVarState::Bound(bound) => {
					ty = bound;
				}
				InferVarState::Unbound { .. } => {
					return self.infos[idx].ty;
				}
				InferVarState::Link(_) => {
					unreachable!("find_root returned a Link")
				}
			}
		}
		ty
	}

	/// Replaces every bound `InferVar` anywhere inside `ty` and canonicalizes
	/// any remaining unbound `InferVar` to its root.
	pub(super) fn resolve(
		&mut self,
		types: &mut TypeInterner,
		ty: TypeIndex,
	) -> TypeIndex {
		if !types.has_infer_var(ty) {
			return ty;
		}
		let ty = self.shallow_resolve(types, ty);
		if !types.has_infer_var(ty) {
			return ty;
		}
		match *types.resolve(ty) {
			Type::InferVar(_) => ty,
			Type::Tuple { elements } => {
				match self.resolve_list(types, elements) {
					Some(list) => types.intern_tuple(&list),
					None => ty,
				}
			}
			Type::Struct {
				struct_index,
				type_args,
			} => match self.resolve_list(types, type_args) {
				Some(list) => types.intern_struct(struct_index, &list),
				None => ty,
			},
			Type::Enum {
				enum_index,
				type_args,
			} => match self.resolve_list(types, type_args) {
				Some(list) => types.intern_enum(enum_index, &list),
				None => ty,
			},
			Type::Memory {
				memory_index,
				type_args,
			} => match self.resolve_list(types, type_args) {
				Some(list) => types.intern_memory(memory_index, &list),
				None => ty,
			},
			Type::Global {
				global_index,
				type_args,
			} => match self.resolve_list(types, type_args) {
				Some(list) => types.intern_global(global_index, &list),
				None => ty,
			},
			Type::Function {
				func_index,
				type_args,
			} => match self.resolve_list(types, type_args) {
				Some(list) => types.intern_function(func_index, &list),
				None => ty,
			},
			Type::ConstRef {
				constant,
				type_args,
			} => match self.resolve_list(types, type_args) {
				Some(list) => types.intern_const_ref(constant, &list),
				None => ty,
			},
			Type::Alias { alias, args } => {
				match self.resolve_list(types, args) {
					Some(list) => types.intern_alias(alias, &list),
					None => ty,
				}
			}
			Type::TypedFuncref { param, result } => {
				let next_param = self.resolve(types, param);
				let next_result = self.resolve(types, result);
				if next_param == param && next_result == result {
					ty
				} else {
					types.intern(Type::TypedFuncref {
						param: next_param,
						result: next_result,
					})
				}
			}
			Type::Pointer {
				to,
				memory,
				ownership,
			} => {
				let next_to = self.resolve(types, to);
				let next_memory = self.resolve(types, memory);
				if next_to == to && next_memory == memory {
					ty
				} else {
					types.intern(Type::Pointer {
						to: next_to,
						memory: next_memory,
						ownership,
					})
				}
			}
			Type::Slice { of } => {
				let next_of = self.resolve(types, of);
				if next_of == of {
					ty
				} else {
					types.intern(Type::Slice { of: next_of })
				}
			}
			Type::Singleton { value } => {
				let next_value = self.resolve(types, value);
				if next_value == value {
					ty
				} else {
					types.intern(Type::Singleton { value: next_value })
				}
			}
			Type::Array { of, length } => {
				let next_of = self.resolve(types, of);
				let next_length = self.resolve(types, length);
				if next_of == of && next_length == length {
					ty
				} else {
					types.intern(Type::Array {
						of: next_of,
						length: next_length,
					})
				}
			}
			Type::Error
			| Type::Never
			| Type::ConstInt
			| Type::ConstFloat
			| Type::ConstChar
			| Type::U8
			| Type::I8
			| Type::U16
			| Type::I16
			| Type::U32
			| Type::I32
			| Type::U64
			| Type::I64
			| Type::F32
			| Type::F64
			| Type::Funcref
			| Type::V128
			| Type::Vector { .. }
			| Type::GenericParam { .. }
			| Type::IntValue { .. }
			| Type::CharValue(_) => ty,
		}
	}

	fn resolve_list(
		&mut self,
		types: &mut TypeInterner,
		list: TypeList,
	) -> Option<SmallVec<[TypeIndex; 4]>> {
		let len = list.len();
		let mut changed: Option<SmallVec<[TypeIndex; 4]>> = None;
		for index in 0..len {
			let original = types.list(list)[index];
			let next = self.resolve(types, original);
			if next != original {
				changed.get_or_insert_with(|| {
					SmallVec::from_slice(types.list(list))
				})[index] = next;
			}
		}
		changed
	}

	/// Occurs check: whether `root` (an `Unbound` root) appears anywhere in
	/// `ty` after following current bindings.
	fn occurs(
		&mut self,
		types: &TypeInterner,
		root: InferVarIdx,
		ty: TypeIndex,
	) -> bool {
		if !types.has_infer_var(ty) {
			return false;
		}
		let ty = self.shallow_resolve(types, ty);
		if !types.has_infer_var(ty) {
			return false;
		}
		match *types.resolve(ty) {
			Type::InferVar(var) => self.find_root(var) == root,
			Type::Tuple { elements: list }
			| Type::Struct {
				type_args: list, ..
			}
			| Type::Enum {
				type_args: list, ..
			}
			| Type::Memory {
				type_args: list, ..
			}
			| Type::Global {
				type_args: list, ..
			}
			| Type::Function {
				type_args: list, ..
			}
			| Type::ConstRef {
				type_args: list, ..
			}
			| Type::Alias { args: list, .. } => {
				let items: SmallVec<[TypeIndex; 4]> =
					SmallVec::from_slice(types.list(list));
				items.into_iter().any(|part| self.occurs(types, root, part))
			}
			Type::TypedFuncref { param, result } => {
				self.occurs(types, root, param)
					|| self.occurs(types, root, result)
			}
			Type::Pointer { to, memory, .. } => {
				self.occurs(types, root, to) || self.occurs(types, root, memory)
			}
			Type::Slice { of } => self.occurs(types, root, of),
			Type::Singleton { value } => self.occurs(types, root, value),
			Type::Array { of, length } => {
				self.occurs(types, root, of) || self.occurs(types, root, length)
			}
			_ => false,
		}
	}

	/// Unites two `Unbound` roots by rank.
	fn union_unbound(&mut self, a: InferVarIdx, b: InferVarIdx) {
		let a = self.find_root(a);
		let b = self.find_root(b);
		if a == b {
			return;
		}
		let idx_a = usize::from(a);
		let idx_b = usize::from(b);
		let rank_a = match self.states[idx_a] {
			InferVarState::Unbound { rank } => rank,
			_ => unreachable!("union_unbound called on non-Unbound root"),
		};
		let rank_b = match self.states[idx_b] {
			InferVarState::Unbound { rank } => rank,
			_ => unreachable!("union_unbound called on non-Unbound root"),
		};
		if rank_a < rank_b {
			self.states[idx_a] = InferVarState::Link(b);
		} else if rank_a > rank_b {
			self.states[idx_b] = InferVarState::Link(a);
		} else {
			self.states[idx_a] = InferVarState::Link(b);
			self.states[idx_b] = InferVarState::Unbound { rank: rank_b + 1 };
		}
	}

	/// Binds an `Unbound` root `var` to `ty`, rejecting infinite types.
	fn bind_unbound(
		&mut self,
		types: &TypeInterner,
		var: InferVarIdx,
		ty: TypeIndex,
	) -> bool {
		let root = self.find_root(var);
		if self.occurs(types, root, ty) {
			return false;
		}
		self.states[usize::from(root)] = InferVarState::Bound(ty);
		true
	}

	/// Exact structural unification of two types. Does not report errors;
	/// returns `false` when the shapes disagree or an occurs check fails.
	/// Untyped literal kinds (`ConstInt`, `ConstFloat`, `ConstChar`) are never
	/// bound to an `InferVar`.
	pub(super) fn unify(
		&mut self,
		types: &TypeInterner,
		a: TypeIndex,
		b: TypeIndex,
	) -> bool {
		self.unify_inner(types, a, b, false)
	}

	/// Directed structural unification where `actual` is a value checked
	/// against `expected`: allows an exclusive pointer `M::*T` where a shared
	/// pointer `M::&T` is expected (since `expect` coerces it).
	pub(super) fn unify_from_value(
		&mut self,
		types: &TypeInterner,
		expected: TypeIndex,
		actual: TypeIndex,
	) -> bool {
		self.unify_inner(types, expected, actual, true)
	}

	fn unify_inner(
		&mut self,
		types: &TypeInterner,
		a: TypeIndex,
		b: TypeIndex,
		allow_shared_from_exclusive: bool,
	) -> bool {
		let a = self.shallow_resolve(types, a);
		let b = self.shallow_resolve(types, b);
		if a == b {
			return true;
		}
		if a == TypeIndex::ERROR {
			self.bind_to_error(types, b);
			return true;
		}
		if b == TypeIndex::ERROR {
			self.bind_to_error(types, a);
			return true;
		}
		match (*types.resolve(a), *types.resolve(b)) {
			(Type::InferVar(va), Type::InferVar(vb)) => {
				self.union_unbound(va, vb);
				true
			}
			(Type::InferVar(va), _) => {
				if types.has_const_kind(b) {
					return false;
				}
				self.bind_unbound(types, va, b)
			}
			(_, Type::InferVar(vb)) => {
				if types.has_const_kind(a) {
					return false;
				}
				self.bind_unbound(types, vb, a)
			}
			(Type::Tuple { elements: xs }, Type::Tuple { elements: ys }) => {
				self.unify_lists(types, xs, ys)
			}
			(
				Type::Struct {
					struct_index: sa,
					type_args: xs,
				},
				Type::Struct {
					struct_index: sb,
					type_args: ys,
				},
			) if sa == sb => self.unify_lists(types, xs, ys),
			(
				Type::Enum {
					enum_index: ea,
					type_args: xs,
				},
				Type::Enum {
					enum_index: eb,
					type_args: ys,
				},
			) if ea == eb => self.unify_lists(types, xs, ys),
			(
				Type::Memory {
					memory_index: ma,
					type_args: xs,
				},
				Type::Memory {
					memory_index: mb,
					type_args: ys,
				},
			) if ma == mb => self.unify_lists(types, xs, ys),
			(
				Type::Global {
					global_index: ga,
					type_args: xs,
				},
				Type::Global {
					global_index: gb,
					type_args: ys,
				},
			) if ga == gb => self.unify_lists(types, xs, ys),
			(
				Type::Function {
					func_index: fa,
					type_args: xs,
				},
				Type::Function {
					func_index: fb,
					type_args: ys,
				},
			) if fa == fb => self.unify_lists(types, xs, ys),
			(
				Type::ConstRef {
					constant: ca,
					type_args: xs,
				},
				Type::ConstRef {
					constant: cb,
					type_args: ys,
				},
			) if ca == cb => self.unify_lists(types, xs, ys),
			(
				Type::TypedFuncref {
					param: pa,
					result: ra,
				},
				Type::TypedFuncref {
					param: pb,
					result: rb,
				},
			) => {
				self.unify_inner(types, pa, pb, false)
					&& self.unify_inner(types, ra, rb, false)
			}
			(
				Type::Pointer {
					to: ta,
					memory: ma,
					ownership: oa,
				},
				Type::Pointer {
					to: tb,
					memory: mb,
					ownership: ob,
				},
			) if oa == ob
				|| (allow_shared_from_exclusive
					&& oa == Ownership::Shared
					&& ob == Ownership::Exclusive) =>
			{
				self.unify_inner(types, ta, tb, false)
					&& self.unify_inner(types, ma, mb, false)
			}
			(Type::Slice { of: oa }, Type::Slice { of: ob }) => {
				self.unify_inner(types, oa, ob, false)
			}
			(Type::Singleton { value: va }, Type::Singleton { value: vb }) => {
				self.unify_inner(types, va, vb, false)
			}
			(
				Type::Array { of: oa, length: la },
				Type::Array { of: ob, length: lb },
			) => {
				self.unify_inner(types, oa, ob, false)
					&& self.unify_inner(types, la, lb, false)
			}
			// Projections (`Type::Alias`) are not injective and never unify
			// structurally here; they wait for normalization.
			_ => false,
		}
	}

	fn unify_lists(
		&mut self,
		types: &TypeInterner,
		xs: TypeList,
		ys: TypeList,
	) -> bool {
		if xs.len() != ys.len() {
			return false;
		}
		let xs: SmallVec<[TypeIndex; 4]> = SmallVec::from_slice(types.list(xs));
		let ys: SmallVec<[TypeIndex; 4]> = SmallVec::from_slice(types.list(ys));
		for (x, y) in xs.into_iter().zip(ys) {
			if !self.unify_inner(types, x, y, false) {
				return false;
			}
		}
		true
	}

	/// Binds every `Unbound` variable reachable inside `ty` to
	/// `TypeIndex::ERROR` (poisoning after a reported failure).
	pub(in crate::tir) fn bind_to_error(
		&mut self,
		types: &TypeInterner,
		ty: TypeIndex,
	) {
		if !types.has_infer_var(ty) {
			return;
		}
		let ty = self.shallow_resolve(types, ty);
		if !types.has_infer_var(ty) {
			return;
		}
		match *types.resolve(ty) {
			Type::InferVar(var) => {
				let root = self.find_root(var);
				let idx = usize::from(root);
				if matches!(self.states[idx], InferVarState::Unbound { .. }) {
					self.states[idx] = InferVarState::Bound(TypeIndex::ERROR);
				}
			}
			Type::Tuple { elements: list }
			| Type::Struct {
				type_args: list, ..
			}
			| Type::Enum {
				type_args: list, ..
			}
			| Type::Memory {
				type_args: list, ..
			}
			| Type::Global {
				type_args: list, ..
			}
			| Type::Function {
				type_args: list, ..
			}
			| Type::ConstRef {
				type_args: list, ..
			}
			| Type::Alias { args: list, .. } => {
				let items: SmallVec<[TypeIndex; 4]> =
					SmallVec::from_slice(types.list(list));
				for part in items {
					self.bind_to_error(types, part);
				}
			}
			Type::TypedFuncref { param, result } => {
				self.bind_to_error(types, param);
				self.bind_to_error(types, result);
			}
			Type::Pointer { to, memory, .. } => {
				self.bind_to_error(types, to);
				self.bind_to_error(types, memory);
			}
			Type::Slice { of } => self.bind_to_error(types, of),
			Type::Singleton { value } => self.bind_to_error(types, value),
			Type::Array { of, length } => {
				self.bind_to_error(types, of);
				self.bind_to_error(types, length);
			}
			_ => {}
		}
	}

	/// Returns the `InferVarInfo` of `var`'s canonical root if it is still
	/// `Unbound`, binding it to `TypeIndex::ERROR` so it is reported once.
	pub(super) fn take_unbound_for_error(
		&mut self,
		var: InferVarIdx,
	) -> Option<InferVarInfo> {
		let root = self.find_root(var);
		let idx = usize::from(root);
		if matches!(self.states[idx], InferVarState::Unbound { .. }) {
			self.states[idx] = InferVarState::Bound(TypeIndex::ERROR);
			Some(self.infos[idx])
		} else {
			None
		}
	}

	/// Finds all remaining `Unbound` roots in the body, binds each to
	/// `TypeIndex::ERROR`, and returns their info for E2003 reporting.
	pub(super) fn settle_unbound(&mut self) -> Vec<InferVarInfo> {
		let mut unresolved = Vec::new();
		for idx in 0..self.states.len() {
			if matches!(self.states[idx], InferVarState::Unbound { .. }) {
				self.states[idx] = InferVarState::Bound(TypeIndex::ERROR);
				unresolved.push(self.infos[idx]);
			}
		}
		unresolved
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::tir::decls::StructIdx;

	fn span() -> TextSpan {
		TextSpan::empty_at(crate::diagnostics::TextOffset::ZERO)
	}

	#[test]
	fn union_and_bind_resolve_transitively() {
		let mut types = TypeInterner::for_tests();
		let mut table = InferenceTable::default();
		let (_, a) =
			table.fresh(&mut types, InferVarOrigin::Placeholder, span());
		let (_, b) =
			table.fresh(&mut types, InferVarOrigin::Placeholder, span());
		let (_, c) =
			table.fresh(&mut types, InferVarOrigin::Placeholder, span());

		assert!(table.unify(&types, a, b));
		assert!(table.unify(&types, b, c));
		assert!(table.unify(&types, c, TypeIndex::U32));

		assert_eq!(table.resolve(&mut types, a), TypeIndex::U32);
		assert_eq!(table.resolve(&mut types, b), TypeIndex::U32);
		assert_eq!(table.resolve(&mut types, c), TypeIndex::U32);
	}

	#[test]
	fn occurs_check_rejects_infinite_type() {
		let mut types = TypeInterner::for_tests();
		let mut table = InferenceTable::default();
		let (_, a) =
			table.fresh(&mut types, InferVarOrigin::Placeholder, span());
		let wrap_a = types.intern_struct(StructIdx::new(0), &[a]);
		assert!(!table.unify(&types, a, wrap_a));
	}

	#[test]
	fn settle_unbound_reports_each_equivalence_class_once() {
		let mut types = TypeInterner::for_tests();
		let mut table = InferenceTable::default();
		let (_, a) =
			table.fresh(&mut types, InferVarOrigin::Placeholder, span());
		let (_, b) =
			table.fresh(&mut types, InferVarOrigin::Placeholder, span());
		let (_, c) =
			table.fresh(&mut types, InferVarOrigin::Placeholder, span());

		assert!(table.unify(&types, a, b));
		let unresolved = table.settle_unbound();
		assert_eq!(unresolved.len(), 2);
		assert_eq!(table.resolve(&mut types, a), TypeIndex::ERROR);
		assert_eq!(table.resolve(&mut types, b), TypeIndex::ERROR);
		assert_eq!(table.resolve(&mut types, c), TypeIndex::ERROR);
	}

	#[test]
	fn const_kind_does_not_bind_infer_var() {
		let mut types = TypeInterner::for_tests();
		let mut table = InferenceTable::default();
		let (_, a) =
			table.fresh(&mut types, InferVarOrigin::Placeholder, span());
		assert!(!table.unify(&types, a, TypeIndex::CONST_INT));
		assert!(!table.unify(&types, TypeIndex::CONST_FLOAT, a));
		assert!(!table.unify(&types, a, TypeIndex::CONST_CHAR));
	}
}
