//! Per-instance incremental MIR lowering and Wasm assembly (Phase 3).
//!
//! Each monomorphized function instance ([`InstanceKey`], interned as a 4-byte
//! [`InstanceId`]) is lowered independently to a self-contained
//! [`LoweredFunction`]. Its `mir::Code` contains **no global `FunctionId`s**:
//! every `ExprKind::Call { function: FunctionId(i), .. }` indexes into that
//! function's own `callees: Box<[InstanceId]>` table.
//!
//! Consequently:
//! - Editing `helper`'s body only re-lowers `helper`; callers of `helper`
//!   stay Green and reuse their cached [`LoweredFunction`] verbatim.
//! - Linking (`Database::assemble_mir`) collects exported root instances,
//!   walks their `callees` transitively, assigns dense `mir::FunctionId`s,
//!   remaps each `Call` node via `ExprKind::items_mut`, and hands the
//!   resulting `mir::MIR` directly to [`crate::backend::emit`].

use rustc_hash::FxHashMap;

use crate::index::index_newtype;
use crate::mir::{
	self, BinaryOp, Body, CompareOp, ConvertOp, ExprKind, FunctionFlags,
	LoadAccess, Mutability, StoreAccess, UnaryOp, ValueType,
};

use super::fingerprint::{
	Fingerprint, StableHash, StableHasher, StableHashingContext,
};
use super::ids::{DefId, DefInterner};
use super::types::{TypeId, TypeInterner};

index_newtype!(InstanceId);

/// Canonical identity of one monomorphized function instance.
#[derive(Clone, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct InstanceKey {
	pub def: DefId,
	pub args: Box<[TypeId]>,
}

/// Append-only interner for [`InstanceKey`] -> [`InstanceId`] with precomputed
/// 128-bit [`Fingerprint`]s.
pub struct InstanceInterner {
	keys: Vec<InstanceKey>,
	fingerprints: Vec<Fingerprint>,
	map: FxHashMap<InstanceKey, InstanceId>,
}

impl InstanceInterner {
	pub fn new() -> Self {
		Self {
			keys: Vec::new(),
			fingerprints: Vec::new(),
			map: FxHashMap::default(),
		}
	}

	pub fn intern(
		&mut self,
		key: InstanceKey,
		defs: &DefInterner,
		types: &TypeInterner,
	) -> InstanceId {
		if let Some(&id) = self.map.get(&key) {
			return id;
		}
		let mut h = StableHasher::new();
		let def_fp = defs.fingerprint(key.def);
		h.write_u64(def_fp.0);
		h.write_u64(def_fp.1);
		h.write_len(key.args.len());
		for &arg in &key.args {
			let ty_fp = types.fingerprint(arg);
			h.write_u64(ty_fp.0);
			h.write_u64(ty_fp.1);
		}
		let fp = h.finish();

		let id = InstanceId::new(
			u32::try_from(self.keys.len()).expect("instance count exceeds u32"),
		);
		self.keys.push(key.clone());
		self.fingerprints.push(fp);
		self.map.insert(key, id);
		id
	}

	#[inline]
	pub fn key(&self, id: InstanceId) -> &InstanceKey {
		&self.keys[usize::from(id)]
	}

	#[inline]
	pub fn fingerprint(&self, id: InstanceId) -> Fingerprint {
		self.fingerprints[usize::from(id)]
	}

	pub(super) fn keys(&self) -> &[InstanceKey] {
		&self.keys
	}
}

/// Self-contained, position-independent lowered MIR for one function instance.
#[derive(Clone)]
pub struct LoweredFunction {
	pub params: Box<[ValueType]>,
	pub result: ValueType,
	pub flags: FunctionFlags,
	/// Per-function callee table: `ExprKind::Call { function: FunctionId(i), .. }`
	/// inside `code.body` refers to `callees[i]`.
	pub callees: Box<[InstanceId]>,
	pub code: mir::Code,
}

/// Reason a package could not be lowered or emitted to Wasm.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum LowerError {
	BackendEmitFailed,
}

impl LoweredFunction {
	/// Computes a deterministic 128-bit fingerprint of this lowered function,
	/// independent of interner insertion order and global `FunctionId`s.
	pub fn fingerprint(
		&self,
		instances: &InstanceInterner,
		ctx: &StableHashingContext<'_>,
	) -> Fingerprint {
		let mut h = StableHasher::new();
		h.write_len(self.params.len());
		for &p in &self.params {
			hash_value_type(p, &mut h);
		}
		hash_value_type(self.result, &mut h);
		h.write_bool(self.flags.contains(FunctionFlags::INLINE));

		h.write_len(self.callees.len());
		for &callee in &self.callees {
			instances.fingerprint(callee).stable_hash(ctx, &mut h);
		}

		h.write_len(self.code.locals.len());
		for local in &self.code.locals {
			hash_value_type(local.ty, &mut h);
			h.write_discriminant(match local.mutability {
				Mutability::Mutable => 0,
				Mutability::Immutable => 1,
			});
		}
		h.write_u32(self.code.label_count);
		h.write_u32(u32::from(self.code.root));
		hash_body(&self.code.body, &mut h);
		h.finish()
	}
}

fn hash_value_type(ty: ValueType, h: &mut StableHasher) {
	match ty {
		ValueType::I32 => h.write_discriminant(0),
		ValueType::I64 => h.write_discriminant(1),
		ValueType::F32 => h.write_discriminant(2),
		ValueType::F64 => h.write_discriminant(3),
		ValueType::Unit => h.write_discriminant(4),
		ValueType::Never => h.write_discriminant(5),
		ValueType::Aggregate { signature } => {
			h.write_discriminant(6);
			h.write_u32(u32::from(signature));
		}
	}
}

fn hash_body(body: &Body, h: &mut StableHasher) {
	let len = body.len();
	h.write_len(len);
	for i in 0..len {
		let id = mir::ExprId::new(i as u32);
		hash_value_type(body.ty(id), h);
		hash_expr_kind(body.kind(id), body, h);
	}
}

fn hash_expr_list(list: mir::ExprList, body: &Body, h: &mut StableHasher) {
	let items = body.list(list);
	h.write_len(items.len());
	for &id in items {
		h.write_u32(u32::from(id));
	}
}

fn hash_expr_kind(kind: ExprKind, body: &Body, h: &mut StableHasher) {
	match kind {
		ExprKind::Noop => h.write_discriminant(0),
		ExprKind::Unreachable => h.write_discriminant(1),
		ExprKind::Int { value } => {
			h.write_discriminant(2);
			h.write_u64(value as u64);
		}
		ExprKind::Float { value } => {
			h.write_discriminant(3);
			h.write_u64(value.to_bits());
		}
		ExprKind::LocalGet { local } => {
			h.write_discriminant(4);
			h.write_u32(u32::from(local));
		}
		ExprKind::LocalSet { local, value } => {
			h.write_discriminant(5);
			h.write_u32(u32::from(local));
			h.write_u32(u32::from(value));
		}
		ExprKind::Values { values } => {
			h.write_discriminant(6);
			hash_expr_list(values, body, h);
		}
		ExprKind::SetLocals { targets, value } => {
			h.write_discriminant(7);
			let ts = body.targets(targets);
			h.write_len(ts.len());
			for &t in ts {
				match t {
					None => h.write_discriminant(0),
					Some(l) => {
						h.write_discriminant(1);
						h.write_u32(u32::from(l));
					}
				}
			}
			h.write_u32(u32::from(value));
		}
		ExprKind::Global { id } => {
			h.write_discriminant(8);
			h.write_u32(u32::from(id));
		}
		ExprKind::GlobalSet { id, value } => {
			h.write_discriminant(9);
			h.write_u32(u32::from(id));
			h.write_u32(u32::from(value));
		}
		ExprKind::Unary { op, value } => {
			h.write_discriminant(10);
			h.write_discriminant(match op {
				UnaryOp::Eqz => 0,
				UnaryOp::Neg => 1,
				UnaryOp::Abs => 2,
				UnaryOp::Sqrt => 3,
				UnaryOp::Floor => 4,
				UnaryOp::Ceil => 5,
				UnaryOp::Trunc => 6,
				UnaryOp::Nearest => 7,
			});
			h.write_u32(u32::from(value));
		}
		ExprKind::Binary { op, lhs, rhs } => {
			h.write_discriminant(11);
			h.write_discriminant(match op {
				BinaryOp::Add => 0,
				BinaryOp::Sub => 1,
				BinaryOp::Mul => 2,
				BinaryOp::And => 3,
				BinaryOp::Or => 4,
				BinaryOp::Xor => 5,
				BinaryOp::Shl => 6,
				BinaryOp::ShrS => 7,
				BinaryOp::ShrU => 8,
				BinaryOp::DivS => 9,
				BinaryOp::DivU => 10,
				BinaryOp::RemS => 11,
				BinaryOp::RemU => 12,
				BinaryOp::Div => 13,
				BinaryOp::Min => 14,
				BinaryOp::Max => 15,
				BinaryOp::Copysign => 16,
			});
			h.write_u32(u32::from(lhs));
			h.write_u32(u32::from(rhs));
		}
		ExprKind::Compare { op, lhs, rhs } => {
			h.write_discriminant(12);
			h.write_discriminant(match op {
				CompareOp::Eq => 0,
				CompareOp::Ne => 1,
				CompareOp::LtS => 2,
				CompareOp::LtU => 3,
				CompareOp::LeS => 4,
				CompareOp::LeU => 5,
				CompareOp::GtS => 6,
				CompareOp::GtU => 7,
				CompareOp::GeS => 8,
				CompareOp::GeU => 9,
				CompareOp::Lt => 10,
				CompareOp::Le => 11,
				CompareOp::Gt => 12,
				CompareOp::Ge => 13,
			});
			h.write_u32(u32::from(lhs));
			h.write_u32(u32::from(rhs));
		}
		ExprKind::Convert { op, value } => {
			h.write_discriminant(13);
			h.write_discriminant(match op {
				ConvertOp::ExtendS => 0,
				ConvertOp::ExtendU => 1,
				ConvertOp::Wrap => 2,
				ConvertOp::TruncS => 3,
				ConvertOp::TruncU => 4,
				ConvertOp::ConvertS => 5,
				ConvertOp::ConvertU => 6,
				ConvertOp::Promote => 7,
				ConvertOp::Demote => 8,
				ConvertOp::Reinterpret => 9,
			});
			h.write_u32(u32::from(value));
		}
		ExprKind::Sequence { statements } => {
			h.write_discriminant(14);
			hash_expr_list(statements, body, h);
		}
		ExprKind::Block { label, statements } => {
			h.write_discriminant(15);
			h.write_u32(u32::from(label));
			hash_expr_list(statements, body, h);
		}
		ExprKind::Loop {
			label,
			signature,
			params,
			entry,
			body: loop_body,
		} => {
			h.write_discriminant(16);
			h.write_u32(u32::from(label));
			h.write_u32(u32::from(signature));
			h.write_u32(u32::from(params));
			h.write_u32(u32::from(entry));
			h.write_u32(u32::from(loop_body));
		}
		ExprKind::Break { label, value } => {
			h.write_discriminant(17);
			h.write_u32(u32::from(label));
			hash_opt_expr(value, h);
		}
		ExprKind::Continue { label, value } => {
			h.write_discriminant(18);
			h.write_u32(u32::from(label));
			hash_opt_expr(value, h);
		}
		ExprKind::Return { value } => {
			h.write_discriminant(19);
			hash_opt_expr(value, h);
		}
		ExprKind::IfElse {
			condition,
			then,
			otherwise,
		} => {
			h.write_discriminant(20);
			h.write_u32(u32::from(condition));
			h.write_u32(u32::from(then));
			hash_opt_expr(otherwise, h);
		}
		ExprKind::Switch {
			selector,
			cases,
			default,
		} => {
			h.write_discriminant(21);
			h.write_u32(u32::from(selector));
			let cs = body.cases(cases);
			h.write_len(cs.len());
			for c in cs {
				h.write_u64(c.value as u64);
				h.write_u32(u32::from(c.body));
			}
			hash_opt_expr(default, h);
		}
		ExprKind::Call { function, args } => {
			h.write_discriminant(22);
			h.write_u32(u32::from(function));
			hash_expr_list(args, body, h);
		}
		ExprKind::Drop { value } => {
			h.write_discriminant(23);
			h.write_u32(u32::from(value));
		}
		ExprKind::DataEnd { memory } => {
			h.write_discriminant(24);
			h.write_u32(u32::from(memory));
		}
		ExprKind::MemoryIndex { memory } => {
			h.write_discriminant(25);
			h.write_u32(u32::from(memory));
		}
		ExprKind::MemorySize { memory } => {
			h.write_discriminant(26);
			h.write_u32(u32::from(memory));
		}
		ExprKind::MemoryGrow { memory, delta } => {
			h.write_discriminant(27);
			h.write_u32(u32::from(memory));
			h.write_u32(u32::from(delta));
		}
		ExprKind::MemoryFill {
			memory,
			dst,
			value,
			len,
		} => {
			h.write_discriminant(28);
			h.write_u32(u32::from(memory));
			h.write_u32(u32::from(dst));
			h.write_u32(u32::from(value));
			h.write_u32(u32::from(len));
		}
		ExprKind::MemoryCopy {
			dst_memory,
			src_memory,
			dst,
			src,
			len,
		} => {
			h.write_discriminant(29);
			h.write_u32(u32::from(dst_memory));
			h.write_u32(u32::from(src_memory));
			h.write_u32(u32::from(dst));
			h.write_u32(u32::from(src));
			h.write_u32(u32::from(len));
		}
		ExprKind::PointerLoad {
			pointer,
			offset,
			memory,
			access,
		} => {
			h.write_discriminant(30);
			h.write_u32(u32::from(pointer));
			h.write_u32(offset);
			h.write_u32(u32::from(memory));
			h.write_discriminant(match access {
				LoadAccess::I8S => 0,
				LoadAccess::I8U => 1,
				LoadAccess::I16S => 2,
				LoadAccess::I16U => 3,
				LoadAccess::I32 => 4,
				LoadAccess::I64 => 5,
				LoadAccess::F32 => 6,
				LoadAccess::F64 => 7,
			});
		}
		ExprKind::PointerStore {
			pointer,
			value,
			offset,
			memory,
			access,
		} => {
			h.write_discriminant(31);
			h.write_u32(u32::from(pointer));
			h.write_u32(u32::from(value));
			h.write_u32(offset);
			h.write_u32(u32::from(memory));
			h.write_discriminant(match access {
				StoreAccess::I8 => 0,
				StoreAccess::I16 => 1,
				StoreAccess::I32 => 2,
				StoreAccess::I64 => 3,
				StoreAccess::F32 => 4,
				StoreAccess::F64 => 5,
			});
		}
		ExprKind::StaticPointer { entry, offset } => {
			h.write_discriminant(32);
			h.write_u32(u32::from(entry));
			h.write_u32(offset);
		}
	}
}

fn hash_opt_expr(expr: Option<mir::ExprId>, h: &mut StableHasher) {
	match expr {
		None => h.write_discriminant(0),
		Some(id) => {
			h.write_discriminant(1);
			h.write_u32(u32::from(id));
		}
	}
}

// --- Per-instance MIR lowering & whole-package linking ---

use string_interner::symbol::SymbolU32;

use crate::ast::{
	self, BinaryOp as AstBinaryOp, BlockId, Branch, ExprId as AstExprId,
	Expression, GenericArgument, ImplItem, Item, PathSegment, Pattern,
	Statement, TraitItem, UnaryOp as AstUnaryOp,
};
use crate::mir::references::ItemRef;

use super::db::Database;
use super::file_decls::{AstDefLoc, ExportDecl};
use super::ids::{DefKind, FileId, PackageId};
use super::impls::ImplBucketKey;
use super::module_tree::FileModule;
use super::resolve::NameResolution;
use super::signatures::ItemSignature;

struct LowerCtx {
	file: FileId,
	scope: DefId,
	package: PackageId,
	type_env: Vec<(SymbolU32, TypeId)>,
	locals: Vec<mir::Local>,
	local_bindings: Vec<(SymbolU32, mir::LocalIndex, TypeId)>,
	callees: Vec<InstanceId>,
	callee_map: FxHashMap<InstanceId, mir::FunctionId>,
	body: Body,
	fn_return_ty: TypeId,
}

impl LowerCtx {
	fn intern_callee(&mut self, inst: InstanceId) -> mir::FunctionId {
		if let Some(&id) = self.callee_map.get(&inst) {
			return id;
		}
		let id = mir::FunctionId::new(self.callees.len() as u32);
		self.callees.push(inst);
		self.callee_map.insert(inst, id);
		id
	}

	fn alloc_local(
		&mut self,
		ty: ValueType,
		mutability: Mutability,
	) -> mir::LocalIndex {
		let idx = mir::LocalIndex::new(self.locals.len() as u32);
		self.locals.push(mir::Local { ty, mutability });
		idx
	}
}

fn type_id_to_value_type(ty: TypeId) -> ValueType {
	match ty {
		TypeId::U8
		| TypeId::I8
		| TypeId::U16
		| TypeId::I16
		| TypeId::U32
		| TypeId::I32
		| TypeId::CONST_INT
		| TypeId::CONST_CHAR => ValueType::I32,
		TypeId::U64 | TypeId::I64 => ValueType::I64,
		TypeId::F32 => ValueType::F32,
		TypeId::F64 | TypeId::CONST_FLOAT => ValueType::F64,
		TypeId::NEVER => ValueType::Never,
		_ => ValueType::Unit,
	}
}

fn is_unsigned_int(ty: TypeId) -> bool {
	matches!(ty, TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64)
}

fn is_float_type(ty: TypeId) -> bool {
	matches!(ty, TypeId::F32 | TypeId::F64 | TypeId::CONST_FLOAT)
}

fn is_int_type(ty: TypeId) -> bool {
	matches!(
		ty,
		TypeId::U8
			| TypeId::I8
			| TypeId::U16
			| TypeId::I16
			| TypeId::U32
			| TypeId::I32
			| TypeId::U64
			| TypeId::I64
	)
}

impl Database {
	pub(super) fn compute_lower_function(
		&mut self,
		instance: InstanceId,
	) -> LoweredFunction {
		let key = self.instances.key(instance).clone();
		let def = key.def;
		let empty_lowered = || {
			let mut body = Body::default();
			let root = body.push(ExprKind::Noop, ValueType::Unit);
			LoweredFunction {
				params: Box::new([]),
				result: ValueType::Unit,
				flags: FunctionFlags::empty(),
				callees: Box::new([]),
				code: mir::Code {
					locals: Vec::new(),
					label_count: 0,
					body,
					root,
				},
			}
		};

		let Some((file, file_root)) = self.backing_file_of(def) else {
			return empty_lowered();
		};
		self.ensure_ast_id_map(file, file_root);
		let Some(loc) = self.file_decls[&(file, file_root)]
			.value
			.1
			.as_ref()
			.and_then(|map| map.get(def))
		else {
			return empty_lowered();
		};

		let scope = self.lexical_scope_of(def);
		let package = self.package_of(def);
		let sig = self.signature(def).signature.clone();
		let ItemSignature::Function {
			generic_params,
			params,
			return_type,
		} = sig
		else {
			return empty_lowered();
		};

		let mut type_env = Vec::with_capacity(generic_params.len());
		for (idx, &gp_name) in generic_params.iter().enumerate() {
			if let Some(&arg_ty) = key.args.get(idx) {
				type_env.push((gp_name, arg_ty));
			}
		}

		let sub_return_ty =
			self.substitute_call_type(return_type, None, def, &key.args);
		let result_vt = type_id_to_value_type(sub_return_ty);

		let mut ctx = LowerCtx {
			file,
			scope,
			package,
			type_env,
			locals: Vec::new(),
			local_bindings: Vec::new(),
			callees: Vec::new(),
			callee_map: FxHashMap::default(),
			body: Body::default(),
			fn_return_ty: sub_return_ty,
		};

		let mut param_vts = Vec::with_capacity(params.len());
		for p in &params {
			let p_ty = self.substitute_call_type(p.ty, None, def, &key.args);
			let vt = type_id_to_value_type(p_ty);
			if vt.is_scalar() {
				param_vts.push(vt);
				let mutability = if p.is_mut {
					Mutability::Mutable
				} else {
					Mutability::Immutable
				};
				let local_idx = ctx.alloc_local(vt, mutability);
				ctx.local_bindings.push((p.name, local_idx, p_ty));
			}
		}

		let block_id = match loc {
			AstDefLoc::Item(item_id) => {
				match self.parsed[&file].value.ast.item(item_id) {
					Item::Function { block, .. } => Some(block),
					_ => None,
				}
			}
			AstDefLoc::ImplItem(id) => {
				match self.parsed[&file].value.ast.impl_item(id) {
					ImplItem::Function { block, .. } => Some(block),
					_ => None,
				}
			}
			AstDefLoc::TraitItem(id) => {
				match self.parsed[&file].value.ast.trait_item(id) {
					TraitItem::Function { body, .. } => body,
					_ => None,
				}
			}
			_ => None,
		};

		let root = match block_id {
			Some(block) => self.lower_block(&mut ctx, block, sub_return_ty).0,
			None => ctx.body.push(ExprKind::Unreachable, ValueType::Never),
		};

		LoweredFunction {
			params: param_vts.into_boxed_slice(),
			result: result_vt,
			flags: FunctionFlags::empty(),
			callees: ctx.callees.into_boxed_slice(),
			code: mir::Code {
				locals: ctx.locals,
				label_count: 0,
				body: ctx.body,
				root,
			},
		}
	}

	fn lower_block(
		&mut self,
		ctx: &mut LowerCtx,
		block_id: BlockId,
		expected_ty: TypeId,
	) -> (mir::ExprId, TypeId) {
		let saved_locals = ctx.local_bindings.len();
		let block = self.parsed[&ctx.file].value.ast.block(block_id);
		let stmts: Vec<_> = self.parsed[&ctx.file]
			.value
			.ast
			.list(block.statements)
			.to_vec();

		let mut lowered_stmts = Vec::with_capacity(stmts.len() + 1);
		for stmt_id in stmts {
			match self.parsed[&ctx.file].value.ast.statement(stmt_id) {
				Statement::Expression(expr) => {
					let (mir_expr, _) =
						self.lower_expr(ctx, expr, TypeId::INFER);
					let vt = ctx.body.ty(mir_expr);
					if vt.is_scalar() {
						let dropped = ctx.body.push(
							ExprKind::Drop { value: mir_expr },
							ValueType::Unit,
						);
						lowered_stmts.push(dropped);
					} else {
						lowered_stmts.push(mir_expr);
					}
				}
				Statement::LocalDefinition { pattern, ty, value } => {
					let mut sig_errors = Vec::new();
					let ann_ty = match ty {
						Some(ty_id) => self.resolve_ast_type(
							ctx.file,
							ctx.scope,
							ty_id,
							&ctx.type_env,
							&mut sig_errors,
						),
						None => TypeId::INFER,
					};
					let (val_expr, val_ty) =
						self.lower_expr(ctx, value, ann_ty);
					let bound_ty = if ann_ty != TypeId::INFER {
						ann_ty
					} else {
						val_ty
					};
					let vt = ctx.body.ty(val_expr);
					if vt.is_scalar() {
						let local = ctx.alloc_local(vt, Mutability::Mutable);
						let set = ctx.body.push(
							ExprKind::LocalSet {
								local,
								value: val_expr,
							},
							ValueType::Unit,
						);
						lowered_stmts.push(set);
						if let Pattern::Binding { name, .. } =
							self.parsed[&ctx.file].value.ast.pattern(pattern)
						{
							ctx.local_bindings
								.push((name.inner, local, bound_ty));
						}
					} else {
						lowered_stmts.push(val_expr);
					}
				}
			}
		}

		let result_ty = match block.tail {
			Some(tail) => {
				let (tail_expr, ty) = self.lower_expr(ctx, tail, expected_ty);
				lowered_stmts.push(tail_expr);
				ty
			}
			None => TypeId::UNIT,
		};

		ctx.local_bindings.truncate(saved_locals);

		let expr_id = match lowered_stmts.len() {
			0 => ctx.body.push(ExprKind::Noop, ValueType::Unit),
			1 => lowered_stmts[0],
			_ => {
				let last_vt = ctx.body.ty(*lowered_stmts.last().unwrap());
				let list = ctx.body.push_list(lowered_stmts);
				ctx.body
					.push(ExprKind::Sequence { statements: list }, last_vt)
			}
		};
		(expr_id, result_ty)
	}

	fn lower_expr(
		&mut self,
		ctx: &mut LowerCtx,
		expr_id: AstExprId,
		expected_ty: TypeId,
	) -> (mir::ExprId, TypeId) {
		let expr = self.parsed[&ctx.file].value.ast.expr(expr_id);
		match expr {
			Expression::Int { value } => {
				let ty = if is_int_type(expected_ty) {
					expected_ty
				} else {
					TypeId::I32
				};
				let vt = type_id_to_value_type(ty);
				let node = ctx.body.push(
					ExprKind::Int {
						value: value as i64,
					},
					vt,
				);
				(node, ty)
			}
			Expression::Float => {
				let ty = if matches!(expected_ty, TypeId::F32 | TypeId::F64) {
					expected_ty
				} else {
					TypeId::F64
				};
				let span = self.parsed[&ctx.file].value.ast.expr_span(expr_id);
				let text = span.extract_str(self.file_text(ctx.file));
				let value: f64 = text.parse().unwrap_or(0.0);
				let vt = type_id_to_value_type(ty);
				let node = ctx.body.push(ExprKind::Float { value }, vt);
				(node, ty)
			}
			Expression::Path(segs) => {
				let seg_list: Vec<PathSegment> =
					self.parsed[&ctx.file].value.ast.list(segs).to_vec();
				if seg_list.len() == 1 {
					let sym = seg_list[0].ident.inner;
					if let Some(&(_, local, ty)) = ctx
						.local_bindings
						.iter()
						.rev()
						.find(|&&(n, _, _)| n == sym)
					{
						let vt = ctx.locals[usize::from(local)].ty;
						let node =
							ctx.body.push(ExprKind::LocalGet { local }, vt);
						return (node, ty);
					}
				}
				let node = ctx.body.push(ExprKind::Noop, ValueType::Unit);
				(node, TypeId::UNIT)
			}
			Expression::Unary { operator, operand } => {
				let (val, ty) = self.lower_expr(ctx, operand, expected_ty);
				let vt = ctx.body.ty(val);
				match operator {
					AstUnaryOp::InvertSign => {
						if is_float_type(ty) {
							let node = ctx.body.push(
								ExprKind::Unary {
									op: UnaryOp::Neg,
									value: val,
								},
								vt,
							);
							(node, ty)
						} else {
							let zero =
								ctx.body.push(ExprKind::Int { value: 0 }, vt);
							let node = ctx.body.push(
								ExprKind::Binary {
									op: BinaryOp::Sub,
									lhs: zero,
									rhs: val,
								},
								vt,
							);
							(node, ty)
						}
					}
					AstUnaryOp::Not => {
						let node = ctx.body.push(
							ExprKind::Unary {
								op: UnaryOp::Eqz,
								value: val,
							},
							ValueType::I32,
						);
						(node, TypeId::U8)
					}
					AstUnaryOp::BitNot => {
						let neg_one =
							ctx.body.push(ExprKind::Int { value: -1 }, vt);
						let node = ctx.body.push(
							ExprKind::Binary {
								op: BinaryOp::Xor,
								lhs: val,
								rhs: neg_one,
							},
							vt,
						);
						(node, ty)
					}
				}
			}
			Expression::Binary {
				operator,
				left,
				right,
				..
			} => {
				if operator == AstBinaryOp::Assign {
					if let Expression::Path(segs) =
						self.parsed[&ctx.file].value.ast.expr(left)
					{
						let seg_list =
							self.parsed[&ctx.file].value.ast.list(segs);
						if seg_list.len() == 1 {
							let sym = seg_list[0].ident.inner;
							if let Some(&(_, local, ty)) = ctx
								.local_bindings
								.iter()
								.rev()
								.find(|&&(n, _, _)| n == sym)
							{
								let (val, _) = self.lower_expr(ctx, right, ty);
								let node = ctx.body.push(
									ExprKind::LocalSet { local, value: val },
									ValueType::Unit,
								);
								return (node, TypeId::UNIT);
							}
						}
					}
					let node = ctx.body.push(ExprKind::Noop, ValueType::Unit);
					return (node, TypeId::UNIT);
				}

				let is_cmp = matches!(
					operator,
					AstBinaryOp::Eq
						| AstBinaryOp::NotEq
						| AstBinaryOp::Less
						| AstBinaryOp::LessEq
						| AstBinaryOp::Greater
						| AstBinaryOp::GreaterEq
				);
				let lhs_exp = if is_cmp { TypeId::INFER } else { expected_ty };
				let (lhs, lt) = self.lower_expr(ctx, left, lhs_exp);
				let (rhs, _) = self.lower_expr(ctx, right, lt);
				let vt = ctx.body.ty(lhs);

				if is_cmp {
					let op = match operator {
						AstBinaryOp::Eq => CompareOp::Eq,
						AstBinaryOp::NotEq => CompareOp::Ne,
						AstBinaryOp::Less => {
							if is_float_type(lt) {
								CompareOp::Lt
							} else if is_unsigned_int(lt) {
								CompareOp::LtU
							} else {
								CompareOp::LtS
							}
						}
						AstBinaryOp::LessEq => {
							if is_float_type(lt) {
								CompareOp::Le
							} else if is_unsigned_int(lt) {
								CompareOp::LeU
							} else {
								CompareOp::LeS
							}
						}
						AstBinaryOp::Greater => {
							if is_float_type(lt) {
								CompareOp::Gt
							} else if is_unsigned_int(lt) {
								CompareOp::GtU
							} else {
								CompareOp::GtS
							}
						}
						AstBinaryOp::GreaterEq => {
							if is_float_type(lt) {
								CompareOp::Ge
							} else if is_unsigned_int(lt) {
								CompareOp::GeU
							} else {
								CompareOp::GeS
							}
						}
						_ => unreachable!(),
					};
					let node = ctx.body.push(
						ExprKind::Compare { op, lhs, rhs },
						ValueType::I32,
					);
					return (node, TypeId::U8);
				}

				let op = match operator {
					AstBinaryOp::Add => BinaryOp::Add,
					AstBinaryOp::Sub => BinaryOp::Sub,
					AstBinaryOp::Mul => BinaryOp::Mul,
					AstBinaryOp::Div => {
						if is_float_type(lt) {
							BinaryOp::Div
						} else if is_unsigned_int(lt) {
							BinaryOp::DivU
						} else {
							BinaryOp::DivS
						}
					}
					AstBinaryOp::Rem => {
						if is_unsigned_int(lt) {
							BinaryOp::RemU
						} else {
							BinaryOp::RemS
						}
					}
					AstBinaryOp::BitAnd | AstBinaryOp::And => BinaryOp::And,
					AstBinaryOp::BitOr | AstBinaryOp::Or => BinaryOp::Or,
					AstBinaryOp::BitXor => BinaryOp::Xor,
					AstBinaryOp::LeftShift => BinaryOp::Shl,
					AstBinaryOp::RightShift => {
						if is_unsigned_int(lt) {
							BinaryOp::ShrU
						} else {
							BinaryOp::ShrS
						}
					}
					_ => BinaryOp::Add,
				};
				let node = ctx.body.push(ExprKind::Binary { op, lhs, rhs }, vt);
				(node, lt)
			}
			Expression::Tuple { elements } => {
				let elems: Vec<_> =
					self.parsed[&ctx.file].value.ast.list(elements).to_vec();
				if elems.len() == 1 {
					return self.lower_expr(ctx, elems[0], expected_ty);
				}
				let node = ctx.body.push(ExprKind::Noop, ValueType::Unit);
				(node, TypeId::UNIT)
			}
			Expression::Return { value } => {
				let val =
					value.map(|v| self.lower_expr(ctx, v, ctx.fn_return_ty).0);
				let node = ctx
					.body
					.push(ExprKind::Return { value: val }, ValueType::Never);
				(node, TypeId::NEVER)
			}
			Expression::Block { block, .. } => {
				self.lower_block(ctx, block, expected_ty)
			}
			Expression::IfElse {
				condition,
				then_block,
				else_block,
			} => {
				let (cond, _) = self.lower_expr(ctx, condition, TypeId::U8);
				match else_block {
					None => {
						let (then, _) =
							self.lower_block(ctx, then_block, TypeId::UNIT);
						let node = ctx.body.push(
							ExprKind::IfElse {
								condition: cond,
								then,
								otherwise: None,
							},
							ValueType::Unit,
						);
						(node, TypeId::UNIT)
					}
					Some(branch) => {
						let (then, then_ty) =
							self.lower_block(ctx, then_block, expected_ty);
						let (otherwise, else_ty) = match branch {
							Branch::Block(b) => {
								self.lower_block(ctx, b, then_ty)
							}
							Branch::Expression(e) => {
								self.lower_expr(ctx, e, then_ty)
							}
						};
						let then_vt = ctx.body.ty(then);
						let else_vt = ctx.body.ty(otherwise);
						let (result_vt, result_ty) =
							if then_vt == ValueType::Never {
								(else_vt, else_ty)
							} else {
								(then_vt, then_ty)
							};
						let node = ctx.body.push(
							ExprKind::IfElse {
								condition: cond,
								then,
								otherwise: Some(otherwise),
							},
							result_vt,
						);
						(node, result_ty)
					}
				}
			}
			Expression::Call { callee, arguments } => {
				self.lower_call(ctx, callee, arguments)
			}
			_ => {
				let node = ctx.body.push(ExprKind::Noop, ValueType::Unit);
				(node, TypeId::UNIT)
			}
		}
	}

	fn lower_call(
		&mut self,
		ctx: &mut LowerCtx,
		callee: AstExprId,
		arguments: AstExprId,
	) -> (mir::ExprId, TypeId) {
		let arg_exprs: Vec<AstExprId> =
			match self.parsed[&ctx.file].value.ast.expr(arguments) {
				Expression::Tuple { elements } => {
					self.parsed[&ctx.file].value.ast.list(elements).to_vec()
				}
				_ => Vec::new(),
			};

		// Resolve callee to `(DefId, type_args)` (supporting direct calls,
		// generic turbofish calls, and inherent associated calls).
		let resolved: Option<(DefId, Box<[TypeId]>)> = match self.parsed
			[&ctx.file]
			.value
			.ast
			.expr(callee)
		{
			Expression::Path(segs) => {
				let seg_list: Vec<PathSegment> =
					self.parsed[&ctx.file].value.ast.list(segs).to_vec();
				let seg_syms: Vec<SymbolU32> =
					seg_list.iter().map(|s| s.ident.inner).collect();
				let last_args = seg_list
					.last()
					.map(|s| self.resolve_lower_type_args(ctx, s.type_args))
					.unwrap_or_default();

				match self.resolve_use_path(ctx.scope, &seg_syms) {
					NameResolution::Found { def, .. }
						if self.defs.key(def).kind == DefKind::Function =>
					{
						Some((def, last_args))
					}
					_ if seg_list.len() >= 2 => {
						let prefix = &seg_syms[..seg_syms.len() - 1];
						let last_name = *seg_syms.last().unwrap();
						if let NameResolution::Found {
							def: owner_def, ..
						} = self.resolve_use_path(ctx.scope, prefix)
						{
							let bucket =
								ImplBucketKey::Inherent { target: owner_def };
							let impls: Vec<DefId> = self
								.reachable_impl_bucket(ctx.package, bucket)
								.to_vec();
							impls.into_iter().find_map(|impl_def| {
								match self.resolve_in_scope(impl_def, last_name)
								{
									NameResolution::Found { def, .. }
										if self.defs.key(def).kind
											== DefKind::Function =>
									{
										Some((def, last_args.clone()))
									}
									_ => None,
								}
							})
						} else {
							None
						}
					}
					_ => None,
				}
			}
			_ => None,
		};

		let Some((callee_def, callee_args)) = resolved else {
			let node = ctx.body.push(ExprKind::Unreachable, ValueType::Never);
			return (node, TypeId::NEVER);
		};

		let sig = self.signature(callee_def).signature.clone();
		let ItemSignature::Function {
			params,
			return_type,
			..
		} = sig
		else {
			let node = ctx.body.push(ExprKind::Unreachable, ValueType::Never);
			return (node, TypeId::NEVER);
		};

		let mut lowered_args = Vec::with_capacity(arg_exprs.len());
		for (i, arg_expr) in arg_exprs.into_iter().enumerate() {
			let param_ty = params
				.get(i)
				.map(|p| {
					self.substitute_call_type(
						p.ty,
						None,
						callee_def,
						&callee_args,
					)
				})
				.unwrap_or(TypeId::INFER);
			let (mir_arg, _) = self.lower_expr(ctx, arg_expr, param_ty);
			lowered_args.push(mir_arg);
		}

		let ret_ty = self.substitute_call_type(
			return_type,
			None,
			callee_def,
			&callee_args,
		);
		let ret_vt = type_id_to_value_type(ret_ty);

		let callee_inst = self.intern_instance(callee_def, callee_args);
		let local_fn_id = ctx.intern_callee(callee_inst);
		let args_list = ctx.body.push_list(lowered_args);
		let node = ctx.body.push(
			ExprKind::Call {
				function: local_fn_id,
				args: args_list,
			},
			ret_vt,
		);
		(node, ret_ty)
	}

	fn resolve_lower_type_args(
		&mut self,
		ctx: &LowerCtx,
		args: ast::List<GenericArgument>,
	) -> Box<[TypeId]> {
		let raw: Vec<GenericArgument> =
			self.parsed[&ctx.file].value.ast.list(args).to_vec();
		let mut sig_errors = Vec::new();
		raw.into_iter()
			.filter_map(|arg| match arg {
				GenericArgument::Type(t) => Some(self.resolve_ast_type(
					ctx.file,
					ctx.scope,
					t,
					&ctx.type_env,
					&mut sig_errors,
				)),
				GenericArgument::Const(_) => None,
			})
			.collect()
	}

	/// Links all exported functions of `package` (and their transitive callees)
	/// into a single [`mir::MIR`] ready for [`crate::backend::emit`].
	///
	/// Only functions whose inputs changed are re-lowered by `lower_function`;
	/// unchanged functions reuse their cached [`LoweredFunction`] verbatim and
	/// only have their local callee indices remapped to dense `mir::FunctionId`s.
	pub fn assemble_mir(&mut self, package: PackageId) -> mir::MIR {
		let modules: Vec<FileModule> =
			self.package_module_tree(package).modules.to_vec();

		let mut exports: Vec<(SymbolU32, InstanceId)> = Vec::new();
		for module in modules {
			let file_exports: Vec<ExportDecl> = self
				.file_decls(module.file, module.module_def)
				.exports
				.to_vec();
			for exp in file_exports {
				if let NameResolution::Found { def, .. } =
					self.resolve_in_scope(exp.scope, exp.name)
					&& self.defs.key(def).kind == DefKind::Function
				{
					let inst = self.intern_instance(def, Box::new([]));
					let external_name = exp.external_name.unwrap_or(exp.name);
					exports.push((external_name, inst));
				}
			}
		}

		// Discover all transitively reached function instances via `lower_function`.
		let mut reached: Vec<InstanceId> = Vec::new();
		let mut seen: FxHashMap<InstanceId, ()> = FxHashMap::default();
		let mut queue: Vec<InstanceId> =
			exports.iter().map(|&(_, inst)| inst).collect();

		while let Some(inst) = queue.pop() {
			if seen.insert(inst, ()).is_some() {
				continue;
			}
			reached.push(inst);
			let callees: Vec<InstanceId> =
				self.lower_function(inst).callees.to_vec();
			for callee in callees {
				if !seen.contains_key(&callee) {
					queue.push(callee);
				}
			}
		}

		// Deterministic global FunctionId assignment sorted by InstanceId fingerprint.
		let instances = &self.instances;
		reached.sort_unstable_by_key(|&inst| instances.fingerprint(inst));

		let mut global_id_of: FxHashMap<InstanceId, mir::FunctionId> =
			FxHashMap::default();
		for (idx, &inst) in reached.iter().enumerate() {
			global_id_of.insert(inst, mir::FunctionId::new(idx as u32));
		}

		let mut signatures = mir::Signatures::default();
		let mut functions = Vec::with_capacity(reached.len());
		let mut function_flags = Vec::with_capacity(reached.len());

		for inst in reached {
			let lowered = self.lower_function(inst).clone();
			let results = signatures.scalars(&lowered.result).to_vec();
			let signature = signatures.intern(&lowered.params, &results);

			let mut code = lowered.code;
			for kind in code.body.kinds_mut() {
				kind.items_mut(|item| {
					if let ItemRef::Function(fn_id) = item {
						let target_inst = lowered.callees[usize::from(*fn_id)];
						*fn_id = global_id_of[&target_inst];
					}
				});
			}

			functions.push(mir::Function {
				signature,
				origin: mir::Origin::Defined(code),
			});
			function_flags.push(lowered.flags);
		}

		let mir_exports = exports
			.into_iter()
			.map(|(name, inst)| mir::Export {
				name,
				item: mir::Item::Function(global_id_of[&inst]),
			})
			.collect();

		mir::MIR {
			functions,
			function_flags,
			signatures,
			globals: Vec::new(),
			exports: mir_exports,
			imports: Vec::new(),
			memories: Vec::new(),
			static_entries: Vec::new(),
			start_function: None,
		}
	}

	/// Incrementally lowers, links, optimizes, and encodes `package` into
	/// WebAssembly bytes using the shared [`crate::backend::emit`] pipeline.
	pub fn emit_wasm(
		&mut self,
		package: PackageId,
		inline: Option<mir::inline::Policy>,
	) -> Result<Vec<u8>, LowerError> {
		let mut mir = self.assemble_mir(package);
		crate::backend::emit(&mut mir, &self.strings, inline)
			.map(|module| module.encode())
			.map_err(|()| LowerError::BackendEmitFailed)
	}
}

#[cfg(test)]
mod tests {
	use std::path::PathBuf;

	use super::*;
	use crate::incremental::{PackageKey, load_core, load_package};
	use crate::vfs::{AbsolutePath, NativeFileSource};

	fn run_i32_to_i32(wasm: &[u8], export: &str, arg: i32) -> i32 {
		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, wasm)
			.expect("emitted wasm should validate in wasmtime");
		let mut store = wasmtime::Store::new(&engine, ());
		let instance = wasmtime::Instance::new(&mut store, &module, &[])
			.expect("module should instantiate");
		let func = instance
			.get_typed_func::<i32, i32>(&mut store, export)
			.expect("expected exported i32 -> i32 function");
		func.call(&mut store, arg)
			.expect("wasm call should succeed")
	}

	#[test]
	fn emits_and_executes_real_example_factorial_via_wasmtime() {
		let example_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
			.join("../../examples/factorial")
			.canonicalize()
			.expect("examples/factorial should exist");
		let abs = AbsolutePath::new(example_dir.to_str().unwrap());

		let mut db = Database::new();
		let pkg = load_package(&mut db, &NativeFileSource, &abs)
			.expect("examples/factorial should load");

		let wasm = db
			.emit_wasm(pkg, Some(mir::inline::Policy::DEFAULT))
			.expect("examples/factorial should emit wasm");

		assert_eq!(run_i32_to_i32(&wasm, "factorial", 0), 1);
		assert_eq!(run_i32_to_i32(&wasm, "factorial", 1), 1);
		assert_eq!(run_i32_to_i32(&wasm, "factorial", 5), 120);
		assert_eq!(run_i32_to_i32(&wasm, "factorial", 10), 3_628_800);
		assert_eq!(db.stats().lower_function_runs, 1);
	}

	#[test]
	fn incremental_wasm_rebuild_only_relowers_edited_callee_and_updates_wasm_output()
	 {
		let mut db = Database::new();
		load_core(&mut db);

		let math_pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/math")));
		let math_main = db.intern_file(AbsolutePath::new("/work/math/main.wx"));
		db.set_package_entry(math_pkg, math_main);
		db.set_file_text(
			math_main,
			r#"
				pub func scale(x: i32) -> i32 {
					x * 2
				}
				pub func id<T>(x: T) -> T {
					x
				}
			"#
			.into(),
		);

		let app_pkg = db
			.intern_package(PackageKey::Local(AbsolutePath::new("/work/app")));
		let app_main = db.intern_file(AbsolutePath::new("/work/app/main.wx"));
		db.set_package_entry(app_pkg, app_main);
		let math_key = db.intern_symbol("math");
		db.set_package_deps(app_pkg, vec![(math_key, math_pkg)]);
		db.set_file_text(
			app_main,
			r#"
				package "math" as math;

				pub func compute(x: i32) -> i32 {
					math::scale(math::id::<i32>(x)) + 1
				}

				export { compute }
			"#
			.into(),
		);

		// Build 1: lowers `compute`, `math::scale`, and `math::id<i32>`.
		let wasm1 = db
			.emit_wasm(app_pkg, Some(mir::inline::Policy::DEFAULT))
			.expect("initial emit should succeed");
		assert_eq!(run_i32_to_i32(&wasm1, "compute", 10), 21);
		assert_eq!(db.stats().lower_function_runs, 3);

		// Build 2: edit ONLY `math::scale`'s body.
		// ONLY `math::scale` re-lowers (+1); `compute` and `id<i32>` stay Green!
		db.set_file_text(
			math_main,
			r#"
				pub func scale(x: i32) -> i32 {
					local y: i32 = x * 10;
					y
				}
				pub func id<T>(x: T) -> T {
					x
				}
			"#
			.into(),
		);
		let wasm2 = db
			.emit_wasm(app_pkg, Some(mir::inline::Policy::DEFAULT))
			.expect("incremental emit should succeed");
		assert_eq!(run_i32_to_i32(&wasm2, "compute", 10), 101);
		assert_eq!(db.stats().lower_function_runs, 4);

		// Build 3: rename local `y` -> `z` inside `math::scale`.
		// Lowering produces the exact same MIR (early cutoff on LoweredFunction)!
		let cutoffs_before = db.stats().early_cutoffs;
		db.set_file_text(
			math_main,
			r#"
				pub func scale(x: i32) -> i32 {
					local z: i32 = x * 10;
					z
				}
				pub func id<T>(x: T) -> T {
					x
				}
			"#
			.into(),
		);
		let wasm3 = db
			.emit_wasm(app_pkg, Some(mir::inline::Policy::DEFAULT))
			.expect("local-rename emit should succeed");
		assert_eq!(run_i32_to_i32(&wasm3, "compute", 10), 101);
		assert_eq!(db.stats().lower_function_runs, 5);
		assert!(db.stats().early_cutoffs > cutoffs_before);
	}
}
