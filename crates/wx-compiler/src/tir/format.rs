//! Renders resolved types and declared bounds into source-like text.
//! [`BoundFormatter`] reads source occurrences from the bound arena and
//! delegates equality types to [`TypeFormatter`], sharing one output buffer.
//! [`DefinitionFormatter`] renders whole definitions (signatures, owners,
//! compact summaries) on top of both.
//!
//! A separate borrowing entity (the legacy `TypeFormatter<'a>`'s own
//! shape), not methods directly on `Semantics`: formatting is a
//! read-only concern with its own vocabulary (`write_type`, `write_bounds`,
//! ...), and keeping it off `Semantics` means a call site can hold
//! one to build a message while the surrounding code is about to mutate
//! `self` right after — the same reason the legacy one existed as its own
//! type rather than living on the (bigger, `&mut`-heavy) `Builder`.
//!
//! Struct, enum, function, trait, and memory names come directly from their
//! definitions, without forcing signature resolution. Given the assumptions
//! of the scope the text is read in, a trait member is written the way that
//! scope would resolve it (`M::Size`); without one it is qualified.

mod definitions;

use std::fmt::Write as _;

use string_interner::symbol::SymbolU32;

use crate::ast::{Ownership, StringInterner};

use super::body::BodyOwner;
use super::clauses::{
	AssumptionEnvIdx, BindingRequirement, SourceClause, SourceClauseArena,
	SourceClauseId,
};
use super::decls::{
	ConstIdx, DeclKind, ItemLoc, MemberKind, MemberOwner, TraitIdx,
};
use super::members::{ApplicableMember, MemberLookup};
use super::resolutions::Definition;
use super::signatures::Semantics;
use super::typecheck::InferenceTable;
use super::types::{GenericFrameIdx, Type, TypeIndex};

pub use self::definitions::DefinitionFormatter;

/// The bytes a type may take in a message, as rustc shortens a long type.
const TYPE_DISPLAY_BUDGET: usize = 64;

/// A trait member as a type names it: `<receiver as Trait<trait_args>>::name`.
struct TraitMemberPath<'t> {
	receiver: TypeIndex,
	trait_index: TraitIdx,
	trait_args: &'t [TypeIndex],
	name: SymbolU32,
}

pub struct TypeFormatter<'a> {
	pub(super) sema: &'a Semantics,
	pub(super) strings: &'a StringInterner,
	/// How many bytes a type may take before the rest of it is written as
	/// `...`. A type can be far larger than its interned form (a doubling
	/// chain of shared parts is a handful of types and 2^n leaves), so this
	/// bounds both what a message shows and what printing it costs.
	pub(super) budget: usize,
	/// The assumptions of the scope the text is read in. A trait member is
	/// written `T::Size` only when that path resolves back to it there; in
	/// `AssumptionEnvIdx::ROOT`, which assumes nothing, it is qualified
	/// (`<T as Memory>::Size`).
	env: AssumptionEnvIdx,
	/// Optional body inference table for formatting `Type::InferVar` lazily
	/// without mutating `TypeInterner`.
	infer: Option<&'a InferenceTable>,
}

/// Formats declared source bounds, preserving their order and bindings.
/// Implied bounds are merged requirements and cannot be rendered by reading
/// only their originating source occurrences.
pub struct BoundFormatter<'a> {
	type_formatter: TypeFormatter<'a>,
	source_clauses: &'a SourceClauseArena,
}

impl Semantics {
	/// A formatter for text read where nothing is assumed.
	pub fn type_formatter<'a>(
		&'a self,
		strings: &'a StringInterner,
	) -> TypeFormatter<'a> {
		self.type_formatter_in(strings, AssumptionEnvIdx::ROOT)
	}

	/// A formatter for text read in a scope with the assumptions of `env`.
	pub(super) fn type_formatter_in<'a>(
		&'a self,
		strings: &'a StringInterner,
		env: AssumptionEnvIdx,
	) -> TypeFormatter<'a> {
		TypeFormatter {
			sema: self,
			strings,
			budget: TYPE_DISPLAY_BUDGET,
			env,
			infer: None,
		}
	}

	/// A formatter for text read in `owner`'s body.
	pub fn type_formatter_in_body<'a>(
		&'a self,
		strings: &'a StringInterner,
		owner: BodyOwner,
	) -> TypeFormatter<'a> {
		let frame = self.owner_scope(owner).generic_frame;
		let infer = self.owner_body(owner).map(|body| body.infer());
		self.type_formatter_in(strings, self.assumption_envs.written(frame))
			.with_infer(infer)
	}

	pub fn bound_formatter<'a>(
		&'a self,
		strings: &'a StringInterner,
	) -> BoundFormatter<'a> {
		self.type_formatter(strings).bounds()
	}
}

impl<'a> TypeFormatter<'a> {
	/// Attaches a body's inference table so `Type::InferVar` formats as its
	/// resolved type (or `?N` when unbound).
	pub fn with_infer(mut self, infer: Option<&'a InferenceTable>) -> Self {
		self.infer = infer;
		self
	}

	/// A bound formatter writing types as this one does.
	pub(super) fn bounds(self) -> BoundFormatter<'a> {
		BoundFormatter {
			source_clauses: &self.sema.source_clauses,
			type_formatter: self,
		}
	}
}

impl Semantics {
	/// The bounds written on `definition`, as written: a type parameter's,
	/// an associated type declaration's, a trait's or a typeset's
	/// supertraits. What they imply is left out.
	pub fn written_bounds(
		&self,
		definition: Definition,
	) -> Vec<SourceClauseId> {
		match definition {
			Definition::GenericParam { frame, index } => {
				let subject =
					self.generic_frames.param_types(frame)[index as usize];
				self.bounds_written_on(frame, subject)
			}
			Definition::Member(MemberKind::AssociatedType(index)) => self
				.aliases[usize::from(index)]
			.as_ref()
			.map_or_else(Vec::new, |alias| alias.bounds.to_vec()),
			Definition::Item(loc) => match self.declaration_kind(loc) {
				DeclKind::AssocType(index) => self.written_bounds(
					Definition::Member(MemberKind::AssociatedType(index)),
				),
				DeclKind::TypeAlias(index) => self
					.alias(index)
					.map_or_else(Vec::new, |alias| alias.bounds.to_vec()),
				DeclKind::Trait(index) => self.supertraits_written_on(index),
				DeclKind::TypeSet(index) => self.supertraits_written_on(
					self.decls.typesets[usize::from(index)].trait_index,
				),
				_ => Vec::new(),
			},
			_ => Vec::new(),
		}
	}

	fn supertraits_written_on(
		&self,
		trait_index: TraitIdx,
	) -> Vec<SourceClauseId> {
		let frame = self.traits[usize::from(trait_index)].generic_params;
		self.bounds_written_on(frame, self.generic_frames.param_types(frame)[0])
	}

	/// The bounds `frame`'s item writes on `subject`, in written order: the
	/// clauses about it that a bound written there states itself, not one
	/// it brings in from a supertrait.
	fn bounds_written_on(
		&self,
		frame: GenericFrameIdx,
		subject: TypeIndex,
	) -> Vec<SourceClauseId> {
		let range = self.assumption_envs.requirements(frame).range();
		let mut bounds = Vec::new();
		for clause in self.clauses.traits(range) {
			if clause.subject == subject
				&& clause.source == clause.origin
				&& !bounds.contains(&clause.source)
			{
				bounds.push(clause.source);
			}
		}
		bounds
	}
}

impl BoundFormatter<'_> {
	pub fn display_bounds(&self, bounds: &[SourceClauseId]) -> String {
		let mut buffer = String::new();
		self.write_bounds(&mut buffer, bounds);
		buffer
	}

	/// Writes `bounds` joined by ` + `, leaving out one a signature cycle cut
	/// short.
	pub(super) fn write_bounds(
		&self,
		f: &mut String,
		bounds: &[SourceClauseId],
	) {
		let resolved = bounds
			.iter()
			.filter_map(|&id| self.source_clauses.resolved(id));
		for (i, bound) in resolved.enumerate() {
			if i > 0 {
				f.push_str(" + ");
			}
			self.write_bound(f, bound);
		}
	}

	fn write_bound(&self, f: &mut String, bound: &SourceClause) {
		let symbol =
			self.type_formatter.sema.decls.name(bound.trait_index).inner;
		f.push_str(self.type_formatter.symbol(symbol));
		if bound.bindings.is_empty() {
			return;
		}
		f.push_str("::{ ");
		for (i, binding) in bound.bindings.iter().enumerate() {
			if i > 0 {
				f.push_str(", ");
			}
			let decls = &self.type_formatter.sema.decls;
			let name = |symbol| self.type_formatter.symbol(symbol);
			match &binding.kind {
				BindingRequirement::Equals(target, ty) => {
					f.push_str(name(decls.name(target.assoc_type_index).inner));
					f.push_str(" == ");
					self.type_formatter.write_type(f, ty.inner);
				}
				BindingRequirement::Bound(target, bounds) => {
					f.push_str(name(decls.name(target.assoc_type_index).inner));
					f.push_str(": ");
					self.write_bounds(f, bounds);
				}
				BindingRequirement::Representable(target, ty) => {
					f.push_str("const ");
					f.push_str(name(decls.name(target.constant).inner));
					f.push_str(": ");
					self.type_formatter.write_type(f, ty.inner);
				}
				BindingRequirement::Compare(target, op, rhs) => {
					f.push_str("const ");
					f.push_str(name(decls.name(target.constant).inner));
					f.push(' ');
					f.push_str(op.as_str());
					f.push(' ');
					self.type_formatter.write_type(f, rhs.inner);
				}
			}
		}
		f.push_str(" }");
	}
}

impl<'a> TypeFormatter<'a> {
	pub fn display_type(&self, ty: TypeIndex) -> String {
		let mut buffer = String::new();
		self.write_type(&mut buffer, ty);
		buffer
	}

	/// Writes `ty` at the end of `f`, within `budget` bytes of where it
	/// starts.
	pub fn write_type(&self, f: &mut String, ty: TypeIndex) {
		self.write_part(f, self.limit(f), ty);
	}

	/// The byte of `f` a type written next must end by: `budget` past where
	/// it starts.
	fn limit(&self, f: &str) -> usize {
		f.len().saturating_add(self.budget)
	}

	/// A name, as the interner the declarations were built with holds it.
	pub(super) fn symbol(&self, symbol: SymbolU32) -> &'a str {
		self.strings.resolve(symbol).expect(
			"a declared name is interned by the interner its declarations were built with",
		)
	}

	/// Writes `ty`, a part of a type that must end by byte `limit` of `f`.
	///
	/// Past `limit`, a part is `...`, which stands for the rest of the
	/// type up to the next text its parent writes itself: parts that follow
	/// one another share one `...`, and the parts already open still close
	/// their brackets on the way out, so what is written stays a well-formed
	/// type (`((u32, ...))`, `func(u32, ...) -> ...`).
	fn write_part(&self, f: &mut String, limit: usize, ty: TypeIndex) {
		if f.len() >= limit {
			if !f.ends_with("...") {
				f.push_str("...");
			}
			return;
		}
		match self.sema.types.resolve(ty) {
			Type::Error => f.push_str("{unknown}"),
			Type::InferVar(var) => {
				if let Some(infer) = self.infer {
					if let Some(bound) = infer.get(*var) {
						self.write_part(f, limit, bound);
					} else {
						match infer.origin(*var) {
							super::typecheck::InferVarOrigin::TypeParam {
								name,
							} => f.push_str(self.strings.resolve(name).unwrap()),
							super::typecheck::InferVarOrigin::Placeholder
							| super::typecheck::InferVarOrigin::ArrayElement => {
								f.push('_');
							}
						}
					}
				} else {
					let _ = write!(f, "?{}", u32::from(*var));
				}
			}
			Type::Never => f.push('!'),
			Type::ConstInt => f.push_str("int"),
			Type::ConstFloat => f.push_str("float"),
			Type::ConstChar => f.push_str("char"),
			Type::U8 => f.push_str("u8"),
			Type::I8 => f.push_str("i8"),
			Type::U16 => f.push_str("u16"),
			Type::I16 => f.push_str("i16"),
			Type::U32 => f.push_str("u32"),
			Type::I32 => f.push_str("i32"),
			Type::U64 => f.push_str("u64"),
			Type::I64 => f.push_str("i64"),
			Type::F32 => f.push_str("f32"),
			Type::F64 => f.push_str("f64"),
			Type::Funcref => f.push_str("funcref"),
			Type::V128 => f.push_str("v128"),
			Type::Vector { lane } => {
				f.push_str(lane.name());
				f.push('x');
				f.push_str(&lane.lanes().to_string());
			}
			Type::Tuple { elements } => {
				f.push('(');
				self.write_list(f, limit, self.sema.types.list(*elements));
				if elements.len() == 1 {
					f.push(',');
				}
				f.push(')');
			}
			Type::Struct {
				struct_index,
				type_args,
			} => {
				let symbol = self.sema.decls.name(*struct_index).inner;
				f.push_str(self.symbol(symbol));
				let loc =
					self.sema.decls.structs[usize::from(*struct_index)].loc;
				self.write_own_args(
					f,
					limit,
					loc,
					self.sema.types.list(*type_args),
				);
			}
			Type::Enum {
				enum_index,
				type_args,
			} => {
				let symbol = self.sema.decls.name(*enum_index).inner;
				f.push_str(self.symbol(symbol));
				let loc = self.sema.decls.enums[usize::from(*enum_index)].loc;
				self.write_own_args(
					f,
					limit,
					loc,
					self.sema.types.list(*type_args),
				);
			}
			Type::Memory {
				memory_index,
				type_args,
			} => {
				let symbol = self.sema.decls.name(*memory_index).inner;
				f.push_str(self.symbol(symbol));
				let loc =
					self.sema.decls.memories[usize::from(*memory_index)].loc;
				self.write_own_args(
					f,
					limit,
					loc,
					self.sema.types.list(*type_args),
				);
			}
			Type::Global {
				global_index,
				type_args,
			} => {
				let symbol = self.sema.decls.name(*global_index).inner;
				f.push_str(self.symbol(symbol));
				let loc =
					self.sema.decls.globals[usize::from(*global_index)].loc;
				self.write_own_args(
					f,
					limit,
					loc,
					self.sema.types.list(*type_args),
				);
			}
			Type::Pointer {
				to,
				memory,
				ownership,
			} => {
				self.write_part(f, limit, *memory);
				f.push_str("::");
				f.push(ownership_sigil(*ownership));
				self.write_part(f, limit, *to);
			}
			Type::Slice { of } => {
				f.push('[');
				self.write_part(f, limit, *of);
				f.push(']');
			}
			Type::Array { of, length } => {
				f.push('[');
				self.write_part(f, limit, *of);
				f.push_str("; ");
				self.write_part(f, limit, *length);
				f.push(']');
			}
			Type::IntValue { bits, negative } => {
				if *negative {
					let _ = write!(f, "-{bits}");
				} else {
					let _ = write!(f, "{bits}");
				}
			}
			Type::CharValue(ch) => {
				let _ = write!(f, "{ch:?}");
			}
			Type::Singleton { value } => {
				f.push_str("const ");
				self.write_part(f, limit, *value);
			}
			// Written as its name, with its own arguments when it has any.
			Type::ConstRef {
				constant,
				type_args,
			} => {
				self.write_constant(
					f,
					limit,
					*constant,
					self.sema.types.list(*type_args),
				);
			}
			Type::TypedFuncref { param, result } => {
				let (param, result) = (*param, *result);
				f.push_str("func(");
				// A parameter list is written back as one; a one-element
				// tuple is not a list, so it keeps its own parentheses.
				match self.sema.types.resolve(param) {
					Type::Tuple { elements } if elements.len() != 1 => {
						self.write_list(
							f,
							limit,
							self.sema.types.list(*elements),
						);
					}
					_ => self.write_part(f, limit, param),
				}
				f.push_str(") -> ");
				self.write_part(f, limit, result);
			}
			Type::Function {
				func_index: function_index,
				type_args,
			} => {
				let function =
					&self.sema.decls.functions[usize::from(*function_index)];
				let name = self.sema.decls.item(function.loc).name.inner;
				let type_args = self.sema.types.list(*type_args);
				// A trait's declaration takes `[trait_pkg_args..., Self, own...]`.
				let own = match function.owner {
					MemberOwner::Trait(trait_index) => {
						let (trait_args, rest) = type_args
							.split_at(self.trait_args_len(trait_index));
						let (&receiver, own) = rest
							.split_first()
							.expect("a trait's function takes `Self`");
						let path = TraitMemberPath {
							receiver,
							trait_index,
							trait_args,
							name,
						};
						self.write_trait_member(f, limit, path);
						own
					}
					_ => {
						f.push_str(self.symbol(name));
						self.without_package_args(function.loc, type_args)
					}
				};
				self.write_type_args(f, limit, own);
			}
			Type::GenericParam { name, .. } => f.push_str(self.symbol(*name)),
			Type::Alias { alias, args } => {
				let path = TraitMemberPath {
					receiver: self.sema.types.list(*args)[0],
					trait_index: self.sema.decls.alias_trait(*alias),
					trait_args: &[],
					name: self.sema.decls.name(*alias).inner,
				};
				self.write_trait_member(f, limit, path);
			}
		}
	}

	/// `constant` with `args`: a trait's declaration over its `Self` as a
	/// projection is (`<T as Array>::LEN`), any other with its arguments.
	pub fn display_constant(
		&self,
		constant: ConstIdx,
		args: &[TypeIndex],
	) -> String {
		let mut buffer = String::new();
		let limit = self.limit(&buffer);
		self.write_constant(&mut buffer, limit, constant, args);
		buffer
	}

	fn write_constant(
		&self,
		f: &mut String,
		limit: usize,
		constant: ConstIdx,
		args: &[TypeIndex],
	) {
		let decl = &self.sema.decls.constants[usize::from(constant)];
		let name = self.sema.decls.item(decl.loc).name.inner;
		match decl.owner {
			MemberOwner::Trait(trait_index) => {
				let (trait_args, rest) =
					args.split_at(self.trait_args_len(trait_index));
				let path = TraitMemberPath {
					receiver: rest[0],
					trait_index,
					trait_args,
					name,
				};
				self.write_trait_member(f, limit, path);
			}
			// It declares no parameters: those of the impl or package
			// declaring it are its context, not its own.
			_ => f.push_str(self.symbol(name)),
		}
	}

	/// An item's arguments written as its own: its package's are the
	/// context it is declared in, never written as its parameters.
	fn write_own_args(
		&self,
		f: &mut String,
		limit: usize,
		loc: ItemLoc,
		args: &[TypeIndex],
	) {
		self.write_type_args(f, limit, self.without_package_args(loc, args));
	}

	/// `args` of the item at `loc` past its package's.
	fn without_package_args<'t>(
		&self,
		loc: ItemLoc,
		args: &'t [TypeIndex],
	) -> &'t [TypeIndex] {
		let decls = &self.sema.decls;
		&args[decls.package_param_lists[decls.package_id(loc).as_usize()]
			.len()..]
	}

	/// How many package arguments `trait_index` takes, before its `Self`.
	fn trait_args_len(&self, trait_index: TraitIdx) -> usize {
		let decls = &self.sema.decls;
		let package =
			decls.package_id(decls.traits[usize::from(trait_index)].loc);
		decls.package_param_lists[package.as_usize()].len()
	}

	/// `receiver::name` when that path selects the trait's member in this
	/// formatter's scope, otherwise `<receiver as Trait<trait_args>>::name`.
	/// A type path takes its member from the receiver's declared bounds before
	/// anything else, and a key names one member of a trait, so finding the
	/// trait there is finding the member. A bound names no package arguments,
	/// so a trait that takes some is always written.
	fn write_trait_member(
		&self,
		f: &mut String,
		limit: usize,
		path: TraitMemberPath<'_>,
	) {
		let TraitMemberPath {
			receiver,
			trait_index,
			trait_args,
			name,
		} = path;
		let selected = trait_args.is_empty()
			&& matches!(
				self.sema.declared_bound_member(self.env, receiver, name),
				MemberLookup::Found(ApplicableMember::AbstractTraitMember {
					trait_ref: found,
					..
				}) if found.trait_index == trait_index
			);
		if selected {
			self.write_part(f, limit, receiver);
		} else {
			f.push('<');
			self.write_part(f, limit, receiver);
			f.push_str(" as ");
			let symbol = self.sema.decls.name(trait_index).inner;
			f.push_str(self.symbol(symbol));
			f.push('>');
		}
		f.push_str("::");
		f.push_str(self.symbol(name));
	}

	fn write_type_args(
		&self,
		f: &mut String,
		limit: usize,
		args: &[TypeIndex],
	) {
		if args.is_empty() {
			return;
		}
		f.push('<');
		self.write_list(f, limit, args);
		f.push('>');
	}

	/// `items` separated by `, `. Past `limit` the rest of the list is
	/// `, ...`, unless the type already holds one: the `...` written inside
	/// an element stands for this list's rest too (`((x, ...))`, not
	/// `((x, ...), ...)`), which keeps a deeply nested type short.
	fn write_list(&self, f: &mut String, limit: usize, items: &[TypeIndex]) {
		for (i, &item) in items.iter().enumerate() {
			if i > 0 {
				if f.len() >= limit {
					let start = limit.saturating_sub(self.budget);
					if !f[start..].contains("...") {
						f.push_str(", ...");
					}
					return;
				}
				f.push_str(", ");
			}
			self.write_part(f, limit, item);
		}
	}
}

fn ownership_sigil(ownership: Ownership) -> char {
	match ownership {
		Ownership::Exclusive => '*',
		Ownership::Shared => '&',
	}
}

#[cfg(test)]
mod tests {

	use indoc::indoc;

	use super::*;
	use crate::testing::DiagnosticView;
	use crate::tir::decls::{
		AliasIdx, BindingTarget, Declarations, FunctionIdx,
	};
	use crate::tir::impls::ImplDispatch;
	use crate::tir::resolutions::NameResolutions;
	use crate::tir::signatures::tests::source_graph;
	use crate::tir::signatures::{QueryInfo, SemanticsBuilder};
	use crate::tir::types::GenericFrameIdx;
	use crate::tir::types::InferVarIdx;

	/// A `Semantics` with every signature built and no body checked, and
	/// its interner.
	struct TestCase {
		strings: StringInterner,
		sema: Semantics,
	}

	impl TestCase {
		fn new(source: &str) -> Self {
			let mut strings = crate::symbols::Keyword::create_interner();
			let graph = source_graph(source, &mut strings);
			DiagnosticView::new(
				"parse",
				&graph.collect_parser_diagnostics(),
				&graph.files,
			)
			.assert_no_errors();
			DiagnosticView::new(
				"link",
				&graph.collect_linker_diagnostics(),
				&graph.files,
			)
			.assert_no_errors();

			let mut diagnostics = Vec::new();
			let mut resolutions = NameResolutions::default();
			let (decls, ast_nodes) = Declarations::build(
				&graph.packages,
				&graph.asts,
				&graph.files,
				&mut strings,
				&mut diagnostics,
				&mut resolutions,
				graph.core_package,
				graph.root_package,
			);
			DiagnosticView::new("prescan", &diagnostics, &graph.files)
				.assert_none();

			let dispatch = ImplDispatch::build(
				&mut diagnostics,
				&mut resolutions,
				&strings,
				&decls,
				&ast_nodes,
				&graph.asts,
			);
			let mut sema = Semantics::new(
				decls,
				dispatch,
				diagnostics,
				resolutions,
				&strings,
			);
			let mut builder = SemanticsBuilder::new(
				&graph.files,
				&graph.asts,
				&mut strings,
				&ast_nodes,
			);
			for entry in &ast_nodes {
				let _ = builder.ensure_signature(
					&mut sema,
					QueryInfo {
						query: entry.node.query(),
						requested_at: None,
					},
				);
			}
			DiagnosticView::new("signature", &sema.diagnostics, &graph.files)
				.assert_none();

			Self { strings, sema }
		}

		fn definition(&self, name: &str) -> DeclKind {
			let symbol =
				self.strings.get(name).expect("expected a fixture name");
			let root = self
				.sema
				.decls
				.namespaces
				.package_scope(self.sema.decls.root_package)
				.into();
			let BindingTarget::Accessible(key) =
				self.sema.decls.namespaces.symbols(root).bindings[&symbol]
					.target
			else {
				panic!("expected `{name}` to be accessible");
			};
			key.symbol_kind(&self.sema.decls)
		}

		fn function(&self, name: &str) -> FunctionIdx {
			let DeclKind::Function(index) = self.definition(name) else {
				panic!("expected `{name}` to be a function");
			};
			index
		}

		fn parameter(
			&self,
			function: &str,
			name: &str,
		) -> (GenericFrameIdx, usize) {
			let frame = self.sema.functions
				[usize::from(self.function(function))]
			.generic_params;
			let index = self
				.sema
				.generic_frames
				.params(frame)
				.iter()
				.position(|param| {
					self.strings.resolve(param.name.inner) == Some(name)
				})
				.unwrap_or_else(|| {
					panic!(
						"expected `{function}` to have a type parameter `{name}`"
					)
				});
			(frame, index)
		}

		fn type_formatter(&self) -> TypeFormatter<'_> {
			self.sema.type_formatter(&self.strings)
		}

		/// `function`'s parameter at `index` and the env its signature is
		/// read in.
		fn param_in_scope(
			&self,
			function: &str,
			index: usize,
		) -> (TypeIndex, AssumptionEnvIdx) {
			let signature =
				&self.sema.functions[usize::from(self.function(function))];
			let env =
				self.sema.assumption_envs.written(signature.generic_params);
			(
				self.sema.types.list(signature.param_types().in_own_frame())
					[index],
				env,
			)
		}

		/// `function`'s parameter at `index`, as read in its own scope and
		/// as read with no scope.
		fn display_param(&self, function: &str, index: usize) -> [String; 2] {
			let (ty, env) = self.param_in_scope(function, index);
			[
				self.sema
					.type_formatter_in(&self.strings, env)
					.display_type(ty),
				self.type_formatter().display_type(ty),
			]
		}

		fn type_param(&self, function: &str, name: &str) -> TypeIndex {
			let (env, index) = self.parameter(function, name);
			self.sema.generic_frames.param_types(env)[index]
		}

		/// The bounds written on `param`, as written: every top-level bound
		/// between its name and the next parameter's.
		fn declared_clauses(
			&self,
			function: &str,
			param: &str,
		) -> Vec<SourceClauseId> {
			let (env, index) = self.parameter(function, param);
			let params = self.sema.generic_frames.params(env);
			let after = params[index].name.span.end;
			let before = params
				.get(index + 1)
				.map_or(crate::diagnostics::TextOffset::from(u32::MAX), |n| {
					n.name.span.start
				});
			let file_id = self.sema.decls.file_id(
				self.sema.decls.functions[usize::from(self.function(function))]
					.loc,
			);
			let written: Vec<SourceClauseId> = self
				.sema
				.source_clauses
				.bound_ids()
				.filter(|&id| {
					let span = self.sema.source_clauses.span(id);
					span.file_id == file_id
						&& (after..before).contains(&span.span.start)
				})
				.collect();
			let nested: Vec<SourceClauseId> = written
				.iter()
				.flat_map(|&id| {
					self.sema.source_clauses.get(id).bindings.iter()
				})
				.flat_map(|binding| match &binding.kind {
					BindingRequirement::Bound(_, nested) => nested.to_vec(),
					BindingRequirement::Equals(..)
					| BindingRequirement::Representable(..)
					| BindingRequirement::Compare(..) => Vec::new(),
				})
				.collect();
			written
				.into_iter()
				.filter(|id| !nested.contains(id))
				.collect()
		}

		/// `name` is looked up directly against the trait's own member
		/// bindings, same reasoning as `signatures::tests::TestCase`'s own
		/// `assoc_type_signature` — `Trait::Assoc` isn't a resolvable path
		/// yet.
		fn assoc_type_index(
			&self,
			trait_index: TraitIdx,
			name: &str,
		) -> AliasIdx {
			let symbol = self
				.strings
				.get(name)
				.expect("already interned from source");
			let trait_decl = &self.sema.decls.traits[usize::from(trait_index)];
			let &member_index =
				trait_decl.bindings.get(&symbol).unwrap_or_else(|| {
					panic!(
						"expected the trait to have an associated type `{name}`"
					)
				});
			let MemberKind::AssociatedType(index) =
				trait_decl.members[usize::from(member_index)].kind
			else {
				panic!("expected `{name}` to be an associated type");
			};
			index
		}

		fn bound_formatter(&self) -> BoundFormatter<'_> {
			self.sema.bound_formatter(&self.strings)
		}
	}

	#[test]
	fn function_types_format_nested_tuples_and_recovery_placeholders() {
		let mut case = TestCase::new("");
		let tuple = case
			.sema
			.types
			.intern_tuple(&[TypeIndex::I32, TypeIndex::ERROR]);
		let var = case.sema.types.intern(Type::InferVar(InferVarIdx::new(0)));
		let param = case.sema.types.intern_tuple(&[tuple, var]);
		let function = case.sema.types.intern(Type::TypedFuncref {
			param,
			result: TypeIndex::NEVER,
		});
		assert_eq!(
			case.type_formatter().display_type(function),
			"func((i32, {unknown}), ?0) -> !"
		);
	}

	#[test]
	fn memory_qualified_types_preserve_ownership_and_shape() {
		let mut case = TestCase::new("func allocate<M>() {}");
		let memory = case.type_param("allocate", "M");
		let slice = case.sema.types.intern(Type::Slice { of: TypeIndex::I32 });
		let slice = case.sema.types.intern(Type::Pointer {
			to: slice,
			memory,
			ownership: Ownership::Shared,
		});
		let pointer = case.sema.types.intern(Type::Pointer {
			to: slice,
			memory,
			ownership: Ownership::Exclusive,
		});
		let four = case.sema.types.intern(Type::value(4));
		let array = case.sema.types.intern(Type::Array {
			of: TypeIndex::I32,
			length: four,
		});
		let to_array = case.sema.types.intern(Type::Pointer {
			to: array,
			memory,
			ownership: Ownership::Exclusive,
		});
		let formatter = case.type_formatter();
		assert_eq!(formatter.display_type(pointer), "M::*M::&[i32]");
		assert_eq!(formatter.display_type(to_array), "M::*[i32; 4]");
		assert_eq!(formatter.display_type(array), "[i32; 4]");
	}

	#[test]
	fn named_functions_and_associated_types_keep_names_and_qualification() {
		let mut case = TestCase::new(indoc! {"
			trait Iterable { type Item; }
			func iterate<T: Iterable>() {}
		"});
		let param = case.type_param("iterate", "T");
		let DeclKind::Trait(trait_index) = case.definition("Iterable") else {
			panic!("expected Iterable to be a trait");
		};
		let assoc_type_index = case.assoc_type_index(trait_index, "Item");
		let projection =
			case.sema.types.intern_projection(assoc_type_index, param);
		let function = case
			.sema
			.types
			.intern_function(case.function("iterate"), &[param]);
		let formatter = case.type_formatter();
		assert_eq!(formatter.display_type(function), "iterate<T>");
		assert_eq!(formatter.display_type(projection), "<T as Iterable>::Item");
	}

	#[test]
	fn a_projection_through_its_only_bound_is_written_short_in_scope() {
		let case = TestCase::new(indoc! {"
			trait Memory { type Size; }
			func f<M: Memory>(size: M::Size) {}
		"});
		assert_eq!(
			case.display_param("f", 0),
			["M::Size", "<M as Memory>::Size"]
		);
	}

	#[test]
	fn a_projection_two_bounds_declare_stays_qualified() {
		let case = TestCase::new(indoc! {"
			trait Memory { type Size; }
			trait Table { type Size; }
			func f<M: Memory + Table>(size: <M as Memory>::Size) {}
		"});
		assert_eq!(
			case.display_param("f", 0),
			["<M as Memory>::Size", "<M as Memory>::Size"]
		);
	}

	/// `Item: Element` is the declaration's own bound, not an assumption, so
	/// `Value` is selected through it even where nothing is assumed.
	#[test]
	fn a_projection_through_a_projection_is_written_short_at_each_step() {
		let case = TestCase::new(indoc! {"
			trait Element { type Value; }
			trait Container { type Item: Element; }
			func f<C: Container>(value: C::Item::Value) {}
		"});
		assert_eq!(
			case.display_param("f", 0),
			["C::Item::Value", "<C as Container>::Item::Value"]
		);
	}

	#[test]
	fn a_projection_through_a_supertrait_is_written_short() {
		let case = TestCase::new(indoc! {"
			trait Memory { type Size; }
			trait Growable: Memory {}
			func f<M: Growable>(size: M::Size) {}
		"});
		assert_eq!(
			case.display_param("f", 0),
			["M::Size", "<M as Memory>::Size"]
		);
	}

	#[test]
	fn a_trait_constant_through_its_only_bound_is_written_short_in_scope() {
		let case = TestCase::new(indoc! {"
			trait Array { const LEN: u32; }
			func f<A: Array>() {}
		"});
		let DeclKind::Trait(trait_index) = case.definition("Array") else {
			panic!("expected Array to be a trait");
		};
		let symbol = case.strings.get("LEN").unwrap();
		let Some(MemberKind::Constant(constant)) =
			case.sema.decls.declared_trait_member(trait_index, symbol)
		else {
			panic!("expected Array to declare LEN");
		};
		let param = case.type_param("f", "A");
		let frame =
			case.sema.functions[usize::from(case.function("f"))].generic_params;
		let env = case.sema.assumption_envs.written(frame);
		let scoped = case.sema.type_formatter_in(&case.strings, env);
		assert_eq!(scoped.display_constant(constant, &[param]), "A::LEN");
		assert_eq!(
			case.type_formatter().display_constant(constant, &[param]),
			"<A as Array>::LEN"
		);
	}

	#[test]
	fn bound_lists_preserve_written_order_without_expanding_supertraits() {
		let case = TestCase::new(indoc! {"
			trait Base {}
			trait A: Base {}
			trait B {}
			func subject<T, U: A, V: B + A + B>() {}
		"});
		let formatter = case.bound_formatter();
		for (param, expected) in [("T", ""), ("U", "A"), ("V", "B + A + B")] {
			assert_eq!(
				formatter
					.display_bounds(&case.declared_clauses("subject", param)),
				expected
			);
		}
	}

	#[test]
	fn bound_only_associated_binding_keeps_its_where_clause() {
		let case = TestCase::new(indoc! {"
			trait Unsigned {}
			trait Store { type Size; }
			func grow<S: Store::{ Size: Unsigned }>() {}
		"});
		assert_eq!(
			case.bound_formatter()
				.display_bounds(&case.declared_clauses("grow", "S")[..1]),
			"Store::{ Size: Unsigned }"
		);
	}

	#[test]
	fn nested_bounds_and_equalities_share_type_formatting() {
		let case = TestCase::new(indoc! {"
			trait Plain {}
			trait Leaf {}
			trait Inner { type Value; }
			trait Outer { type Item; type Count; }
			struct Wrapper<T>( value: T );
			func subject<T, S: Outer::{
				Item: Inner::{ Value == Wrapper<T> } + Leaf,
				Count == u32
			} + Plain>() {}
		"});
		assert_eq!(
			case.bound_formatter()
				.display_bounds(&case.declared_clauses("subject", "S")),
			"Outer::{ Item: Inner::{ Value == Wrapper<T> } + Leaf, Count == u32 } + Plain"
		);
	}
	/// `(u32, u32, ..., ...)`, the first `fit` elements of a long tuple of
	/// `u32` and the rest elided.
	fn elided_u32s(fit: usize) -> String {
		format!("({}, ...)", vec!["u32"; fit].join(", "))
	}

	#[test]
	fn a_type_within_the_budget_is_written_whole() {
		let mut case = TestCase::new("");
		let tuple = case.sema.types.intern_tuple(&[TypeIndex::U32; 4]);
		assert_eq!(
			case.type_formatter().display_type(tuple),
			"(u32, u32, u32, u32)"
		);
	}

	#[test]
	fn a_long_list_ends_in_an_ellipsis_once_the_budget_is_spent() {
		let mut case = TestCase::new("");
		let tuple = case.sema.types.intern_tuple(&[TypeIndex::U32; 30]);
		assert_eq!(case.type_formatter().display_type(tuple), elided_u32s(13));
	}

	#[test]
	fn an_ellipsis_stands_for_the_rest_of_the_enclosing_lists() {
		// The `u8` after the long tuple is part of the elided rest, so the
		// outer list adds no `, ...` of its own.
		let mut case = TestCase::new("");
		let inner = case.sema.types.intern_tuple(&[TypeIndex::U32; 30]);
		let outer = case.sema.types.intern_tuple(&[inner, TypeIndex::U8]);
		assert_eq!(
			case.type_formatter().display_type(outer),
			format!("({})", elided_u32s(13))
		);
	}

	#[test]
	fn a_part_after_its_parents_own_text_is_elided_on_its_own() {
		let mut case = TestCase::new("");
		let param = case.sema.types.intern_tuple(&[TypeIndex::U32; 30]);
		let function = case.sema.types.intern(Type::TypedFuncref {
			param,
			result: TypeIndex::U8,
		});
		assert_eq!(
			case.type_formatter().display_type(function),
			// `func` spends four bytes of the budget, one element's worth.
			format!("func{} -> ...", elided_u32s(12))
		);
	}

	#[test]
	fn a_type_far_larger_than_its_interned_form_prints_in_bounded_length() {
		// 300 interned tuples, 2^300 leaves: only the start is ever visited,
		// and every bracket it opened is closed.
		let mut case = TestCase::new("");
		let mut doubled = TypeIndex::U8;
		for _ in 0..300 {
			doubled = case.sema.types.intern_tuple(&[doubled, doubled]);
		}
		let depth = TYPE_DISPLAY_BUDGET;
		assert_eq!(
			case.type_formatter().display_type(doubled),
			format!("{}...{}", "(".repeat(depth), ")".repeat(depth))
		);
	}

	#[test]
	fn the_budget_counts_from_where_the_type_starts() {
		// A message written before the type does not spend its budget.
		let mut case = TestCase::new("");
		let short = case.sema.types.intern_tuple(&[TypeIndex::U32; 4]);
		let long = case.sema.types.intern_tuple(&[TypeIndex::U32; 30]);
		let formatter = case.type_formatter();
		let prefix = "x".repeat(2 * TYPE_DISPLAY_BUDGET);
		let mut buffer = prefix.clone();
		formatter.write_type(&mut buffer, short);
		assert_eq!(&buffer[prefix.len()..], "(u32, u32, u32, u32)");
		let mut buffer = prefix.clone();
		formatter.write_type(&mut buffer, long);
		assert_eq!(&buffer[prefix.len()..], elided_u32s(13));
	}
}
