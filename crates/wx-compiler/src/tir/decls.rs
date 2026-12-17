//! Phase 1 — the prescan. Walks every item in every file, allocates its TIR
//! entry and claims its name, and records it in `ast_nodes` for the
//! demand-driven signature pass to pick up. Import and export names are
//! decoded and interned here; no body checking happens in this phase.

// use super::*;

use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::ops::Range;

use codespan_reporting::diagnostic::Diagnostic;
use string_interner::symbol::SymbolU32;

use crate::{
	ast::{self, Keyword, Spanned, StringInterner},
	diagnostics::{DiagnosticCode, SourceSpan, TextOffset, TextSpan},
	index::index_newtype,
	tir::{
		body::BodyOwner,
		imports::{ImportResolver, report_unresolved_imports},
		literals::unescape_string_literal,
		ownership::BindingMode,
		resolutions::{NameResolutions, Reference, Route, Site},
	},
	vfs::{FileId, Files, Package, PackageId},
};

// `'ast` (the packages and the trees) is kept separate from `'ctx`
// (`diagnostics`/`strings`/`files`) so that building a registry doesn't pin
// down how long the caller's diagnostics list or string interner stay
// borrowed. `build()` hands `ast_nodes` back beside `Declarations`, for
// Phase 2's demand-driven signature pass to walk; each entry names its
// node by id in its file's tree, so neither borrows the trees.
struct DeclarationsBuilder<'ast, 'ctx> {
	diagnostics: &'ctx mut Vec<Diagnostic<FileId>>,
	strings: &'ctx mut StringInterner,
	files: &'ctx Files,
	root_package: PackageId,
	/// What a package instance looks its key up in: each
	/// package's manifest-declared dependencies.
	packages: &'ast [Package],
	/// Every file's syntax tree, by its `FileId`.
	asts: &'ast [ast::AST],

	namespaces: Namespaces,
	modules: Vec<ModuleDecl>,
	imports: Vec<ImportDecl>,
	ast_nodes: Vec<AstEntry>,
	exports: FxHashMap<SymbolU32, ExportEntrySource>,
	import_entries: FxHashMap<ItemLoc, ImportEntry>,
	/// Each package's `package type`/`package const` members by key,
	/// indexed by `PackageId`, to report one key declared in two modules.
	package_members: Vec<FxHashMap<SymbolU32, PackageMember>>,
	traits: Vec<TraitDecl>,
	trait_impls: Vec<TraitImplDecl>,
	inherent_impls: Vec<InherentImplDecl>,
	structs: Vec<StructDecl>,
	fields: FieldArena,
	params: ParamArena,
	aliases: Vec<AliasDecl>,
	enums: Vec<EnumDecl>,
	typesets: Vec<TypesetDecl>,
	functions: Vec<FunctionDecl>,
	memories: Vec<MemoryDecl>,
	globals: Vec<GlobalDecl>,
	constants: Vec<ConstDecl>,
	package_params: Vec<PackageParamDecl>,
	package_param_lists: Vec<Vec<PackageParamIdx>>,
	use_items: Vec<UseItemDecl>,
	use_paths: Vec<UsePathSegment>,
	intrinsics: IntrinsicDefs,
	// Keyed by local (alias-or-original) name, not the name as written at the `use` site.
	pending_named_imports:
		FxHashMap<(Scope, SymbolU32), SmallVec<[UseItemIndex; 1]>>,
	/// Every glob `use` item — `pub` or not — grouped by the namespace it's
	/// *declared* in — no name dimension, unlike `pending_named_imports`,
	/// since a glob doesn't claim one. Lets glob resolution find "what does
	/// this namespace glob-import" without scanning every `use_items` entry.
	/// Covers private globs too (not just `pub` re-exports) because
	/// `imports::compute_glob_item` chases *every* glob a target declares
	/// before adding its own edge — the graph `indirect_lookup` walks at
	/// lookup time includes private edges just as much as `pub` ones, so
	/// cycle detection has to see the whole graph, not just its `pub`
	/// subset.
	pending_glob_targets: FxHashMap<Scope, SmallVec<[UseItemIndex; 1]>>,
}

index_newtype!(UsePathIndex);
index_newtype!(UseItemIndex);
index_newtype!(PackageInstanceIdx);
index_newtype!(PackageChainIdx);

impl PackageChainIdx {
	pub(super) const EMPTY: Self = Self::new(0);
}

/// What a [`PackageInstanceDecl`] represents: a package's own implicit
/// `package` self-instance, a resolved dependency key from `wx.json`, or an
/// unknown key (already reported where scanned).
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub enum PackageInstanceKind {
	/// Each package's implicit `package` self-instance (`core` included).
	SelfPackage(PackageId),
	/// A resolved `use package("key")...` dependency site.
	Dependency {
		key: Spanned<SymbolU32>,
		package: PackageId,
	},
	/// A `use package("key")...` whose key is not declared in `wx.json`.
	Unknown { key: Spanned<SymbolU32> },
}

/// One package instance: either the implicit self-instance of a package
/// (`package` / `core`), or an explicit `use package("key")...` site.
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct PackageInstanceDecl {
	/// The scope where this instance is written (or the package's root scope
	/// for a self-package instance).
	pub scope: Scope,
	pub kind: PackageInstanceKind,
}

impl PackageInstanceDecl {
	pub fn is_self_package(&self) -> bool {
		matches!(self.kind, PackageInstanceKind::SelfPackage(_))
	}

	pub fn package(&self) -> Option<PackageId> {
		match self.kind {
			PackageInstanceKind::SelfPackage(package)
			| PackageInstanceKind::Dependency { package, .. } => Some(package),
			PackageInstanceKind::Unknown { .. } => None,
		}
	}

	pub fn key(&self) -> Option<Spanned<SymbolU32>> {
		match self.kind {
			PackageInstanceKind::SelfPackage(_) => None,
			PackageInstanceKind::Dependency { key, .. }
			| PackageInstanceKind::Unknown { key } => Some(key),
		}
	}
}

#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub(super) enum UsePathSegment {
	Name {
		segment: Spanned<SymbolU32>,
		parent: Option<UsePathIndex>,
	},
	/// `package("name")`: a dependency package root in a `use` tree.
	Package {
		instance: PackageInstanceIdx,
		name: SymbolU32,
		span: TextSpan,
	},
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub enum UseItemKind {
	Name {
		name: Spanned<SymbolU32>,
		alias: Option<Spanned<SymbolU32>>,
		prefix: Option<UsePathIndex>,
	},
	Glob {
		path: UsePathIndex,
		/// The `x::*` span — the path through the star, never the `use`
		/// keyword — for diagnostics that need to blame this glob
		/// specifically. For a glob nested in a group (`use a::{b::*, c}`)
		/// this covers only `b::*`, since a span reaching back to `a`
		/// wouldn't be a contiguous range of source.
		span: TextSpan,
	},
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct UseItemDecl {
	pub namespace: Scope,
	pub pub_at: Option<TextOffset>,
	pub kind: UseItemKind,
}

/// What a path's final name must denote in its context: `resolve_type_path`,
/// `resolve_trait_bound_path` and `resolve_trait` make those decisions in the
/// checker, and import resolution `Namespace`'s.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum NameUse {
	/// A value, for example a function called in an expression.
	Value,
	/// A constant argument, for example an array's length: a constant or
	/// an enum's variant.
	Constant,
	/// A pattern path: a struct/enum to destructure, or a constant/variant
	/// to compare with. Bare constants need the `const` pattern marker.
	Pattern,
	/// A type, for example a parameter's annotation or `type Item = X`.
	Type,
	/// A generic or package argument: either a type or a constant.
	TypeArgument,
	/// A bound (`T: X`, `trait Y: X`) or `<T as X>`: a trait or typeset.
	Bound,
	/// The trait in `impl T: X`: a declared trait, never a typeset.
	Trait,
	/// A `use` path's segment with more after it, or its first: a namespace
	/// the path continues into.
	Namespace,
	/// A `use` path's last segment after a prefix: anything, since the leaf
	/// binds whatever the name binds.
	Import,
}

impl NameUse {
	/// Whether a declaration can end a path in this context.
	pub(super) fn takes(self, kind: DeclKind) -> bool {
		match (self, kind.type_role()) {
			(NameUse::Import, _) => true,
			(NameUse::Value, _) => matches!(
				kind,
				DeclKind::Struct(_)
					| DeclKind::Enum(_)
					| DeclKind::Function(_)
					| DeclKind::Memory(_)
					| DeclKind::Global(_)
					| DeclKind::EnumVariant(_)
					| DeclKind::Const(_)
					| DeclKind::PackageConst(_)
			),
			(NameUse::Constant, _) => {
				matches!(
					kind,
					DeclKind::Const(_)
						| DeclKind::EnumVariant(_)
						| DeclKind::PackageConst(_)
				)
			}
			(NameUse::Pattern, _) => matches!(
				kind,
				DeclKind::Struct(_)
					| DeclKind::Enum(_)
					| DeclKind::Const(_)
					| DeclKind::EnumVariant(_)
			),
			(NameUse::TypeArgument, role) => {
				role == Some(TypeRole::Type)
					|| matches!(
						kind,
						DeclKind::Const(_)
							| DeclKind::PackageConst(_)
							| DeclKind::EnumVariant(_)
					)
			}
			(_, None) => false,
			(NameUse::Type, Some(role)) => role == TypeRole::Type,
			(NameUse::Bound, Some(role)) => {
				matches!(role, TypeRole::Trait | TypeRole::TypeSet)
			}
			(NameUse::Trait, Some(role)) => role == TypeRole::Trait,
			// An enum is a type, and the namespace of its variants.
			(NameUse::Namespace, Some(role)) => {
				role == TypeRole::Namespace || matches!(kind, DeclKind::Enum(_))
			}
		}
	}

	/// Whether a member can end a path in this context, after a type or a
	/// trait (`Point::new`, `<T as Tr>::Item`).
	pub(super) fn takes_member(self, kind: MemberKind) -> bool {
		match self {
			NameUse::Value => matches!(
				kind,
				MemberKind::Function(_)
					| MemberKind::Method(_)
					| MemberKind::Constant(_)
			),
			NameUse::Constant | NameUse::Pattern => {
				matches!(kind, MemberKind::Constant(_))
			}
			NameUse::Type => matches!(kind, MemberKind::AssociatedType(_)),
			NameUse::TypeArgument => matches!(
				kind,
				MemberKind::AssociatedType(_) | MemberKind::Constant(_)
			),
			NameUse::Bound
			| NameUse::Trait
			| NameUse::Namespace
			| NameUse::Import => false,
		}
	}

	/// Whether completion may offer this declaration: it can end the path, or
	/// it is a namespace the path can continue into (`shapes::Square`). A
	/// value, pattern, or constant can also start from or construct/match
	/// through a type alias or package type (`FP(1)`, `Point::SIZE`).
	pub(super) fn admits(self, kind: DeclKind) -> bool {
		let prefix = match self {
			NameUse::Constant => matches!(
				kind,
				DeclKind::Struct(_)
					| DeclKind::Enum(_)
					| DeclKind::TypeAlias(_)
					| DeclKind::PackageType(_)
			),
			NameUse::Value | NameUse::Pattern => {
				matches!(
					kind,
					DeclKind::TypeAlias(_) | DeclKind::PackageType(_)
				)
			}
			_ => false,
		};
		self.takes(kind)
			|| kind.type_role() == Some(TypeRole::Namespace)
			|| prefix
	}
}

/// A declaration's role in type-like positions, independent of where it is
/// used. `NameUse` determines which roles a context accepts. A typeset
/// supplies a generated trait for bounds, but cannot be implemented directly.
/// A namespace can only be a prefix of a path to a type, trait or typeset.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum TypeRole {
	Type,
	Trait,
	TypeSet,
	Namespace,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct TraitDecl {
	/// Its row, in the table of the scope it is written in; a typeset's
	/// trait is a generated row beside the typeset's.
	pub loc: ItemLoc,
	/// The typeset this trait was generated for, whose signature query builds
	/// it; `None` for a written trait.
	pub typeset: Option<TypesetIdx>,
	#[cfg_attr(
		test,
		serde(serialize_with = "crate::testing::serialize_sorted_map")
	)]
	pub(super) bindings: FxHashMap<SymbolU32, MemberIdx>,
	pub members: Vec<TraitMemberDecl>,
	/// `INTRINSIC` for a trait only the compiler implements.
	pub attributes: Attributes,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct TraitImplDecl {
	pub file_id: FileId,
	/// Where the target type is written; a synthetic impl's is the name of
	/// the item it is synthesized for.
	pub target_span: TextSpan,
	pub namespace: Scope,
	pub members: Vec<TraitMemberDecl>,
	#[cfg_attr(
		test,
		serde(serialize_with = "crate::testing::serialize_sorted_map")
	)]
	pub(super) bindings: FxHashMap<SymbolU32, MemberIdx>,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct InherentImplDecl {
	pub file_id: FileId,
	/// Where the target type is written.
	pub target_span: TextSpan,
	pub namespace: Scope,
	#[cfg_attr(
		test,
		serde(serialize_with = "crate::testing::serialize_sorted_map")
	)]
	pub(super) bindings: FxHashMap<SymbolU32, MemberIdx>,
	pub members: Vec<InherentMemberDecl>,
}

/// Field identity only (names, each field's `pub`, lookup) — field *types* are
/// `signatures::StructSignature::field_types`, index-aligned with `fields`.
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct StructDecl {
	/// Its row, in the table of the scope it is written in.
	pub loc: ItemLoc,
	pub fields: FieldRange,
	/// How the fields are placed in linear memory.
	pub order: FieldOrder,
}

/// How a struct's fields are placed in linear memory.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum FieldOrder {
	/// In declaration order, as `#[fixed_order]` asks: a layout the program
	/// shares with something outside it.
	Fixed,
	/// In descending alignment, which leaves the least padding.
	Optimal,
}

/// The attributes written on a declaration that the compiler acts on. The
/// prescan admits only those that apply to the item they are written on,
/// so a function's never holds `FIXED_ORDER`. None of them changes a type or
/// an identity.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct Attributes(u8);

impl Attributes {
	/// `#[inline]`: every call of the function is to be replaced by its
	/// body.
	pub const INLINE: Self = Self(1 << 0);
	/// `#[fixed_order]`: a struct's fields keep declaration order.
	pub const FIXED_ORDER: Self = Self(1 << 1);
	/// `#[intrinsic]`: a bodiless function of a core package that the
	/// compiler implements, or a trait of one that only the compiler
	/// implements, each selected by its name. Never set outside core.
	pub const INTRINSIC: Self = Self(1 << 2);

	pub const fn empty() -> Self {
		Self(0)
	}

	pub const fn contains(self, other: Self) -> bool {
		self.0 & other.0 == other.0
	}

	fn insert(&mut self, other: Self) {
		self.0 |= other.0;
	}

	fn remove(&mut self, other: Self) {
		self.0 &= !other.0;
	}
}

/// An attribute the compiler knows. `#[memory_limits]` has arguments and
/// is read where a memory is lowered, so it has no flag.
#[derive(Clone, Copy, PartialEq, Eq)]
enum KnownAttribute {
	Inline,
	FixedOrder,
	MemoryLimits,
	Intrinsic,
}

impl KnownAttribute {
	const ALL: [Self; 4] = [
		Self::Inline,
		Self::FixedOrder,
		Self::MemoryLimits,
		Self::Intrinsic,
	];

	fn from_name(name: &str) -> Option<Self> {
		Self::ALL.into_iter().find(|known| known.name() == name)
	}

	fn name(self) -> &'static str {
		match self {
			Self::Inline => "inline",
			Self::FixedOrder => "fixed_order",
			Self::MemoryLimits => "memory_limits",
			Self::Intrinsic => "intrinsic",
		}
	}

	/// The kinds of item it can be written on.
	fn targets(self) -> &'static [AttributeTarget] {
		match self {
			Self::Inline => &[AttributeTarget::Function],
			Self::FixedOrder => &[AttributeTarget::Struct],
			Self::MemoryLimits => &[AttributeTarget::Memory],
			Self::Intrinsic => {
				&[AttributeTarget::FunctionDeclaration, AttributeTarget::Trait]
			}
		}
	}

	/// Whether it is written with a parenthesized argument list, rather
	/// than as its name alone.
	fn takes_arguments(self) -> bool {
		matches!(self, Self::MemoryLimits)
	}

	fn flag(self) -> Attributes {
		match self {
			Self::Inline => Attributes::INLINE,
			Self::FixedOrder => Attributes::FIXED_ORDER,
			Self::MemoryLimits => Attributes::empty(),
			Self::Intrinsic => Attributes::INTRINSIC,
		}
	}
}

/// What an attribute is written on, as far as which attributes apply.
#[derive(Clone, Copy, PartialEq, Eq)]
enum AttributeTarget {
	/// A function with a body: free, an impl's, or a trait's default.
	Function,
	/// A free function declared without one.
	FunctionDeclaration,
	/// A trait's function without a default body.
	RequiredFunction,
	Struct,
	Memory,
	Enum,
	Constant,
	Global,
	TypeAlias,
	Trait,
	Typeset,
	AssociatedType,
}

impl AttributeTarget {
	fn description(self) -> &'static str {
		match self {
			Self::Function => "a function with a body",
			Self::FunctionDeclaration => "a function without a body",
			Self::RequiredFunction => "a trait's required function",
			Self::Struct => "a struct",
			Self::Memory => "a memory",
			Self::Enum => "an enum",
			Self::Constant => "a constant",
			Self::Global => "a global",
			Self::TypeAlias => "a type alias",
			Self::Trait => "a trait",
			Self::Typeset => "a typeset",
			Self::AssociatedType => "an associated type",
		}
	}

	/// What an item's attributes are written on; `None` for the kinds that
	/// take none.
	fn of_item(item: &ast::Item) -> Option<Self> {
		Some(match item {
			ast::Item::Function { body: Some(_), .. } => Self::Function,
			ast::Item::Function { body: None, .. } => Self::FunctionDeclaration,
			ast::Item::Struct { .. } => Self::Struct,
			ast::Item::Memory { .. } => Self::Memory,
			ast::Item::Enum { .. } => Self::Enum,
			ast::Item::Const { .. } | ast::Item::PackageConst { .. } => {
				Self::Constant
			}
			ast::Item::Global { .. } => Self::Global,
			ast::Item::TypeAlias { .. } | ast::Item::PackageType { .. } => {
				Self::TypeAlias
			}
			ast::Item::Trait { .. } => Self::Trait,
			ast::Item::TypeSet { .. } => Self::Typeset,
			ast::Item::Export { .. }
			| ast::Item::ExportBlock { .. }
			| ast::Item::Import { .. }
			| ast::Item::InherentImpl { .. }
			| ast::Item::TraitImpl { .. }
			| ast::Item::Module { .. }
			| ast::Item::ModuleDeclaration { .. }
			| ast::Item::Use { .. } => return None,
		})
	}

	/// What an impl's or a trait's member is: a function, a trait's required
	/// function, a constant or an associated type; `None` for the kinds of
	/// item neither holds.
	fn of_member(item: &ast::Item) -> Option<Self> {
		Some(match item {
			ast::Item::Function { body: Some(_), .. } => Self::Function,
			ast::Item::Function { body: None, .. } => Self::RequiredFunction,
			ast::Item::Const { .. } => Self::Constant,
			ast::Item::TypeAlias { .. } => Self::AssociatedType,
			_ => return None,
		})
	}
}

/// A run of `Declarations::fields`: a struct's fields, or an enum's repr
/// (`enum Ordering(pub value: i8)`), written and read the same way. A
/// `FieldIdx` is a position in its owner's run; the types are the owner's
/// signature's (`field_types`), index-aligned with it.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct FieldRange {
	start: u32,
	len: u32,
}

impl FieldRange {
	pub fn len(self) -> usize {
		self.len as usize
	}

	pub fn is_empty(self) -> bool {
		self.len == 0
	}

	fn range(self) -> std::ops::Range<usize> {
		self.start as usize..(self.start + self.len) as usize
	}
}

/// Every declared field, each owner's one contiguous run, as columns. What
/// checking reads is kept apart from where it is written: a lookup scans
/// `names` alone, an access check reads `visibility`, and only a diagnostic or
/// the language server reads `name_spans`.
#[derive(Default)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct FieldArena {
	/// Each field's name, `None` for one the parser reported missing.
	names: Vec<Option<SymbolU32>>,
	/// Each field's `pub`.
	visibility: Vec<Visibility>,
	/// Where each field's name is written; an empty span at the field's start
	/// for a missing one, which is never read, since `names` already says
	/// it has none.
	name_spans: Vec<TextSpan>,
	/// Each field's `mut`: it may be written in place after the value is
	/// built. Without it, only a whole new value replaces it.
	mut_spans: Vec<Option<TextSpan>>,
}

impl FieldArena {
	/// Each field's name, in declaration order.
	pub fn names(&self, fields: FieldRange) -> &[Option<SymbolU32>] {
		&self.names[fields.range()]
	}

	/// Each field's visibility, index-aligned with [`Self::names`].
	pub fn visibility(&self, fields: FieldRange) -> &[Visibility] {
		&self.visibility[fields.range()]
	}

	/// The field's name, `None` for one the parser reported missing.
	pub fn name(
		&self,
		fields: FieldRange,
		field: FieldIdx,
	) -> Option<SymbolU32> {
		self.names(fields)[usize::from(field)]
	}

	/// Where the field's name is written: what a diagnostic or the language
	/// server points at. Meaningful only for a named field.
	pub fn name_span(&self, fields: FieldRange, field: FieldIdx) -> TextSpan {
		self.name_spans[fields.range()][usize::from(field)]
	}

	/// Where the field's `mut` is written, if it is.
	pub fn mut_span(
		&self,
		fields: FieldRange,
		field: FieldIdx,
	) -> Option<TextSpan> {
		self.mut_spans[fields.range()][usize::from(field)]
	}

	/// `field`, written at `span`.
	fn push(&mut self, field: &ast::StructField, span: TextSpan) {
		let name = (!field.binding.is_missing()).then_some(field.binding.name);
		self.names.push(name.map(|name| name.inner));
		self.visibility.push(Visibility::from(field.pub_at));
		self.name_spans.push(
			name.map_or(TextSpan::new(span.start, span.start), |name| {
				name.span
			}),
		);
		self.mut_spans.push(field.binding.mut_span());
	}

	/// The field named `name`: its first occurrence, as a duplicate is
	/// reported and keeps its slot but is not reachable by name. A scan: a
	/// run of fields is short, and comparing its symbols in place is cheaper
	/// than a map per owner.
	pub fn lookup(
		&self,
		fields: FieldRange,
		name: SymbolU32,
	) -> Option<FieldIdx> {
		self.names(fields)
			.iter()
			.position(|&field| field == Some(name))
			.map(|at| FieldIdx::new(at as u32))
	}

	/// Whether every field has a name: only then can its owner be
	/// constructed (`P({ x: 1, y: 2 })`) or destructured by name.
	pub fn is_fully_named(&self, fields: FieldRange) -> bool {
		self.names(fields).iter().all(Option::is_some)
	}
}

/// A run of `Declarations::params`: one function's parameters. A `ParamIdx`
/// is a position in it; the types are the function's signature's
/// (`param_types`), index-aligned with it.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct ParamRange {
	start: u32,
	len: u32,
}

impl ParamRange {
	pub fn len(self) -> usize {
		self.len as usize
	}

	pub fn is_empty(self) -> bool {
		self.len == 0
	}

	fn range(self) -> std::ops::Range<usize> {
		self.start as usize..(self.start + self.len) as usize
	}
}

/// Every function's parameters, each function's one contiguous run, as
/// columns, split as `FieldArena` is: the names a call by name is matched
/// against, and where each is written.
#[derive(Default)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct ParamArena {
	/// Each parameter's name, `None` for one the parser reported missing.
	names: Vec<Option<SymbolU32>>,
	/// Where each parameter's name is written; an empty span at the
	/// parameter's start for a missing one, which is never read.
	name_spans: Vec<TextSpan>,
	/// Each parameter's binding mode (`Owned`, `&`, or `&mut`), index-aligned
	/// with [`Self::names`].
	modes: Vec<BindingMode>,
}

impl ParamArena {
	/// Each parameter's name, in declaration order.
	pub fn names(&self, params: ParamRange) -> &[Option<SymbolU32>] {
		&self.names[params.range()]
	}

	/// The parameter's name, `None` for one the parser reported missing.
	pub fn name(&self, params: ParamRange, param: usize) -> Option<SymbolU32> {
		self.names(params)[param]
	}

	/// Where the parameter's name is written. Meaningful only for a named
	/// one.
	pub fn name_span(&self, params: ParamRange, param: usize) -> TextSpan {
		self.name_spans[params.range()][param]
	}

	/// Each parameter's binding mode, in declaration order.
	pub fn modes(&self, params: ParamRange) -> &[BindingMode] {
		&self.modes[params.range()]
	}

	/// The binding mode of parameter `param`, or `Owned` if out of range.
	pub fn mode(&self, params: ParamRange, param: usize) -> BindingMode {
		self.modes(params)
			.get(param)
			.copied()
			.unwrap_or(BindingMode::Owned)
	}

	/// Whether any parameter in `params` is borrowed (`&` or `&mut`).
	pub fn has_borrows(&self, params: ParamRange) -> bool {
		self.modes(params).iter().any(|mode| !mode.is_owned())
	}
}

/// What declares a list of fields: a struct, or an enum, whose fields are its
/// repr.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum FieldOwner {
	Struct(StructIdx),
	Enum(EnumIdx),
}

impl FieldOwner {
	/// Its row, in the table of the scope it is written in.
	pub fn loc(self, decls: &Declarations) -> ItemLoc {
		match self {
			FieldOwner::Struct(index) => decls.structs[usize::from(index)].loc,
			FieldOwner::Enum(index) => decls.enums[usize::from(index)].loc,
		}
	}

	pub fn fields(self, decls: &Declarations) -> FieldRange {
		match self {
			FieldOwner::Struct(index) => {
				decls.structs[usize::from(index)].fields
			}
			FieldOwner::Enum(index) => decls.enums[usize::from(index)].fields,
		}
	}

	/// `"struct"` or `"enum"`, for diagnostics.
	pub fn noun(self) -> &'static str {
		match self {
			FieldOwner::Struct(_) => "struct",
			FieldOwner::Enum(_) => "enum",
		}
	}
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct EnumDecl {
	/// Its row, in the table of the scope it is written in.
	pub loc: ItemLoc,
	pub namespace: NamespaceIdx,
	/// The enum's variants, in written order, a duplicate name included: a
	/// variant is a constant of the enum's type, and an enum's variants are
	/// one run of `constants`, so a variant's position is what its implicit
	/// value counts from.
	///
	/// Invariant: the run is contiguous. The enum's scan pushes all of its
	/// variants with one `extend` and nothing pushes a constant in between, so
	/// the variant before `c` is `c - 1` while that is still in the range. Any
	/// change to how variants are pushed must keep them together.
	pub variants: Range<ConstIdx>,
	/// The repr, written as a struct's fields (`enum Ordering(pub value: i8)`)
	/// and read as one's (`Ordering(n)`, `o.value`, where its `pub` allows).
	/// Its value is always one of the variants, so it is never written or
	/// constructed from, whatever its visibility.
	pub fields: FieldRange,
}

/// `typeset X: A + B { m1, m2 }` — `trait_index` is a generated trait with
/// no AST node of its own (`TraitDecl::typeset` names this typeset). Its
/// data, the supertraits from `: A + B`, is written by this typeset's
/// signature query, so forcing the trait means forcing `SignatureQuery::Typeset`.
/// `member_impls` is index-aligned with the AST's own `members` list: one
/// generated `impl <trait_index> for <member>` per written member, filled in
/// with the member's resolved type by that same query.
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct TypesetDecl {
	/// Its row, in the table of the scope it is written in.
	pub loc: ItemLoc,
	pub trait_index: TraitIdx,
	pub member_impls: Box<[TraitImplIdx]>,
}

/// Shared by a free function, a trait member, and an impl method — one
/// arena, the same reason `signatures::FunctionSignature` covers all
/// three. Field *types* stay in that struct, index-aligned with `params`
/// here, same split as `StructDecl`/`StructSignature`.
///
/// Every function is its own type, so each has `function_impls`, its
/// synthetic `impl Call` and `impl Function`.
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct FunctionDecl {
	/// Its row, in the table of the scope it, or its trait or impl, is
	/// written in.
	pub loc: ItemLoc,
	/// Where its `func` keyword is written.
	pub func_at: TextOffset,
	pub owner: MemberOwner,
	/// Its parameters' run of `Declarations::params`.
	pub params: ParamRange,
	pub function_impls: FunctionImpls,
	/// Only ever `INLINE`, and only on a function with a body.
	pub attributes: Attributes,
}

/// Where a function, a constant or an alias is declared: directly in a scope
/// (a free or imported one), or as a member of a trait or impl. A trait's
/// declaration is reached through the impl its `Self` selects.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub enum MemberOwner {
	Free,
	Trait(TraitIdx),
	InherentImpl(InherentImplIdx),
	TraitImpl(TraitImplIdx),
}

/// A function's synthetic `impl <function>: Call`, which holds `Args` and
/// `Result`, and its `impl <function>: Function`, which declares nothing
/// (like a `global mut`'s `GlobalMut` impl). Pre-allocated for the same
/// reason as `MemoryDecl`'s own fields.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct FunctionImpls {
	pub call_impl_index: TraitImplIdx,
	pub args_assoc_type_index: AliasIdx,
	pub result_assoc_type_index: AliasIdx,
	pub function_impl_index: TraitImplIdx,
}

/// Identity shared by local and imported memories. The written size
/// expression remains in the AST for later resolution.
///
/// `trait_impl_index`/`size_assoc_type_index` are this memory's synthetic
/// `impl <memory>: Memory` — pre-allocated unconditionally, here. Like a
/// typeset's generated impls (see `TypesetDecl`), nothing forces these
/// through a query of their own: they're populated as a side effect of
/// resolving this memory's own signature. Allocating the slot never depends
/// on `IntrinsicDefs::memory` — it's just an index and a name, no reference
/// to the `Memory` trait itself. That trait is only needed later, to bucket
/// this impl for dispatch (`impls.rs`); if core never declared one, that's
/// where it's diagnosed as the broken-core error it is, not something
/// every reader of this struct has to keep re-checking for.
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct MemoryDecl {
	/// Its row, in the table of the scope it is written in.
	pub loc: ItemLoc,
	pub trait_impl_index: TraitImplIdx,
	pub size_assoc_type_index: AliasIdx,
	/// What its `#[memory_limits]` says; both bounds `None` without one, and
	/// for an imported memory, which takes the host's memory of any size.
	pub limits: MemoryLimits,
}

/// A memory's page limits, as `#[memory_limits{ min_pages = .., max_pages =
/// .. }]` writes them: counts of 64 KiB pages, `None` for a bound left out.
/// Recorded as written; whether a count fits the memory is the checker's
/// (`Semantics::check_memory_limits`), since it depends on the memory's
/// `Size`.
#[derive(Clone, Copy, Default)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct MemoryLimits {
	pub min_pages: Option<Spanned<u64>>,
	pub max_pages: Option<Spanned<u64>>,
}

/// Identity shared by local and imported globals. The written value type
/// remains in the AST for later resolution (and may be entirely absent —
/// `global x = 0;` infers it from the value, which needs the body phase
/// this architecture doesn't have yet).
///
/// `trait_impl_index`/`value_assoc_type_index` are this global's synthetic
/// `impl <global>: Global`, unconditionally pre-allocated for the same
/// reason as `MemoryDecl`'s own fields. `mut_trait_impl_index` is the
/// additional `impl <global>: GlobalMut` a `global mut` declaration also
/// gets (`GlobalMut` declares no members of its own — an empty impl is
/// enough to make it a dispatch candidate) — genuinely absent for a
/// non-`mut` global, unlike the other two fields.
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct GlobalDecl {
	/// Its row, in the table of the scope it is written in.
	pub loc: ItemLoc,
	pub trait_impl_index: TraitImplIdx,
	pub value_assoc_type_index: AliasIdx,
	pub mut_trait_impl_index: Option<TraitImplIdx>,
}

/// Identity of a free, trait, or impl constant. Its type and value are
/// resolved in later phases.
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct ConstDecl {
	/// Its row: a variant's in its enum's table, any other constant's in
	/// the table of the scope it, or its trait or impl, is written in.
	pub loc: ItemLoc,
	/// An enum's variant is free: it is no trait's or impl's member.
	pub owner: MemberOwner,
}

/// A declared type that stands for another: a free type alias, a trait's
/// associated type, an impl's value for one, or an inherent impl's alias. A trait's declaration and
/// each impl's value have identities of their own; declared bounds and impl
/// target types remain in the AST for resolution.
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct AliasDecl {
	/// Its row, in the table of the scope it, or its trait or impl, is
	/// written in (or its generator, for a function's, memory's or global's
	/// impl).
	pub loc: ItemLoc,
	/// `Free` for a type alias, a primitive included.
	pub owner: MemberOwner,
}

index_newtype!(DeclIdx);
index_newtype!(MemberIdx);
index_newtype!(ModuleIdx);
index_newtype!(ImportIdx);
index_newtype!(TraitIdx);
index_newtype!(InherentImplIdx);
index_newtype!(TraitImplIdx);
index_newtype!(StructIdx);
index_newtype!(FieldIdx);
index_newtype!(EnumIdx);
index_newtype!(TypesetIdx);
index_newtype!(AliasIdx);
index_newtype!(FunctionIdx);
index_newtype!(MemoryIdx);
index_newtype!(GlobalIdx);
index_newtype!(ConstIdx);
index_newtype!(PackageParamIdx);

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum PackageParamKind {
	Type,
	Const,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct PackageParamDecl {
	pub loc: ItemLoc,
	pub package: PackageId,
	/// Parameter position within `package`'s parameter frame.
	pub index: u32,
	pub kind: PackageParamKind,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct TraitMemberDecl {
	pub kind: MemberKind,
	pub span: TextSpan,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct InherentMemberDecl {
	pub kind: MemberKind,
	pub span: TextSpan,
}

impl DeclIdx {
	/// A package's own entry, the first in its table, which `self` and
	/// `package` at its root, and `super` in its top-level modules, name.
	pub(super) const SELF: Self = DeclIdx::new(0);
}

/// One declaration as written: its node, by id in the tree of `file_id`.
#[derive(Clone)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub(super) struct AstEntry {
	pub(super) file_id: FileId,
	/// The scope the item is written in, where its signature resolves: for
	/// an imported declaration, its import block's own scope.
	pub(super) namespace: Scope,
	pub(super) node: AstNodeRef,
}

#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub(super) enum AstNodeRef {
	Function {
		item: ast::ItemId,
		func_index: FunctionIdx,
	},
	Struct {
		struct_index: StructIdx,
		item: ast::ItemId,
	},
	Enum {
		enum_index: EnumIdx,
		item: ast::ItemId,
	},
	Global {
		global_index: GlobalIdx,
		item: ast::ItemId,
	},
	Memory {
		memory_index: MemoryIdx,
		item: ast::ItemId,
	},
	Constant {
		const_index: ConstIdx,
		item: ast::ItemId,
	},
	TypeSet {
		typeset_index: TypesetIdx,
		item: ast::ItemId,
	},
	TypeAlias {
		item: ast::ItemId,
		type_alias_index: AliasIdx,
	},
	Trait {
		trait_index: TraitIdx,
		item: ast::ItemId,
	},
	TraitFunction {
		trait_index: TraitIdx,
		item: ast::ItemId,
		function_index: FunctionIdx,
	},
	TraitConst {
		const_index: ConstIdx,
		trait_index: TraitIdx,
		item: ast::ItemId,
	},
	EnumVariant {
		const_index: ConstIdx,
		enum_index: EnumIdx,
		variant: ast::EnumVariantId,
	},
	TraitAssocType {
		assoc_type_index: AliasIdx,
		trait_index: TraitIdx,
		item: ast::ItemId,
	},
	TraitImplBlock {
		item: ast::ItemId,
		block_index: TraitImplIdx,
	},
	TraitImplFunction {
		item: ast::ItemId,
		block_index: TraitImplIdx,
		function_index: FunctionIdx,
	},
	TraitImplConstant {
		const_index: ConstIdx,
		item: ast::ItemId,
		block_index: TraitImplIdx,
	},
	TraitImplAssocType {
		assoc_type_index: AliasIdx,
		item: ast::ItemId,
		block_index: TraitImplIdx,
	},
	InherentImplBlock {
		item: ast::ItemId,
		block_index: InherentImplIdx,
	},
	InherentImplFunction {
		item: ast::ItemId,
		block_index: InherentImplIdx,
		function_index: FunctionIdx,
	},
	InherentImplConst {
		const_index: ConstIdx,
		item: ast::ItemId,
		block_index: InherentImplIdx,
	},
	InherentImplAssocType {
		alias_index: AliasIdx,
		item: ast::ItemId,
		block_index: InherentImplIdx,
	},
	ImportedMemory {
		memory_index: MemoryIdx,
		import_entry: ast::ImportEntryId,
	},
	ImportedFunction {
		function_index: FunctionIdx,
		import_index: ImportIdx,
		import_entry: ast::ImportEntryId,
	},
	ImportedGlobal {
		global_index: GlobalIdx,
		import_entry: ast::ImportEntryId,
	},
	PackageParam {
		param_index: PackageParamIdx,
		item: ast::ItemId,
	},
	PackageInstance {
		instance: PackageInstanceIdx,
		tree: ast::UseTreeId,
	},
}

impl AstNodeRef {
	/// The declaration this entry writes.
	pub(super) fn query(&self) -> SignatureQuery {
		match *self {
			Self::Function { func_index, .. } => {
				SignatureQuery::Function(func_index)
			}
			Self::TraitFunction { function_index, .. }
			| Self::TraitImplFunction { function_index, .. }
			| Self::InherentImplFunction { function_index, .. }
			| Self::ImportedFunction { function_index, .. } => {
				SignatureQuery::Function(function_index)
			}
			Self::Struct { struct_index, .. } => {
				SignatureQuery::Struct(struct_index)
			}
			Self::Enum { enum_index, .. } => SignatureQuery::Enum(enum_index),
			Self::Global { global_index, .. }
			| Self::ImportedGlobal { global_index, .. } => {
				SignatureQuery::Global(global_index)
			}
			Self::Memory { memory_index, .. }
			| Self::ImportedMemory { memory_index, .. } => {
				SignatureQuery::Memory(memory_index)
			}
			Self::Constant { const_index, .. }
			| Self::TraitConst { const_index, .. }
			| Self::TraitImplConstant { const_index, .. }
			| Self::InherentImplConst { const_index, .. }
			| Self::EnumVariant { const_index, .. } => {
				SignatureQuery::Const(const_index)
			}
			Self::TypeSet { typeset_index, .. } => {
				SignatureQuery::Typeset(typeset_index)
			}
			Self::TypeAlias {
				type_alias_index, ..
			} => SignatureQuery::Alias(type_alias_index),
			Self::Trait { trait_index, .. } => {
				SignatureQuery::Trait(trait_index)
			}
			Self::TraitAssocType {
				assoc_type_index, ..
			}
			| Self::TraitImplAssocType {
				assoc_type_index, ..
			}
			| Self::InherentImplAssocType {
				alias_index: assoc_type_index,
				..
			} => SignatureQuery::Alias(assoc_type_index),
			Self::TraitImplBlock { block_index, .. } => {
				SignatureQuery::TraitImpl(block_index)
			}
			Self::InherentImplBlock { block_index, .. } => {
				SignatureQuery::InherentImpl(block_index)
			}
			Self::PackageParam { param_index, .. } => {
				SignatureQuery::PackageParam(param_index)
			}
			Self::PackageInstance { instance, .. } => {
				SignatureQuery::PackageInstance(instance)
			}
		}
	}

	/// Every query this entry's declaration answers, in the order they are
	/// written: a struct's type parameters before its fields.
	pub(super) fn queries(&self) -> impl Iterator<Item = SignatureQuery> {
		let params = match *self {
			Self::Struct { struct_index, .. } => {
				Some(SignatureQuery::StructParams(struct_index))
			}
			_ => None,
		};
		params.into_iter().chain([self.query()])
	}
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct ExportEntrySource {
	pub namespace: Scope,
	pub name: Spanned<SymbolU32>,
	pub external_span: SourceSpan,
}

/// Where a package member is declared. Members are one package-wide
/// namespace, whichever module declares them.
#[derive(Clone, Copy)]
struct PackageMember {
	namespace: Scope,
	source: SourceSpan,
	slot: u32,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct Declarations {
	pub root_package: PackageId,
	pub namespaces: Namespaces,
	/// The scope each file's top-level items live in, indexed by `FileId`.
	#[cfg_attr(any(debug_assertions, test), serde(skip))]
	pub file_namespaces: Vec<Scope>,
	pub modules: Vec<ModuleDecl>,
	pub imports: Vec<ImportDecl>,
	/// Selected crate's compilation exports, keyed by decoded external name.
	pub exports: FxHashMap<SymbolU32, ExportEntrySource>,
	/// The entry each host-imported declaration is written in, by its row.
	#[cfg_attr(any(debug_assertions, test), serde(skip))]
	pub(super) import_entries: FxHashMap<ItemLoc, ImportEntry>,
	pub traits: Vec<TraitDecl>,
	pub trait_impls: Vec<TraitImplDecl>,
	pub inherent_impls: Vec<InherentImplDecl>,
	pub structs: Vec<StructDecl>,
	pub enums: Vec<EnumDecl>,
	/// The fields every struct and enum declares, each one's a run.
	pub fields: FieldArena,
	/// The parameters every function declares, each one's a run.
	pub params: ParamArena,
	pub typesets: Vec<TypesetDecl>,
	pub functions: Vec<FunctionDecl>,
	pub memories: Vec<MemoryDecl>,
	pub globals: Vec<GlobalDecl>,
	pub constants: Vec<ConstDecl>,
	pub aliases: Vec<AliasDecl>,
	pub package_params: Vec<PackageParamDecl>,
	/// Each package's unique `package type` / `package const` parameters,
	/// indexed by `PackageId`, in declaration order.
	pub package_param_lists: Vec<Vec<PackageParamIdx>>,
	pub use_items: Vec<UseItemDecl>,
	/// The `ItemLoc` of every language builtin recognized by name in the
	/// core package — primitive types (`u8`, `funcref`, ...), `Bool`, `Char` and
	/// operator traits (`Add`, `PartialEq`, ...) alike. `None` for any name
	/// prescan never found declared there. No `#[intrinsic]` marker is
	/// involved: recognition is implicit — a reserved name, of the right
	/// declaration kind, declared in the core package *is* that builtin.
	/// This is core's own responsibility to get right, same as any other
	/// name collision within a single package. Same epistemic status as
	/// everything else on this registry: what was recorded, not a judgment
	/// about completeness.
	pub intrinsics: IntrinsicDefs,
}

/// One struct rather than one per kind — the recognized-name list only
/// needs to be written once — but [`IntrinsicDefs::type_slot_mut`],
/// [`IntrinsicDefs::trait_slot_mut`] and
/// [`IntrinsicDefs::typeset_slot_mut`] are kept as separate lookups (rather
/// than one covering all fields) so a type alias, a trait and a typeset can
/// never contend for the same slot just because they happen to share a
/// name — e.g. a stray `type Add;` in core can't clobber the `Add` trait's
/// entry, since only `trait_slot_mut` ever resolves `"Add"`.
#[derive(Default)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct IntrinsicDefs {
	pub u8: Option<AliasIdx>,
	pub i8: Option<AliasIdx>,
	pub u16: Option<AliasIdx>,
	pub i16: Option<AliasIdx>,
	pub u32: Option<AliasIdx>,
	pub i32: Option<AliasIdx>,
	pub u64: Option<AliasIdx>,
	pub i64: Option<AliasIdx>,
	pub f32: Option<AliasIdx>,
	pub f64: Option<AliasIdx>,
	/// core's `Bool` and `Char`, which the compiler's conditions and literals
	/// are typed with.
	pub bool: Option<EnumIdx>,
	pub char: Option<StructIdx>,
	/// core's `String`, which a string literal can become a pointer to.
	pub string: Option<StructIdx>,
	pub funcref: Option<AliasIdx>,
	/// core's `v128`, and its vector types (`f32x4`, ...), one per lane in
	/// `Primitive::ALL`'s order.
	pub v128: Option<AliasIdx>,
	pub vectors: [Option<AliasIdx>; 10],
	/// core's `Integer` typeset, whose members are the integer primitives.
	/// Enum representations are checked against it.
	pub integer: Option<TypesetIdx>,
	/// Literal kinds: the types of literals that have no concrete type yet,
	/// also used to annotate untyped constants.
	pub integer_kind: Option<AliasIdx>,
	pub float_kind: Option<AliasIdx>,
	pub char_kind: Option<AliasIdx>,
	pub add: Option<TraitIdx>,
	pub sub: Option<TraitIdx>,
	pub mul: Option<TraitIdx>,
	pub div: Option<TraitIdx>,
	pub rem: Option<TraitIdx>,
	pub neg: Option<TraitIdx>,
	pub bitand: Option<TraitIdx>,
	pub bitor: Option<TraitIdx>,
	pub bitxor: Option<TraitIdx>,
	pub shl: Option<TraitIdx>,
	pub shr: Option<TraitIdx>,
	pub bitnot: Option<TraitIdx>,
	pub not: Option<TraitIdx>,
	pub partial_eq: Option<TraitIdx>,
	pub partial_ord: Option<TraitIdx>,
	/// core's `Eq`, structural equality: the compiler implements it and,
	/// for a type that has it, supplies `PartialEq`.
	pub eq: Option<TraitIdx>,
	/// core's `Copy`, bitwise duplication: the compiler implements it for
	/// primitives, enums, items, references and tuples of `Copy`, and checks
	/// empty `impl S: Copy;` declarations on structs.
	pub copy: Option<TraitIdx>,
	pub memory: Option<TraitIdx>,
	/// `Memory`'s declaration of `Size`.
	pub memory_size: Option<AliasIdx>,
	pub global: Option<TraitIdx>,
	pub global_mut: Option<TraitIdx>,
	pub call: Option<TraitIdx>,
	/// `Call`'s declarations of `Args` and `Result`, which a function
	/// reference's type answers by a compiler rule.
	pub call_args: Option<AliasIdx>,
	pub call_result: Option<AliasIdx>,
	pub function: Option<TraitIdx>,
	pub stack_value: Option<TraitIdx>,
	/// `StackValue`'s declaration of `Repr`, which every type answers by a
	/// compiler rule.
	pub stack_value_repr: Option<AliasIdx>,
	/// `StackValue`'s declaration of `Flat`, answered by a compiler rule too.
	pub stack_value_flat: Option<AliasIdx>,
	/// `StackValue`'s declaration of `CopyOut`, answered by a compiler rule
	/// too: what a `&mut` parameter of the type gives back.
	pub stack_value_copy_out: Option<AliasIdx>,
	/// `Sized`, which the compiler answers from a type's linear-memory layout,
	/// and its untyped `SIZE` and `ALIGN` constants.
	pub sized: Option<TraitIdx>,
	pub sized_size: Option<ConstIdx>,
	pub sized_align: Option<ConstIdx>,
	/// `Slice` and `Array`, which the compiler implements for the slices and
	/// arrays `[T]` and `[T; N]`.
	pub slice: Option<TraitIdx>,
	pub array: Option<TraitIdx>,
	/// `Slice`'s declaration of `Value`: a slice's or an array's element.
	pub slice_value: Option<AliasIdx>,
	/// `Slice`'s bodiless `len`, which lowering supplies from the receiver's
	/// type. Its other functions, and `Array`'s, have bodies.
	pub slice_len: Option<FunctionIdx>,
	/// `Array`'s declaration of `LEN`: an array's length.
	pub array_len: Option<ConstIdx>,
	/// `Memory`'s declaration of `DATA_END`: where a memory's static data
	/// ends, known once the program's data is laid out.
	pub memory_data_end: Option<ConstIdx>,
	/// The `SELF` declarations of `Memory`, `Global` and `Function`: an
	/// item's own value, which its synthesized impl leaves to the compiler.
	pub memory_self: Option<ConstIdx>,
	pub global_self: Option<ConstIdx>,
	pub function_self: Option<ConstIdx>,
	/// `Pointer`, which the compiler implements for every pointer type, and
	/// its declarations of `Memory`, `Pointee` and `Metadata`.
	pub pointer: Option<TraitIdx>,
	pub pointer_memory: Option<AliasIdx>,
	pub pointer_pointee: Option<AliasIdx>,
	pub pointer_metadata: Option<AliasIdx>,
	/// `Vector`, which the compiler implements for every vector type, and its
	/// declarations of `Lane`, `Lanes` and `LANES`.
	pub vector: Option<TraitIdx>,
	pub vector_lane: Option<AliasIdx>,
	pub vector_lanes: Option<AliasIdx>,
	pub vector_lane_count: Option<ConstIdx>,
	/// `Lane`, which the compiler implements for every primitive, and its
	/// declaration of `Vector`.
	pub lane: Option<TraitIdx>,
	pub lane_vector: Option<AliasIdx>,
}

impl IntrinsicDefs {
	/// The traits only the compiler implements, each declared
	/// `#[intrinsic]` in core: by a type's structure, or for the items it
	/// synthesizes impls for (memories, globals, functions).
	pub fn compiler_implemented(&self) -> [Option<TraitIdx>; 11] {
		[
			self.stack_value,
			self.sized,
			self.pointer,
			self.slice,
			self.array,
			self.vector,
			self.lane,
			self.memory,
			self.global,
			self.global_mut,
			self.function,
		]
	}

	pub fn is_compiler_implemented(&self, trait_index: TraitIdx) -> bool {
		self.compiler_implemented().contains(&Some(trait_index))
	}

	/// Whether the compiler supplies `function`, a member of `trait_index`
	/// for a type that trait is implemented for structurally: `Call` of a
	/// function reference, `PartialEq`'s `eq` and `ne` of a structurally
	/// equal type, and `Slice`'s bodiless `len`. Any other member of such a
	/// trait is its default body.
	pub fn supplies(
		&self,
		trait_index: TraitIdx,
		function: FunctionIdx,
	) -> bool {
		self.call == Some(trait_index)
			|| self.partial_eq == Some(trait_index)
			|| self.slice_len == Some(function)
	}

	/// Whether `alias` is a type the compiler provides, a primitive or a
	/// literal kind: one of the bodiless types `type_slot_mut` recognizes.
	pub fn is_builtin_type(&self, alias: AliasIdx) -> bool {
		[
			self.u8,
			self.i8,
			self.u16,
			self.i16,
			self.u32,
			self.i32,
			self.u64,
			self.i64,
			self.f32,
			self.f64,
			self.funcref,
			self.v128,
			self.integer_kind,
			self.float_kind,
			self.char_kind,
		]
		.contains(&Some(alias))
			|| self.vectors.contains(&Some(alias))
	}

	/// The mutable slot for `name` if it's one of the recognized primitive
	/// type names — the one place that list is written.
	fn type_slot_mut(&mut self, name: &str) -> Option<&mut Option<AliasIdx>> {
		Some(match name {
			"u8" => &mut self.u8,
			"i8" => &mut self.i8,
			"u16" => &mut self.u16,
			"i16" => &mut self.i16,
			"u32" => &mut self.u32,
			"i32" => &mut self.i32,
			"u64" => &mut self.u64,
			"i64" => &mut self.i64,
			"f32" => &mut self.f32,
			"f64" => &mut self.f64,
			"funcref" => &mut self.funcref,
			"v128" => &mut self.v128,
			"u8x16" => &mut self.vectors[0],
			"i8x16" => &mut self.vectors[1],
			"u16x8" => &mut self.vectors[2],
			"i16x8" => &mut self.vectors[3],
			"u32x4" => &mut self.vectors[4],
			"i32x4" => &mut self.vectors[5],
			"u64x2" => &mut self.vectors[6],
			"i64x2" => &mut self.vectors[7],
			"f32x4" => &mut self.vectors[8],
			"f64x2" => &mut self.vectors[9],
			"int" => &mut self.integer_kind,
			"float" => &mut self.float_kind,
			"char" => &mut self.char_kind,
			_ => return None,
		})
	}

	/// The mutable slot for `name` if it's one of the structs core declares
	/// for the compiler — the one place that list is written.
	fn struct_slot_mut(
		&mut self,
		name: &str,
	) -> Option<&mut Option<StructIdx>> {
		Some(match name {
			"Char" => &mut self.char,
			"String" => &mut self.string,
			_ => return None,
		})
	}

	/// The mutable slot for `name` if it's one of the recognized builtin
	/// typeset names — the one place that list is written.
	fn typeset_slot_mut(
		&mut self,
		name: &str,
	) -> Option<&mut Option<TypesetIdx>> {
		Some(match name {
			"Integer" => &mut self.integer,
			_ => return None,
		})
	}

	/// The mutable slot for `name` if it's one of the recognized operator
	/// trait names — the one place that list is written.
	fn trait_slot_mut(&mut self, name: &str) -> Option<&mut Option<TraitIdx>> {
		Some(match name {
			"Add" => &mut self.add,
			"Sub" => &mut self.sub,
			"Mul" => &mut self.mul,
			"Div" => &mut self.div,
			"Rem" => &mut self.rem,
			"Neg" => &mut self.neg,
			"BitAnd" => &mut self.bitand,
			"BitOr" => &mut self.bitor,
			"BitXor" => &mut self.bitxor,
			"Shl" => &mut self.shl,
			"Shr" => &mut self.shr,
			"BitNot" => &mut self.bitnot,
			"Not" => &mut self.not,
			"PartialEq" => &mut self.partial_eq,
			"PartialOrd" => &mut self.partial_ord,
			"Eq" => &mut self.eq,
			"Copy" => &mut self.copy,
			"Memory" => &mut self.memory,
			"Global" => &mut self.global,
			"GlobalMut" => &mut self.global_mut,
			"Call" => &mut self.call,
			"Function" => &mut self.function,
			"StackValue" => &mut self.stack_value,
			"Sized" => &mut self.sized,
			"Slice" => &mut self.slice,
			"Array" => &mut self.array,
			"Pointer" => &mut self.pointer,
			"Vector" => &mut self.vector,
			"Lane" => &mut self.lane,
			_ => return None,
		})
	}
}

#[derive(Clone, Copy, PartialEq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum Visibility {
	Public,
	Private,
}

/// From where a `pub` starts, if one is written (`pub_at`).
impl From<Option<TextOffset>> for Visibility {
	fn from(value: Option<TextOffset>) -> Self {
		match value {
			Some(_) => Visibility::Public,
			None => Visibility::Private,
		}
	}
}

impl Visibility {
	/// The narrower of the two — a re-export can never be more visible than
	/// what it re-exports, so a `use`'s own visibility and the visibility of
	/// whatever it resolved to both cap the installed binding's visibility.
	pub(super) fn cap(self, other: Visibility) -> Visibility {
		match (self, other) {
			(Visibility::Public, Visibility::Public) => Visibility::Public,
			_ => Visibility::Private,
		}
	}
}

/// A piece of signature resolution, named by the declaration's arena and its
/// index there (an enum variant is a constant): one declaration's signature,
/// except a struct's, which splits into its type parameters and its fields.
/// Assigned by the prescan, which is what decides what a declaration is; a
/// generated one (a typeset's trait and impls, a memory's or global's impl)
/// is built by the signature query of the declaration that generates it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SignatureQuery {
	/// A struct's type parameters: all naming it needs, so a reference to a
	/// struct never waits on its fields.
	StructParams(StructIdx),
	/// A struct's fields, after its type parameters.
	Struct(StructIdx),
	Enum(EnumIdx),
	Trait(TraitIdx),
	Typeset(TypesetIdx),
	Alias(AliasIdx),
	Function(FunctionIdx),
	Const(ConstIdx),
	Memory(MemoryIdx),
	Global(GlobalIdx),
	TraitImpl(TraitImplIdx),
	InherentImpl(InherentImplIdx),
	PackageParam(PackageParamIdx),
	PackageInstance(PackageInstanceIdx),
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum DeclKind {
	Module(ModuleIdx),
	Import(ImportIdx),
	/// A package instance: `package "key" as alias`, a package's own
	/// `package`, or `core`.
	PackageInstance(PackageInstanceIdx),
	Enum(EnumIdx),
	EnumVariant(ConstIdx),
	Struct(StructIdx),
	Memory(MemoryIdx),
	Trait(TraitIdx),
	TypeSet(TypesetIdx),
	Global(GlobalIdx),
	Function(FunctionIdx),
	Const(ConstIdx),
	AssocType(AliasIdx),
	TypeAlias(AliasIdx),
	PackageType(PackageParamIdx),
	PackageConst(PackageParamIdx),
}

impl DeclKind {
	/// What this declaration is in the type tier; `None` for one only the
	/// value tier holds (a constant, a variant). A function and a global are
	/// types of their own (their item types).
	pub fn type_role(self) -> Option<TypeRole> {
		match self {
			DeclKind::Struct(_)
			| DeclKind::Enum(_)
			| DeclKind::TypeAlias(_)
			| DeclKind::PackageType(_)
			| DeclKind::Memory(_)
			| DeclKind::Function(_)
			| DeclKind::Global(_)
			| DeclKind::AssocType(_) => Some(TypeRole::Type),
			DeclKind::Trait(_) => Some(TypeRole::Trait),
			DeclKind::TypeSet(_) => Some(TypeRole::TypeSet),
			DeclKind::Module(_)
			| DeclKind::PackageInstance(_)
			| DeclKind::Import(_) => Some(TypeRole::Namespace),
			DeclKind::EnumVariant(_)
			| DeclKind::Const(_)
			| DeclKind::PackageConst(_) => None,
		}
	}

	/// What kind of symbol this is, for diagnostics.
	pub fn noun(self) -> &'static str {
		match self {
			DeclKind::Module(_) => "module",
			DeclKind::Import(_) => "import block",
			DeclKind::PackageInstance(_) => "package",
			DeclKind::Enum(_) => "enum",
			DeclKind::EnumVariant(_) => "enum variant",
			DeclKind::Struct(_) => "struct",
			DeclKind::Memory(_) => "memory",
			DeclKind::Trait(_) => "trait",
			DeclKind::TypeSet(_) => "typeset",
			DeclKind::Global(_) => "global",
			DeclKind::Function(_) => "function",
			DeclKind::Const(_) => "constant",
			DeclKind::AssocType(_) => "associated type",
			DeclKind::TypeAlias(_) => "type alias",
			DeclKind::PackageType(_) => "package type",
			DeclKind::PackageConst(_) => "package constant",
		}
	}

	/// Where the declaration's name is written, for diagnostics. A package's
	/// implicit self-instance, module or import block has no declaration of its
	/// own to point at.
	pub(super) fn declared_at(
		self,
		decls: &Declarations,
	) -> Option<SourceSpan> {
		let key = match self {
			DeclKind::Module(_) | DeclKind::Import(_) => {
				return None;
			}
			DeclKind::PackageInstance(index) => {
				let decl =
					&decls.namespaces.package_instances()[usize::from(index)];
				let key = decl.key()?;
				return Some(SourceSpan::new(
					decls.namespaces.file_id(decl.scope.into()),
					key.span,
				));
			}
			DeclKind::Enum(index) => index.loc(decls),
			DeclKind::EnumVariant(index) | DeclKind::Const(index) => {
				index.loc(decls)
			}
			DeclKind::Struct(index) => index.loc(decls),
			DeclKind::Memory(index) => index.loc(decls),
			DeclKind::Trait(index) => index.loc(decls),
			DeclKind::TypeSet(index) => index.loc(decls),
			DeclKind::Global(index) => index.loc(decls),
			DeclKind::Function(index) => index.loc(decls),
			DeclKind::AssocType(index) => index.loc(decls),
			DeclKind::TypeAlias(index) => index.loc(decls),
			DeclKind::PackageType(index) | DeclKind::PackageConst(index) => {
				index.loc(decls)
			}
		};
		Some(decls.declaration_span(key))
	}
}

index_newtype!(NamespaceIdx);

/// A namespace's identity, independent of the declaration that owns it.
pub use NamespaceIdx as Namespace;

/// The declaration owning a namespace; not an index into namespace storage.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum NamespaceOwner {
	Package(PackageId),
	Module(ModuleIdx),
	Enum(EnumIdx),
	Import(ImportIdx),
}

/// A namespace code is written in: where an unqualified lookup starts, and
/// the accessor of every privacy check. Import signatures also have a scope:
/// sibling declarations are local; `use` items can bring in other
/// names. Enums expose variants through paths and are not scopes.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct Scope(NamespaceIdx);

impl From<Scope> for Namespace {
	#[inline]
	fn from(scope: Scope) -> Self {
		scope.0
	}
}

/// A declaration made in a table's namespace, as written: a row of
/// `SymbolTable::items`, which a `ItemLoc` addresses.
///
/// A row is reachable by name only through a binding that points at it, so
/// a trait's or an impl's member is a row of the scope its trait or impl is
/// written in without being bound there. A generated declaration (a
/// typeset's trait, the associated types of a function's, memory's or
/// global's impl, a package's own entry) has a row whose name span is empty.
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct ItemDecl {
	/// Which arena holds what it means, and its index there.
	pub kind: DeclKind,
	pub name: Spanned<SymbolU32>,
	/// Whether `pub` is written on it. A rule that derives a visibility from
	/// another (a trait member is as visible as its trait, an import
	/// block's entries are visible in the block) is the code's that applies
	/// it; a generated declaration has what its generator writes (a
	/// typeset's trait the typeset's).
	pub visibility: Visibility,
}

impl ItemDecl {
	fn new(
		kind: DeclKind,
		name: Spanned<SymbolU32>,
		visibility: Visibility,
	) -> Self {
		Self {
			kind,
			name,
			visibility,
		}
	}
}

/// What one namespace holds: the definitions declared in it (`items`, which
/// a `ItemLoc` addresses) and the names it binds. Every namespace is written in
/// one file.
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct SymbolTable {
	pub file_id: FileId,
	#[cfg_attr(
		test,
		serde(serialize_with = "crate::testing::serialize_sorted_map")
	)]
	pub bindings: FxHashMap<SymbolU32, Binding>,
	pub items: Vec<ItemDecl>,
}

impl SymbolTable {
	fn new(file_id: FileId) -> Self {
		Self {
			file_id,
			bindings: FxHashMap::default(),
			items: Vec::new(),
		}
	}
}

/// Lexical metadata alongside a namespace's symbols: its owner, place in the
/// lexical tree and the globs its `use path::*;` items brought in.
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct ScopeTable {
	owner: ScopeOwner,
	declaration: ItemLoc,
	pub parent: Option<Scope>,
	/// The package this scope belongs to — every scope is inside exactly
	/// one, so it's stored rather than recovered by walking parents.
	pub package_id: PackageId,
	/// Namespaces brought into scope via `use path::*;`, in the order they
	/// resolved, which nothing reads. Checked during lookup after direct
	/// bindings.
	pub glob_imports: Vec<GlobImport>,
}

impl ScopeTable {
	/// Describe a child lexical scope; `push_scope` installs its qualifiers.
	fn child(
		owner: ScopeOwner,
		own: ItemLoc,
		parent: Scope,
		package_id: PackageId,
	) -> Self {
		Self {
			owner,
			declaration: own,
			parent: Some(parent),
			package_id,
			glob_imports: Vec::new(),
		}
	}
}

#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
enum ScopeOwner {
	Package(PackageId),
	Module(ModuleIdx),
	Import(ImportIdx),
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
enum NamespaceKind {
	Scope(ScopeTable),
	/// Variant expressions retain their enclosing lexical scope.
	Enum {
		owner: EnumIdx,
		scope: Scope,
	},
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
struct NamespaceData {
	symbols: SymbolTable,
	kind: NamespaceKind,
}

/// One arena for every namespace. Owners and lexical scopes address the same
/// entries; package IDs have a small root-handle mapping, not separate tables.
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct Namespaces {
	/// The package that provides the core: its root is the prelude, the
	/// last place an unqualified name is looked up, and a builtin name
	/// (`u8`, `Add`, ...) is only recognized in it.
	core_package: PackageId,
	entries: Vec<NamespaceData>,
	packages: Vec<Scope>,
	/// Every package instance (each package's implicit `package` self-instance
	/// plus explicit `package "key" as alias` sites), indexed by
	/// `PackageInstanceIdx`.
	package_instances: Vec<PackageInstanceDecl>,
	/// Interned package instance hop chains crossed by `use` bindings and
	/// globs, plus precomputed concatenations across nested globs.
	package_chains: PackageChainArena,
}

#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
struct ChainRange {
	start: u32,
	len: u32,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub(super) struct PackageChainArena {
	elements: Vec<PackageInstanceIdx>,
	ranges: Vec<ChainRange>,
	#[cfg_attr(any(debug_assertions, test), serde(skip))]
	step_intern:
		FxHashMap<(PackageChainIdx, PackageInstanceIdx), PackageChainIdx>,
	#[cfg_attr(any(debug_assertions, test), serde(skip))]
	concat_pairs:
		FxHashMap<(PackageChainIdx, PackageChainIdx), PackageChainIdx>,
}

impl PackageChainArena {
	fn new() -> Self {
		Self {
			elements: Vec::new(),
			ranges: vec![ChainRange { start: 0, len: 0 }],
			step_intern: FxHashMap::default(),
			concat_pairs: FxHashMap::default(),
		}
	}

	fn is_empty(&self) -> bool {
		self.ranges.len() <= 1
	}

	fn slice(&self, chain: PackageChainIdx) -> &[PackageInstanceIdx] {
		let range = self.ranges[usize::from(chain)];
		if range.len == 0 {
			&[]
		} else {
			&self.elements[range.start as usize..][..range.len as usize]
		}
	}

	fn append(
		&mut self,
		parent: PackageChainIdx,
		instance: PackageInstanceIdx,
	) -> PackageChainIdx {
		if let Some(&existing) = self.step_intern.get(&(parent, instance)) {
			return existing;
		}
		let id =
			PackageChainIdx::new(u32::try_from(self.ranges.len()).unwrap());
		let start = u32::try_from(self.elements.len()).unwrap();
		let parent_range = self.ranges[usize::from(parent)];
		let parent_start = parent_range.start as usize;
		let parent_len = parent_range.len as usize;
		self.elements
			.extend_from_within(parent_start..parent_start + parent_len);
		self.elements.push(instance);
		let len = u32::try_from(parent_len + 1).unwrap();
		self.ranges.push(ChainRange { start, len });
		self.step_intern.insert((parent, instance), id);
		id
	}

	fn concat_intern(
		&mut self,
		prefix: PackageChainIdx,
		inner: PackageChainIdx,
	) -> PackageChainIdx {
		if prefix == PackageChainIdx::EMPTY {
			return inner;
		}
		if inner == PackageChainIdx::EMPTY {
			return prefix;
		}
		if let Some(&cached) = self.concat_pairs.get(&(prefix, inner)) {
			return cached;
		}
		let inner_range = self.ranges[usize::from(inner)];
		let inner_start = inner_range.start as usize;
		let inner_len = inner_range.len as usize;
		let mut combined = prefix;
		for offset in 0..inner_len {
			let instance = self.elements[inner_start + offset];
			combined = self.append(combined, instance);
		}
		self.concat_pairs.insert((prefix, inner), combined);
		combined
	}

	fn concat_readonly(
		&self,
		prefix: PackageChainIdx,
		inner: PackageChainIdx,
	) -> PackageChainIdx {
		if prefix == PackageChainIdx::EMPTY {
			return inner;
		}
		if inner == PackageChainIdx::EMPTY {
			return prefix;
		}
		*self.concat_pairs.get(&(prefix, inner)).expect(
			"nested glob package chains are precomputed during import resolution",
		)
	}
}

enum ChainSink<'a> {
	ReadOnly(&'a PackageChainArena),
	Intern(&'a mut PackageChainArena),
}

impl ChainSink<'_> {
	fn concat(
		&mut self,
		prefix: PackageChainIdx,
		inner: PackageChainIdx,
	) -> PackageChainIdx {
		match self {
			Self::ReadOnly(arena) => arena.concat_readonly(prefix, inner),
			Self::Intern(arena) => arena.concat_intern(prefix, inner),
		}
	}
}

/// Owner records borrowed by import resolution, which mutates namespace
/// bindings but never these declarations.
#[derive(Clone, Copy)]
pub(super) struct NamespaceDeclarations<'a> {
	pub(super) modules: &'a [ModuleDecl],
	pub(super) enums: &'a [EnumDecl],
	pub(super) imports: &'a [ImportDecl],
}

impl NamespaceDeclarations<'_> {
	pub(super) fn entered_by(
		self,
		namespaces: &Namespaces,
		loc: ItemLoc,
	) -> Option<NamespaceIdx> {
		Some(match namespaces.kind(loc) {
			DeclKind::Module(id) => self.modules[usize::from(id)].scope.into(),
			DeclKind::Enum(id) => self.enums[usize::from(id)].namespace,
			DeclKind::Import(id) => self.imports[usize::from(id)].scope.into(),
			DeclKind::PackageInstance(id) => namespaces
				.package_scope(
					namespaces.package_instances[usize::from(id)].package()?,
				)
				.into(),
			_ => return None,
		})
	}
}

/// The result of [`Namespaces::lookup`]/[`Namespaces::indirect_lookup`].
/// `Found` says whether the accessor can reach the binding, decided by the
/// lookup against the namespace the binding is in, since only the lookup
/// knows which that is; its visibility is kept for re-export capping.
///
/// `Ambiguous` carries every surviving candidate with the glob responsible
/// for it, which the diagnostic names. The same `ItemLoc` reached through
/// two different edges is merged into one candidate before it ever becomes
/// an entry here, not after — see `indirect_lookup`. Every entry is
/// reachable from the accessor: `CandidateMerge` lets only those compete.
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) enum BindingLookup {
	/// No binding of the name is visible to the accessor; `reason` says why.
	NotFound {
		reason: NotFoundReason,
	},
	Found {
		target: BindingTarget,
		visibility: Visibility,
		/// Whether the accessor may name the binding where it is bound.
		reachable: bool,
		/// The `use` item in the looked-up namespace that made the binding
		/// visible there, a named import or a glob; `None` for a declaration
		/// in that namespace.
		import: Option<UseItemIndex>,
		/// Explicit package instance chain crossed by this binding or glob
		/// chain, outermost first (`PackageChainIdx::EMPTY` within a package).
		chain: PackageChainIdx,
	},
	Ambiguous(Box<[GlobCandidate]>),
}

/// Why a [`BindingLookup`] found no binding of the name.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) enum NotFoundReason {
	/// No namespace looked up binds the name.
	Unbound,
	/// A glob passed over a binding private to the namespace it names.
	SkippedByGlob(SkippedBinding),
	/// Core's root binds the name to this item, but privately, so the
	/// prelude, which is what that root makes public, does not have it.
	PrivateInCoreRoot(ItemLoc),
}

/// A binding a glob did not bring in, being private to the namespace the glob
/// names: what it names, and the glob.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) struct SkippedBinding {
	pub(super) loc: ItemLoc,
	pub(super) glob: UseItemIndex,
}

/// `indirect_lookup`'s in-progress merge of the glob candidates it's walked
/// so far, for one `accessor`. Owns the whole merge policy so the walk
/// itself just has to `push` and, at the end, `finish`.
///
/// Two different kinds of "accessible" are in play here, at two different
/// times. `BindingTarget::Accessible`/`Inaccessible` records whether *the
/// edge that installed a binding* could see its def — baked in once. The
/// same `ItemLoc` reached through two `pub` edges in the same package instance
/// (e.g. a diamond re-export) isn't a conflict, and when the two edges
/// disagree, `Accessible` wins silently, same as `try_insert_binding` resolves
/// the same disagreement for a direct same-namespace collision. Two globs
/// reaching the same `ItemLoc` through different package instances are kept
/// distinct and reported as ambiguous.
///
/// Separately, a candidate's `reachable` says whether *this query's*
/// accessor may name it. A lone real candidate is always kept as `One`,
/// whether reachable or not, for the caller to report, same as a direct hit.
/// It's only consulted the moment a second, distinct `ItemLoc` would
/// otherwise promote this into a real ambiguity: a candidate `accessor`
/// could never legally choose is excluded right then, rather than surviving
/// into a misleading `Ambiguous`.
struct CandidateMerge {
	candidates: Candidates,
	/// The first binding a glob skipped; never a candidate, only what a
	/// `NotFound` reports.
	skipped: Option<SkippedBinding>,
}

/// A binding a glob leads to, and the glob that leads there.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) struct GlobCandidate {
	pub(super) target: BindingTarget,
	pub(super) visibility: Visibility,
	/// Whether the accessor may name the binding where it is bound.
	pub(super) reachable: bool,
	/// The glob's span: what an ambiguity between candidates names.
	pub(super) span: SourceSpan,
	/// The glob's `use` item.
	pub(super) glob: UseItemIndex,
	/// Package instance chain crossed along this glob candidate.
	pub(super) chain: PackageChainIdx,
}

enum Candidates {
	Empty,
	// An already-diagnosed broken edge (its target is `Error`). Never
	// competes with a real candidate for ambiguity — kept only as a
	// fallback, and only the first one seen, so a later re-export sees
	// `Errored` instead of re-diagnosing `Absent`, mirroring how a broken
	// named `use` installs its own `Error` placeholder. The moment a real
	// candidate arrives, this becomes moot for good: `finish` never looks
	// at it again once `One`/`Many` is reached, so there's nothing to keep
	// it for.
	Error(GlobCandidate),
	// `finish` never reads the span — `Found` doesn't carry one. It's kept
	// for `push`: if a second, distinct `ItemLoc` arrives later and this
	// candidate turns out to still be a real competitor, its span is what
	// seeds the new `Many` entry.
	One(GlobCandidate),
	Many(Vec<GlobCandidate>),
}

impl CandidateMerge {
	fn new() -> Self {
		Self {
			candidates: Candidates::Empty,
			skipped: None,
		}
	}

	/// Keeps the binding the earliest-written glob skipped: globs are
	/// walked in the order they resolved, not the order they are written.
	fn skip(&mut self, skipped: SkippedBinding) {
		match &mut self.skipped {
			Some(kept)
				if usize::from(kept.glob) <= usize::from(skipped.glob) => {}
			kept => *kept = Some(skipped),
		}
	}

	fn push(&mut self, candidate: GlobCandidate) {
		let Some(loc) = candidate.target.loc() else {
			if matches!(self.candidates, Candidates::Empty) {
				self.candidates = Candidates::Error(candidate);
			}
			return;
		};

		match &mut self.candidates {
			Candidates::Empty | Candidates::Error(_) => {
				self.candidates = Candidates::One(candidate);
			}
			Candidates::One(first) => {
				let first_key = first
					.target
					.loc()
					.expect("a real candidate always carries a DefKey");

				if first_key == loc && first.chain == candidate.chain {
					return;
				}

				match (first.reachable, candidate.reachable) {
					(true, true) => {
						self.candidates =
							Candidates::Many(vec![*first, candidate]);
					}
					// Only one side is a real option for `accessor` — that
					// one just replaces `first` outright (or stays, if it
					// already was `first`); neither case is an ambiguity.
					(true, false) => {}
					(false, true) => {
						self.candidates = Candidates::One(candidate);
					}
					(false, false) => {}
				}
			}
			Candidates::Many(items) => {
				if !candidate.reachable {
					return;
				}
				if !items.iter().any(|item| {
					item.target.loc() == Some(loc)
						&& item.chain == candidate.chain
				}) {
					items.push(candidate);
				}
			}
		}
	}

	fn finish(self) -> BindingLookup {
		match self.candidates {
			Candidates::Empty => BindingLookup::NotFound {
				reason: self.skipped.map_or(
					NotFoundReason::Unbound,
					NotFoundReason::SkippedByGlob,
				),
			},
			Candidates::Error(found) | Candidates::One(found) => {
				BindingLookup::Found {
					target: found.target,
					visibility: found.visibility,
					reachable: found.reachable,
					import: Some(found.glob),
					chain: found.chain,
				}
			}
			Candidates::Many(items) => {
				BindingLookup::Ambiguous(items.into_boxed_slice())
			}
		}
	}
}

impl Namespaces {
	fn new(core_package: PackageId) -> Self {
		Self {
			core_package,
			entries: Vec::new(),
			packages: Vec::new(),
			package_instances: Vec::new(),
			package_chains: PackageChainArena::new(),
		}
	}

	pub(super) fn package_chain(
		&self,
		chain: PackageChainIdx,
	) -> &[PackageInstanceIdx] {
		self.package_chains.slice(chain)
	}

	pub(super) fn append_package_chain(
		&mut self,
		parent: PackageChainIdx,
		instance: PackageInstanceIdx,
	) -> PackageChainIdx {
		self.package_chains.append(parent, instance)
	}

	pub(super) fn concat_package_chains(
		&mut self,
		prefix: PackageChainIdx,
		inner: PackageChainIdx,
	) -> PackageChainIdx {
		self.package_chains.concat_intern(prefix, inner)
	}

	/// Precomputes every `(glob.chain, inner.chain)` pair reachable across
	/// nested `glob_imports` so post-prescan `&self` lookups stay O(1).
	pub(super) fn precompute_package_chain_concats(&mut self) {
		if self.package_chains.is_empty() {
			return;
		}
		let mut reachable: Vec<Vec<PackageChainIdx>> =
			vec![Vec::new(); self.entries.len()];
		for (ns_idx, entry) in self.entries.iter().enumerate() {
			let NamespaceKind::Scope(scope_table) = &entry.kind else {
				continue;
			};
			for binding in entry.symbols.bindings.values() {
				if let BindingSource::Import { chain, .. } = binding.source
					&& chain != PackageChainIdx::EMPTY
					&& !reachable[ns_idx].contains(&chain)
				{
					reachable[ns_idx].push(chain);
				}
			}
			for glob in &scope_table.glob_imports {
				if glob.chain != PackageChainIdx::EMPTY
					&& !reachable[ns_idx].contains(&glob.chain)
				{
					reachable[ns_idx].push(glob.chain);
				}
			}
		}
		loop {
			let mut changed = false;
			for ns_idx in 0..self.entries.len() {
				let NamespaceKind::Scope(scope_table) =
					&self.entries[ns_idx].kind
				else {
					continue;
				};
				for &glob in &scope_table.glob_imports {
					let target_idx = usize::from(glob.namespace);
					if target_idx == ns_idx {
						continue;
					}
					let len = reachable[target_idx].len();
					for i in 0..len {
						let inner = reachable[target_idx][i];
						let combined = self
							.package_chains
							.concat_intern(glob.chain, inner);
						if !reachable[ns_idx].contains(&combined) {
							reachable[ns_idx].push(combined);
							changed = true;
						}
					}
				}
			}
			if !changed {
				break;
			}
		}
	}

	pub fn core_package(&self) -> PackageId {
		self.core_package
	}

	pub fn package_scope(&self, package: PackageId) -> Scope {
		self.packages[package.as_usize()]
	}

	pub fn owner(&self, namespace: Namespace) -> NamespaceOwner {
		match &self.entries[usize::from(namespace)].kind {
			NamespaceKind::Scope(scope) => match scope.owner {
				ScopeOwner::Package(id) => NamespaceOwner::Package(id),
				ScopeOwner::Module(id) => NamespaceOwner::Module(id),
				ScopeOwner::Import(id) => NamespaceOwner::Import(id),
			},
			NamespaceKind::Enum { owner, .. } => NamespaceOwner::Enum(*owner),
		}
	}

	pub(super) fn as_scope(&self, namespace: Namespace) -> Option<Scope> {
		match self.entries[usize::from(namespace)].kind {
			NamespaceKind::Scope(_) => Some(Scope(namespace)),
			NamespaceKind::Enum { .. } => None,
		}
	}

	pub(super) fn lexical_scope(&self, namespace: Namespace) -> Scope {
		match self.entries[usize::from(namespace)].kind {
			NamespaceKind::Scope(_) => Scope(namespace),
			NamespaceKind::Enum { scope, .. } => scope,
		}
	}

	fn next_index(&self) -> NamespaceIdx {
		NamespaceIdx::new(u32::try_from(self.entries.len()).unwrap())
	}

	/// `self` names the scope's declaration, `package` its package root, and
	/// a child's private `super` its parent declaration. Private `super` is
	/// not exposed through a parent's glob or a sibling's qualified path.
	fn push_scope(
		&mut self,
		mut symbols: SymbolTable,
		data: ScopeTable,
	) -> Scope {
		let scope = Scope(self.next_index());
		let root = if data.parent.is_none() {
			data.declaration
		} else {
			ItemLoc::new(
				self.package_scope(data.package_id).into(),
				DeclIdx::SELF,
			)
		};
		for (name, target) in
			[(Keyword::Mod, data.declaration), (Keyword::Package, root)]
		{
			symbols.bindings.insert(
				name.symbol(),
				Binding::definition(target, Visibility::Public),
			);
		}
		if let Some(parent) = data.parent {
			symbols.bindings.insert(
				Keyword::Super.symbol(),
				Binding::definition(
					self.scope(parent).declaration,
					Visibility::Private,
				),
			);
		}
		self.entries.push(NamespaceData {
			symbols,
			kind: NamespaceKind::Scope(data),
		});
		scope
	}

	pub(super) fn symbols(&self, namespace: Namespace) -> &SymbolTable {
		&self.entries[usize::from(namespace)].symbols
	}

	fn symbols_mut(&mut self, namespace: Namespace) -> &mut SymbolTable {
		&mut self.entries[usize::from(namespace)].symbols
	}

	/// Every declaration of every namespace, in no particular order.
	pub fn keys(&self) -> impl Iterator<Item = ItemLoc> + '_ {
		self.indices().flat_map(move |namespace| {
			(0..self.symbols(namespace).items.len()).map(move |index| {
				ItemLoc::new(namespace, DeclIdx::new(index as u32))
			})
		})
	}

	pub(super) fn indices(&self) -> impl Iterator<Item = NamespaceIdx> + '_ {
		(0..self.entries.len()).map(|index| NamespaceIdx::new(index as u32))
	}

	/// Every lexical namespace; enum tables are not writing scopes.
	pub fn scopes(&self) -> impl Iterator<Item = Scope> + '_ {
		self.indices()
			.filter_map(|namespace| self.as_scope(namespace))
	}

	pub(super) fn scope(&self, scope: Scope) -> &ScopeTable {
		let NamespaceKind::Scope(data) =
			&self.entries[usize::from(scope.0)].kind
		else {
			unreachable!("Scope handles only address lexical scopes")
		};
		data
	}

	pub(super) fn scope_mut(&mut self, scope: Scope) -> &mut ScopeTable {
		let NamespaceKind::Scope(data) =
			&mut self.entries[usize::from(scope.0)].kind
		else {
			unreachable!("Scope handles only address lexical scopes")
		};
		data
	}

	pub fn file_id(&self, namespace: Namespace) -> FileId {
		self.symbols(namespace).file_id
	}

	/// The declaration `loc` addresses, its row.
	pub fn item(&self, loc: ItemLoc) -> &ItemDecl {
		&self.symbols(loc.namespace).items[usize::from(loc.decl_idx)]
	}

	/// What `loc` names.
	pub(super) fn kind(&self, loc: ItemLoc) -> DeclKind {
		self.item(loc).kind
	}

	pub fn package_instances(&self) -> &[PackageInstanceDecl] {
		&self.package_instances
	}

	/// Explicit `package "key" as alias` sites across all packages, in scan
	/// order (excluding each package's implicit `package` self-instance).
	pub fn package_sites(
		&self,
	) -> impl Iterator<Item = &PackageInstanceDecl> + '_ {
		self.package_instances
			.iter()
			.filter(|instance| !instance.is_self_package())
	}

	/// The implicit self-instance (`package`) for `package`.
	pub fn self_instance(&self, package: PackageId) -> PackageInstanceIdx {
		PackageInstanceIdx::new(package.as_usize() as u32)
	}

	/// The rows of the named package instances (`use package("…") as alias`)
	/// that instantiate `package`, in any package and scope: what
	/// `Declarations::entered_by` maps back to `package`.
	pub fn instances_of(
		&self,
		package: PackageId,
	) -> impl Iterator<Item = ItemLoc> + '_ {
		self.keys().filter(move |&loc| {
			matches!(
				self.kind(loc),
				DeclKind::PackageInstance(index)
					if matches!(
						self.package_instances[usize::from(index)].kind,
						PackageInstanceKind::Dependency { package: pkg, .. }
							if pkg == package
					)
			)
		})
	}

	/// Whether `scope` is `ancestor` itself, or nested inside it.
	pub(super) fn contains(&self, ancestor: Scope, scope: Scope) -> bool {
		let mut current = Some(scope);
		while let Some(scope) = current {
			if scope == ancestor {
				return true;
			}
			current = self.scope(scope).parent;
		}
		false
	}

	/// An item declared `visibility` in `target` is reachable from
	/// `accessor` if it's `Public`, or if `target` is a scope that contains
	/// `accessor`.
	pub(super) fn is_accessible_from(
		&self,
		accessor: Scope,
		target: Namespace,
		visibility: Visibility,
	) -> bool {
		match visibility {
			Visibility::Public => true,
			// An enum has no lexical scope; import signatures do, and inherit
			// access to private declarations in their enclosing module.
			Visibility::Private => self
				.as_scope(target)
				.is_some_and(|target| self.contains(target, accessor)),
		}
	}

	/// Binds `name` to `binding` in `namespace`. `Err` carries the
	/// colliding `ItemLoc` when one was already there and both count as
	/// real occupants of the name — this is an error state, not merely an
	/// optional value, hence `Result` over `Option`. No diagnostics here —
	/// this only touches the namespace graph; a caller with
	/// `diagnostics`/`strings` on hand (see
	/// `DeclarationsBuilder`/`ImportResolver`'s own `insert_binding`)
	/// is what turns a collision into a reported error.
	pub(super) fn try_insert_binding(
		&mut self,
		namespace: Namespace,
		name: SymbolU32,
		binding: Binding,
	) -> Result<(), ItemLoc> {
		use std::collections::hash_map::Entry;

		match self.symbols_mut(namespace).bindings.entry(name) {
			Entry::Vacant(entry) => {
				entry.insert(binding);
				Ok(())
			}
			Entry::Occupied(mut entry) => {
				match (entry.get().target, binding.target) {
					// Two real bindings compete for the same name.
					(
						BindingTarget::Accessible(collision),
						BindingTarget::Accessible(_),
					) => Err(collision),
					// A real binding replaces previous recovery state.
					(BindingTarget::Error, BindingTarget::Accessible(_)) => {
						entry.insert(binding);
						Ok(())
					}
					// Recovery state must never hide a real binding.
					(BindingTarget::Accessible(_), BindingTarget::Error)
					| (BindingTarget::Error, BindingTarget::Error) => Ok(()),
				}
			}
		}
	}

	/// `namespace`'s own binding of `name` — a direct declaration or a
	/// resolved named `use`. No glob involved, so no ambiguity is
	/// possible: a `HashMap` has at most one entry per name. Accessor-blind
	/// by design — filtering happens one level up, once multiple
	/// candidates are actually competing.
	#[cfg(test)]
	pub(super) fn direct_lookup(
		&self,
		namespace: Namespace,
		name: SymbolU32,
	) -> Option<&Binding> {
		self.symbols(namespace).bindings.get(&name)
	}

	/// Where the glob `index` is written.
	pub(super) fn glob_span(
		&self,
		use_items: &[UseItemDecl],
		index: UseItemIndex,
	) -> SourceSpan {
		glob_span_in(&self.entries, use_items, index)
	}

	/// What `target` exposes to `accessor` — `direct_lookup`, falling back
	/// to `indirect_lookup`. What a named `use a::b;` and a glob `use a::*;`
	/// should both find when asking `a` for the same name, whether
	/// `accessor` is `a` itself (or a descendant, consulting `a`'s own
	/// private globs) or is reaching in from elsewhere.
	pub(super) fn lookup(
		&self,
		use_items: &[UseItemDecl],
		accessor: Scope,
		target: Namespace,
		name: SymbolU32,
	) -> BindingLookup {
		lookup_in(
			&self.entries,
			use_items,
			&mut ChainSink::ReadOnly(&self.package_chains),
			accessor,
			target,
			name,
		)
	}

	/// Variant of [`Self::lookup`] used during import resolution while nested
	/// glob chain concatenations are still being discovered and interned.
	pub(super) fn lookup_interning(
		&mut self,
		use_items: &[UseItemDecl],
		accessor: Scope,
		target: Namespace,
		name: SymbolU32,
	) -> BindingLookup {
		lookup_in(
			&self.entries,
			use_items,
			&mut ChainSink::Intern(&mut self.package_chains),
			accessor,
			target,
			name,
		)
	}

	/// What an unqualified `name` written in `accessor` binds: in the
	/// scope itself (its declarations, `use`s and globs), else in the core
	/// prelude, and never in an enclosing scope. The first segment of every
	/// path, and nothing else, is looked up this way.
	pub(super) fn lookup_unqualified(
		&self,
		use_items: &[UseItemDecl],
		accessor: Scope,
		name: SymbolU32,
	) -> BindingLookup {
		lookup_unqualified_in(
			&self.entries,
			&self.packages,
			self.core_package,
			use_items,
			&mut ChainSink::ReadOnly(&self.package_chains),
			accessor,
			name,
		)
	}

	pub(super) fn lookup_unqualified_interning(
		&mut self,
		use_items: &[UseItemDecl],
		accessor: Scope,
		name: SymbolU32,
	) -> BindingLookup {
		lookup_unqualified_in(
			&self.entries,
			&self.packages,
			self.core_package,
			use_items,
			&mut ChainSink::Intern(&mut self.package_chains),
			accessor,
			name,
		)
	}
}

fn entry_as_scope(
	entries: &[NamespaceData],
	namespace: Namespace,
) -> Option<Scope> {
	match entries[usize::from(namespace)].kind {
		NamespaceKind::Scope(_) => Some(Scope(namespace)),
		NamespaceKind::Enum { .. } => None,
	}
}

fn entry_scope(entries: &[NamespaceData], scope: Scope) -> &ScopeTable {
	let NamespaceKind::Scope(data) = &entries[usize::from(scope.0)].kind else {
		unreachable!("Scope handles only address lexical scopes")
	};
	data
}

fn entry_contains(
	entries: &[NamespaceData],
	ancestor: Scope,
	scope: Scope,
) -> bool {
	let mut current = Some(scope);
	while let Some(scope) = current {
		if scope == ancestor {
			return true;
		}
		current = entry_scope(entries, scope).parent;
	}
	false
}

fn entry_is_accessible_from(
	entries: &[NamespaceData],
	accessor: Scope,
	target: Namespace,
	visibility: Visibility,
) -> bool {
	match visibility {
		Visibility::Public => true,
		Visibility::Private => entry_as_scope(entries, target)
			.is_some_and(|target| entry_contains(entries, target, accessor)),
	}
}

fn glob_span_in(
	entries: &[NamespaceData],
	use_items: &[UseItemDecl],
	index: UseItemIndex,
) -> SourceSpan {
	let item = &use_items[usize::from(index)];
	let UseItemKind::Glob { span, .. } = item.kind else {
		unreachable!("a glob edge is always produced by a glob item")
	};
	SourceSpan::new(
		entries[usize::from(item.namespace.0)].symbols.file_id,
		span,
	)
}

fn lookup_unqualified_in(
	entries: &[NamespaceData],
	packages: &[Scope],
	core_package: PackageId,
	use_items: &[UseItemDecl],
	chains: &mut ChainSink<'_>,
	accessor: Scope,
	name: SymbolU32,
) -> BindingLookup {
	let own = Namespace::from(accessor);
	match lookup_in(entries, use_items, chains, accessor, own, name) {
		BindingLookup::NotFound { reason } => {
			let prelude = packages[core_package.as_usize()].into();
			match lookup_in(entries, use_items, chains, accessor, prelude, name)
			{
				// What the scope's own globs skipped explains the failure.
				BindingLookup::NotFound { .. } => {
					BindingLookup::NotFound { reason }
				}
				// The prelude is what core's root lets the accessor see: a
				// private binding there is core's own, outside core.
				BindingLookup::Found {
					target,
					reachable: false,
					..
				} => BindingLookup::NotFound {
					reason: match (reason, target.loc()) {
						(NotFoundReason::Unbound, Some(loc)) => {
							NotFoundReason::PrivateInCoreRoot(loc)
						}
						_ => reason,
					},
				},
				found => found,
			}
		}
		found => found,
	}
}

fn lookup_in(
	entries: &[NamespaceData],
	use_items: &[UseItemDecl],
	chains: &mut ChainSink<'_>,
	accessor: Scope,
	target: Namespace,
	name: SymbolU32,
) -> BindingLookup {
	match entries[usize::from(target)].symbols.bindings.get(&name) {
		Some(binding) => BindingLookup::Found {
			target: binding.target,
			visibility: binding.visibility,
			reachable: entry_is_accessible_from(
				entries,
				accessor,
				target,
				binding.visibility,
			),
			import: match binding.source {
				BindingSource::Definition => None,
				BindingSource::Import { item, .. } => Some(item),
			},
			chain: match binding.source {
				BindingSource::Definition => PackageChainIdx::EMPTY,
				BindingSource::Import { chain, .. } => chain,
			},
		},
		None => indirect_lookup_in(
			entries, use_items, chains, accessor, target, name,
		),
	}
}

fn indirect_lookup_in(
	entries: &[NamespaceData],
	use_items: &[UseItemDecl],
	chains: &mut ChainSink<'_>,
	accessor: Scope,
	target: Namespace,
	name: SymbolU32,
) -> BindingLookup {
	let Some(target) = entry_as_scope(entries, target) else {
		return BindingLookup::NotFound {
			reason: NotFoundReason::Unbound,
		};
	};
	let mut candidates = CandidateMerge::new();

	for glob in entry_scope(entries, target).glob_imports.iter().copied() {
		let item = &use_items[usize::from(glob.use_item)];
		let glob_visibility = Visibility::from(item.pub_at);
		if !entry_is_accessible_from(
			entries,
			accessor,
			target.into(),
			glob_visibility,
		) {
			continue;
		}
		let edge_span = glob_span_in(entries, use_items, glob.use_item);

		match lookup_in(
			entries,
			use_items,
			chains,
			accessor,
			glob.namespace,
			name,
		) {
			BindingLookup::NotFound { reason } => {
				if let NotFoundReason::SkippedByGlob(skipped) = reason {
					candidates.skip(skipped);
				}
			}
			// A glob brings in only what the scope it is written in can
			// see in the namespace it names.
			BindingLookup::Found {
				target: found,
				visibility,
				..
			} if !entry_is_accessible_from(
				entries,
				target,
				glob.namespace,
				visibility,
			) =>
			{
				if let Some(loc) = found.loc() {
					candidates.skip(SkippedBinding {
						loc,
						glob: glob.use_item,
					});
				}
			}
			// Reachable as far as the binding is: the glob itself is
			// visible to `accessor`, checked above.
			BindingLookup::Found {
				target,
				visibility,
				reachable,
				chain: inner_chain,
				..
			} => {
				let chain = chains.concat(glob.chain, inner_chain);
				candidates.push(GlobCandidate {
					target,
					visibility,
					reachable,
					span: edge_span,
					glob: glob.use_item,
					chain,
				});
			}
			BindingLookup::Ambiguous(nested) => {
				for candidate in nested {
					let chain = chains.concat(glob.chain, candidate.chain);
					candidates.push(GlobCandidate {
						glob: glob.use_item,
						chain,
						..candidate
					});
				}
			}
		}
	}

	candidates.finish()
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub(super) enum BindingTarget {
	Accessible(ItemLoc),
	Error,
}

impl BindingTarget {
	/// The underlying definition this target names, if it names one at all
	/// — `Error` doesn't, since it's recovery state for an already-diagnosed
	/// failure rather than a reference to anything real.
	pub(super) fn loc(self) -> Option<ItemLoc> {
		match self {
			Self::Accessible(key) => Some(key),
			Self::Error => None,
		}
	}
}

#[derive(Clone)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
enum BindingSource {
	Definition,
	Import {
		item: UseItemIndex,
		chain: PackageChainIdx,
	},
}

#[derive(Clone)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub(super) struct Binding {
	pub(super) target: BindingTarget,
	pub(super) visibility: Visibility,
	source: BindingSource,
}

impl Binding {
	fn definition(loc: ItemLoc, visibility: Visibility) -> Self {
		Self {
			target: BindingTarget::Accessible(loc),
			visibility,
			source: BindingSource::Definition,
		}
	}

	/// A name declared by a definition that could not be resolved, such as
	/// a package instance whose key the manifest does not declare. It carries
	/// no `ItemLoc`, so a path through it ends silently on top of the error
	/// already reported at the declaration, instead of adding "undeclared"
	/// errors at every use.
	fn poisoned(visibility: Visibility) -> Self {
		Self {
			target: BindingTarget::Error,
			visibility,
			source: BindingSource::Definition,
		}
	}

	pub(super) fn import(
		target: BindingTarget,
		visibility: Visibility,
		index: UseItemIndex,
		chain: PackageChainIdx,
	) -> Self {
		Self {
			target,
			visibility,
			source: BindingSource::Import { item: index, chain },
		}
	}

	/// Where this binding itself was declared. For an import this is the local
	/// name at the `use` site, not the definition its target eventually names.
	pub(super) fn declaration_span(
		&self,
		namespaces: &Namespaces,
		use_items: &[UseItemDecl],
	) -> SourceSpan {
		match self.source {
			BindingSource::Definition => {
				let loc = match self.target {
					BindingTarget::Accessible(key) => key,
					// Only a binding that rejected an insertion is asked
					// for its declaration, and an `Error` one never does.
					BindingTarget::Error => {
						unreachable!(
							"a poisoned binding never collides, so nothing \
							 asks where it was declared"
						)
					}
				};
				loc.source_span(namespaces)
			}

			BindingSource::Import { item: index, .. } => {
				let item = &use_items[usize::from(index)];
				let span = match item.kind {
					UseItemKind::Name { name, alias, .. } => {
						alias.unwrap_or(name).span
					}
					UseItemKind::Glob { span, .. } => span,
				};
				SourceSpan::new(namespaces.file_id(item.namespace.into()), span)
			}
		}
	}
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct ModuleDecl {
	/// Its row, in the table of the scope `mod foo` is written in, which is
	/// where its name is bound and what `super` names inside it.
	pub loc: ItemLoc,
	pub scope: Scope,
	/// The file that IS `foo`'s content: `foo.wx` for `mod foo;`, or the
	/// file `mod foo { .. }` is written in, its row's
	/// (`Declarations::file_id(decl)`), for an inline module.
	pub own_file: FileId,
}

/// One `use path::*;` edge — the namespace it resolved to, plus which item
/// produced it.
///
/// `use_item` is a back-reference, not a copy: `pub_at`, the declaring
/// namespace, and (via `UseItemKind::Glob`) the `x::*` span all already live
/// on the `UseItemDecl` — duplicating them here would just be two copies of
/// the same fact able to drift, the same reason `Binding::source` points at
/// a `UseItemIndex` instead of cloning what it needs out of it. `namespace`
/// is the one genuinely new fact this pass computes: the item only ever
/// stores its *unresolved* `path`, and resolving it to a namespace is this
/// whole pass's job.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct GlobImport {
	pub use_item: UseItemIndex,
	pub namespace: Namespace,
	/// Package instance chain crossed by `use path::*;` itself, outermost
	/// first.
	pub chain: PackageChainIdx,
}

/// An import block's entry: the field of the block's module the host
/// provides its item as. Wasm allows one `module.field` to be imported as
/// several items, so the field is not an identity: the entry is keyed by the
/// item it declares.
pub struct ImportEntry {
	/// The string written before the item, or else the item's name, which
	/// then names it both in wx and to the host (as
	/// `ExportEntrySource::external_span` does for `export { run }`).
	pub field: Spanned<SymbolU32>,
	/// The entry as written, `"field":` included, in the block's file.
	pub span: TextSpan,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct ImportDecl {
	/// Its row, in the table of the scope the block is written in, where
	/// its alias is bound.
	pub loc: ItemLoc,
	pub scope: Scope,
	pub external_name: ast::Spanned<SymbolU32>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub enum MemberKind {
	Function(FunctionIdx),
	Method(FunctionIdx),
	Constant(ConstIdx),
	AssociatedType(AliasIdx),
}

impl MemberKind {
	/// Whether `other` is a member of the same kind: a function provides a
	/// function or a method declaration alike, since what makes one a method
	/// is its first parameter, which conformance compares.
	pub(super) fn same_kind(self, other: Self) -> bool {
		matches!(
			(self, other),
			(
				Self::Function(_) | Self::Method(_),
				Self::Function(_) | Self::Method(_)
			) | (Self::Constant(_), Self::Constant(_))
				| (Self::AssociatedType(_), Self::AssociatedType(_))
		)
	}
}

/// A typed index of a declaration: reaches its row through its arena entry's
/// `loc`. An impl is not one (it has no row), so a signature query is not.
pub trait Declared: Copy {
	fn loc(self, decls: &Declarations) -> ItemLoc;
}

macro_rules! declared {
	($($index:ty => $arena:ident),* $(,)?) => {
		$(impl Declared for $index {
			fn loc(self, decls: &Declarations) -> ItemLoc {
				decls.$arena[usize::from(self)].loc
			}
		})*
	};
}

declared! {
	StructIdx => structs,
	EnumIdx => enums,
	TraitIdx => traits,
	TypesetIdx => typesets,
	AliasIdx => aliases,
	FunctionIdx => functions,
	ConstIdx => constants,
	MemoryIdx => memories,
	GlobalIdx => globals,
	PackageParamIdx => package_params,
}

impl Declared for BodyOwner {
	fn loc(self, decls: &Declarations) -> ItemLoc {
		match self {
			Self::Const(index) => index.loc(decls),
			Self::Function(index) => index.loc(decls),
			Self::Global(index) => index.loc(decls),
		}
	}
}

impl Declared for MemberKind {
	fn loc(self, decls: &Declarations) -> ItemLoc {
		match self {
			Self::Function(index) | Self::Method(index) => index.loc(decls),
			Self::Constant(index) => index.loc(decls),
			Self::AssociatedType(index) => index.loc(decls),
		}
	}
}

/// Where a declaration is made: slot `decl_idx` of `namespace`'s table, the
/// row (`ItemDecl`) it addresses. A location, as rust-analyzer's `ItemLoc`
/// is, not an id assigned to the declaration.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct ItemLoc {
	pub(super) namespace: Namespace,
	pub(super) decl_idx: DeclIdx,
}

impl ItemLoc {
	#[inline]
	pub fn new(namespace: Namespace, decl_idx: DeclIdx) -> Self {
		Self {
			namespace,
			decl_idx,
		}
	}

	#[inline]
	pub fn source_span(self, namespaces: &Namespaces) -> SourceSpan {
		let symbols = namespaces.symbols(self.namespace);
		SourceSpan::new(
			symbols.file_id,
			symbols.items[usize::from(self.decl_idx)].name.span,
		)
	}

	#[inline]
	pub(super) fn symbol_kind(self, decls: &Declarations) -> DeclKind {
		decls.namespaces.kind(self)
	}
}

pub(super) struct DuplicateDefinitionDiagnostic<'strings> {
	pub(super) strings: &'strings ast::StringInterner,
	pub(super) name: SymbolU32,
	pub(super) definitions: (SourceSpan, SourceSpan),
}

impl DuplicateDefinitionDiagnostic<'_> {
	pub(super) fn report(self) -> Diagnostic<FileId> {
		let name = self.strings.resolve(self.name).unwrap();

		let (a, b) = self.definitions;
		// Most declarations in one namespace share a file, but file modules and
		// imported bindings can make a collision span files. Preserve insertion
		// order across files; within one file, keep diagnostics source-ordered.
		let (first, second) =
			if a.file_id == b.file_id && a.span.start > b.span.start {
				(b, a)
			} else {
				(a, b)
			};

		Diagnostic::error()
			.with_code(DiagnosticCode::DuplicateDefinition.code())
			.with_message(format!(
				"the name `{name}` is defined multiple times"
			))
			.with_label(
				second
					.primary_label()
					.with_message(format!("`{name}` redefined here")),
			)
			.with_label(
				first.secondary_label().with_message(format!(
					"previous definition of `{name}` here"
				)),
			)
	}
}

/// How an item is reached from its package's root: the declarations passed
/// through, outermost first, the item itself last ([`Semantics::item_path`],
/// [`Declarations::declared_path`]). Each step is a row with a name of its own
/// (a module, an import block, an enum, a trait, a type, or the item). A
/// package has no name of its own, only the key each dependent gives it, so
/// naming it is left to whoever displays the path.
///
/// [`Semantics::item_path`]: super::Semantics::item_path
#[derive(Clone, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct ItemPath {
	pub package: PackageId,
	pub steps: Vec<ItemLoc>,
}

impl Declarations {
	/// The path to `item`, declared in a namespace rather than as a member of
	/// a trait or an impl, through the namespaces it is in: modules, enums
	/// and import blocks.
	pub fn declared_path(&self, item: ItemLoc) -> ItemPath {
		let mut steps = vec![item];
		loop {
			let enclosing =
				match self.namespaces.owner(steps.last().unwrap().namespace) {
					NamespaceOwner::Package(package) => {
						steps.reverse();
						return ItemPath { package, steps };
					}
					NamespaceOwner::Module(index) => {
						self.modules[usize::from(index)].loc
					}
					NamespaceOwner::Enum(index) => {
						self.enums[usize::from(index)].loc
					}
					NamespaceOwner::Import(index) => {
						self.imports[usize::from(index)].loc
					}
				};
			steps.push(enclosing);
		}
	}

	/// The names of `path`'s steps, joined by `::`: `shapes::Point::origin`.
	/// Its package is not named; a caller writes the prefix its view of the
	/// package gives it.
	pub fn path_text(
		&self,
		path: &ItemPath,
		strings: &StringInterner,
	) -> String {
		let mut text = String::new();
		for &step in &path.steps {
			if !text.is_empty() {
				text.push_str("::");
			}
			let name = self.item(step).name.inner;
			text.push_str(strings.resolve(name).expect(
				"a declared name is interned by the interner its declarations were built with",
			));
		}
		text
	}
}

impl Declarations {
	/// The namespace a path through this declaration enters.
	pub(super) fn entered_by(&self, loc: ItemLoc) -> Option<NamespaceIdx> {
		NamespaceDeclarations {
			modules: &self.modules,
			enums: &self.enums,
			imports: &self.imports,
		}
		.entered_by(&self.namespaces, loc)
	}

	/// The declaration `loc` addresses, its row.
	pub fn item(&self, loc: ItemLoc) -> &ItemDecl {
		self.namespaces.item(loc)
	}

	/// The import block entry `loc` is declared in, when it is imported from
	/// the host.
	pub fn import_entry(&self, loc: ItemLoc) -> Option<&ImportEntry> {
		self.import_entries.get(&loc)
	}

	/// The scope where the declaration's signature resolves names. Enum
	/// variants use the scope surrounding their enum, not its variant table.
	pub fn scope(&self, loc: ItemLoc) -> Scope {
		self.namespaces.lexical_scope(loc.namespace)
	}

	/// Whether code in `accessor` can construct or destructure the struct:
	/// its constructor is as visible as the struct and every one of its
	/// fields, and the struct's own visibility is its binding's.
	pub fn constructor_accessible(
		&self,
		accessor: Scope,
		struct_index: StructIdx,
	) -> bool {
		let decl = &self.structs[usize::from(struct_index)];
		let owner = Namespace::from(self.scope(decl.loc));
		self.fields
			.visibility(decl.fields)
			.iter()
			.all(|&visibility| {
				self.namespaces
					.is_accessible_from(accessor, owner, visibility)
			})
	}

	/// The file `loc` is declared in: its table's, since every namespace is
	/// written in one file.
	pub fn file_id(&self, loc: ItemLoc) -> FileId {
		self.namespaces.file_id(loc.namespace)
	}

	/// The package `loc` is declared in.
	pub fn package_id(&self, loc: ItemLoc) -> PackageId {
		self.namespaces.scope(self.scope(loc)).package_id
	}

	/// The name `index`'s declaration is written with, from its row.
	/// The trait an associated type declaration belongs to.
	pub(super) fn alias_trait(&self, declaration: AliasIdx) -> TraitIdx {
		match self.aliases[usize::from(declaration)].owner {
			MemberOwner::Trait(trait_index) => trait_index,
			_ => unreachable!("a projection names a trait's declaration"),
		}
	}

	pub fn name(&self, index: impl Declared) -> Spanned<SymbolU32> {
		self.item(index.loc(self)).name
	}

	/// Whether the compiler implements `function` (`#[intrinsic]`).
	pub fn is_intrinsic(&self, function: FunctionIdx) -> bool {
		self.functions[usize::from(function)]
			.attributes
			.contains(Attributes::INTRINSIC)
	}

	/// The binding mode of `function`'s parameter at `index`, or `Owned` if out
	/// of range.
	pub fn param_mode(
		&self,
		function: FunctionIdx,
		index: usize,
	) -> BindingMode {
		let params = self.functions[usize::from(function)].params;
		self.params.mode(params, index)
	}

	/// Whether any parameter of `function` is borrowed (`&` or `&mut`).
	pub fn has_borrow_params(&self, function: FunctionIdx) -> bool {
		let params = self.functions[usize::from(function)].params;
		self.params.has_borrows(params)
	}

	/// Returns the registry alongside `ast_nodes` — every top-level item in
	/// parse order, for Phase 2's demand-driven `ensure_signature` to walk.
	/// Kept separate rather than a field: the registry itself needs no
	/// lifetime, since nothing else in it borrows the AST, and callers who
	/// only need the registry (like tests exercising this phase alone) can
	/// drop `ast_nodes` immediately instead of carrying an AST borrow
	/// alongside it.
	pub(super) fn build<'ast>(
		packages: &'ast [Package],
		asts: &'ast [ast::AST],
		files: &Files,
		strings: &mut ast::StringInterner,
		diagnostics: &mut Vec<Diagnostic<FileId>>,
		resolutions: &mut NameResolutions,
		core_package: PackageId,
		root_package: PackageId,
	) -> (Self, Vec<AstEntry>) {
		DeclarationsBuilder::build(
			packages,
			asts,
			files,
			strings,
			diagnostics,
			resolutions,
			core_package,
			root_package,
		)
	}
}

impl Declarations {
	/// Where `loc` is declared: the span of its name.
	pub fn declaration_span(&self, loc: ItemLoc) -> SourceSpan {
		loc.source_span(&self.namespaces)
	}
}

impl<'ast, 'ctx> DeclarationsBuilder<'ast, 'ctx> {
	fn build(
		packages: &'ast [Package],
		asts: &'ast [ast::AST],
		files: &'ctx Files,
		strings: &'ctx mut ast::StringInterner,
		diagnostics: &'ctx mut Vec<Diagnostic<FileId>>,
		resolutions: &mut NameResolutions,
		core_package: PackageId,
		root_package: PackageId,
	) -> (Declarations, Vec<AstEntry>) {
		let mut namespaces = Namespaces::new(core_package);
		for package in packages {
			debug_assert_eq!(
				namespaces.packages.len(),
				package.id.as_usize(),
				"packages are listed in `PackageId` order"
			);
			let own_namespace = namespaces.next_index();
			let root = ItemLoc::new(own_namespace, DeclIdx::SELF);
			let self_instance = PackageInstanceIdx::new(
				u32::try_from(namespaces.package_instances.len()).unwrap(),
			);
			debug_assert_eq!(usize::from(self_instance), package.id.as_usize());
			let mut symbols = SymbolTable::new(
				package.modules[package.root.as_usize()].file_id,
			);
			// Generated: nobody writes it, so its name is `package` and its
			// span empty.
			symbols.items.push(ItemDecl::new(
				DeclKind::PackageInstance(self_instance),
				Spanned {
					inner: Keyword::Package.symbol(),
					span: TextSpan::empty_at(TextOffset::ZERO),
				},
				Visibility::Private,
			));

			let scope = namespaces.push_scope(
				symbols,
				ScopeTable {
					owner: ScopeOwner::Package(package.id),
					declaration: root,
					parent: None,
					package_id: package.id,
					glob_imports: Vec::new(),
				},
			);
			namespaces.package_instances.push(PackageInstanceDecl {
				scope,
				kind: PackageInstanceKind::SelfPackage(package.id),
			});
			namespaces.packages.push(scope);
		}

		let mut builder = Self {
			diagnostics,
			namespaces,
			strings,
			files,
			root_package,
			packages,
			asts,
			imports: Vec::new(),
			modules: Vec::new(),
			traits: Vec::new(),
			trait_impls: Vec::new(),
			inherent_impls: Vec::new(),
			aliases: Vec::new(),
			structs: Vec::new(),
			enums: Vec::new(),
			fields: FieldArena::default(),
			params: ParamArena::default(),
			typesets: Vec::new(),
			functions: Vec::new(),
			memories: Vec::new(),
			globals: Vec::new(),
			constants: Vec::new(),
			package_params: Vec::new(),
			package_param_lists: packages.iter().map(|_| Vec::new()).collect(),
			use_items: Vec::new(),
			use_paths: Vec::new(),
			ast_nodes: Vec::new(),
			exports: FxHashMap::default(),
			import_entries: FxHashMap::default(),
			package_members: packages
				.iter()
				.map(|_| FxHashMap::default())
				.collect(),
			intrinsics: IntrinsicDefs::default(),
			pending_named_imports: FxHashMap::default(),
			pending_glob_targets: FxHashMap::default(),
		};

		let file_namespaces = builder.compute_file_namespaces(packages);
		for source_module in packages
			.iter()
			.flat_map(|package_graph| package_graph.modules.iter())
		{
			let scope = file_namespaces[source_module.file_id.as_usize()];
			let ast = &asts[source_module.file_id.as_usize()];
			for id in ast.ids(ast.root) {
				builder.scan_item(source_module.file_id, scope, id);
			}
		}
		// A package instance's key names the package it instantiates, as
		// `package::` names a package's own: by its row.
		for instance in &builder.namespaces.package_instances {
			let PackageInstanceKind::Dependency { key, package } =
				instance.kind
			else {
				continue;
			};
			let file = builder.namespaces.file_id(instance.scope.into());
			resolutions.record(
				Site::Label(SourceSpan::new(file, key.span)),
				Reference::Item {
					item: ItemLoc::new(
						builder.namespaces.package_scope(package).into(),
						DeclIdx::SELF,
					),
					route: Route::Direct,
				},
			);
		}

		let unresolved_imports = ImportResolver::resolve_imports(
			builder.diagnostics,
			resolutions,
			builder.strings,
			&mut builder.namespaces,
			NamespaceDeclarations {
				modules: &builder.modules,
				enums: &builder.enums,
				imports: &builder.imports,
			},
			&builder.use_items,
			&builder.use_paths,
			&builder.pending_named_imports,
			&builder.pending_glob_targets,
		);

		let decls = Declarations {
			root_package,
			namespaces: builder.namespaces,
			file_namespaces,
			modules: builder.modules,
			imports: builder.imports,
			exports: builder.exports,
			import_entries: builder.import_entries,
			traits: builder.traits,
			trait_impls: builder.trait_impls,
			inherent_impls: builder.inherent_impls,
			structs: builder.structs,
			enums: builder.enums,
			fields: builder.fields,
			params: builder.params,
			typesets: builder.typesets,
			functions: builder.functions,
			memories: builder.memories,
			globals: builder.globals,
			constants: builder.constants,
			package_params: builder.package_params,
			package_param_lists: builder.package_param_lists,
			use_items: builder.use_items,
			intrinsics: builder.intrinsics,
			aliases: builder.aliases,
		};
		report_unresolved_imports(
			&decls,
			builder.strings,
			&builder.use_paths,
			unresolved_imports,
			builder.diagnostics,
		);

		(decls, builder.ast_nodes)
	}

	/// Records the entry `loc` is declared in: `span`, as written, and the
	/// field it is provided as, the string `written` or else `name`. A
	/// string that does not decode (which is reported) keeps its span, with
	/// `name` as its value.
	fn push_import_entry(
		&mut self,
		file_id: FileId,
		loc: ItemLoc,
		written: Option<TextSpan>,
		name: Spanned<SymbolU32>,
		span: TextSpan,
	) {
		let field = match written {
			Some(written) => Spanned {
				inner: self
					.intern_string(file_id, written)
					.unwrap_or(name.inner),
				span: written,
			},
			None => name,
		};
		self.import_entries.insert(loc, ImportEntry { field, span });
	}

	fn intern_string(
		&mut self,
		file_id: FileId,
		span: TextSpan,
	) -> Result<SymbolU32, ()> {
		let source = &self.files.get(file_id).unwrap().source;
		let decoded = unescape_string_literal(span.extract_str(source))
			.map_err(|error| {
				self.diagnostics
					.push(error.diagnostic(SourceSpan::new(file_id, span)))
			})?;
		Ok(self.strings.get_or_intern(decoded))
	}

	/// Phase 1a — one namespace per file. Runs before any item is scanned,
	/// so a `mod foo;` declaration (Phase 1b) always finds its content
	/// file's namespace already in place. Pushed in the same order vfs
	/// assigned `FileId`s (each package's whole module tree is loaded, in
	/// module-push order, before the next package starts — see
	/// `Loader::load_module` in `vfs/mod.rs`), so this traversal always has
	/// a parent's namespace ready before any of its children need it, and
	/// `push` alone keeps every entry aligned to its `FileId` without
	/// needing to index ahead of the vec's current length.
	fn compute_file_namespaces(&mut self, packages: &[Package]) -> Vec<Scope> {
		let mut file_namespaces = Vec::with_capacity(self.files.len());
		for source_module in packages
			.iter()
			.flat_map(|package_graph| package_graph.modules.iter())
		{
			debug_assert_eq!(
				file_namespaces.len(),
				source_module.file_id.as_usize(),
				"vfs must assign FileIds in package/module push order",
			);
			let package = &packages[source_module.package_id.as_usize()];
			let scope = match &source_module.declaration {
				None => self.namespaces.package_scope(package.id),
				Some(declaration) => {
					let parent_module =
						&package.modules[declaration.parent.as_usize()];
					let parent_namespace =
						file_namespaces[parent_module.file_id.as_usize()];
					let module = self.push_module(
						parent_namespace,
						source_module.file_id,
						declaration.name,
						declaration.pub_at,
					);
					if let Err(collision) = self.bind_child(
						parent_namespace,
						declaration.name.inner,
						self.modules[usize::from(module)].loc,
						Visibility::from(declaration.pub_at),
					) {
						self.diagnostics.push(
							DuplicateDefinitionDiagnostic {
								strings: self.strings,
								name: declaration.name.inner,
								definitions: (
									self.definition_span(collision),
									SourceSpan::new(
										parent_module.file_id,
										declaration.name.span,
									),
								),
							}
							.report(),
						);
					}
					self.modules[usize::from(module)].scope
				}
			};
			file_namespaces.push(scope);
		}

		file_namespaces
	}

	#[inline]
	fn push_trait(&mut self, item: TraitDecl) -> TraitIdx {
		let index = TraitIdx::new(u32::try_from(self.traits.len()).unwrap());
		self.traits.push(item);
		index
	}

	/// The index the next `push_trait_impl` gives: a generated impl's
	/// associated types name their impl before it, listing them, is pushed.
	#[inline]
	fn next_trait_impl_index(&self) -> TraitImplIdx {
		TraitImplIdx::new(u32::try_from(self.trait_impls.len()).unwrap())
	}

	#[inline]
	fn push_trait_impl(&mut self, item: TraitImplDecl) -> TraitImplIdx {
		let index = self.next_trait_impl_index();
		self.trait_impls.push(item);
		index
	}

	/// A generated impl's associated type, `name`, and its row in
	/// `namespace`'s table: a member of the impl that the declaration whose
	/// name is at `generator` generates. It has no written name; its empty
	/// span, at the generator's, keeps it out of the name-to-definition
	/// table.
	fn push_generated_assoc_type(
		&mut self,
		namespace: Scope,
		owner: TraitImplIdx,
		name: SymbolU32,
		generator: TextSpan,
	) -> AliasIdx {
		let index = AliasIdx::new(u32::try_from(self.aliases.len()).unwrap());
		let name = Spanned {
			inner: name,
			span: TextSpan::new(generator.start, generator.start),
		};
		let loc = self.push_decl(
			namespace.into(),
			ItemDecl::new(
				DeclKind::AssocType(index),
				name,
				Visibility::Private,
			),
		);
		self.aliases.push(AliasDecl {
			loc,
			owner: MemberOwner::TraitImpl(owner),
		});
		index
	}

	/// Pre-allocates a memory declaration's synthetic `impl Memory for
	/// <memory>` — see `MemoryDecl`'s own doc comment for why this never
	/// needs `IntrinsicDefs::memory` to already be resolved.
	fn synthesize_memory_impl(
		&mut self,
		file_id: FileId,
		namespace: Scope,
		name_span: TextSpan,
	) -> (TraitImplIdx, AliasIdx) {
		let size_symbol = self.strings.get_or_intern("Size");
		let trait_impl_index = self.next_trait_impl_index();
		let size_assoc_type_index = self.push_generated_assoc_type(
			namespace,
			trait_impl_index,
			size_symbol,
			name_span,
		);
		self.push_trait_impl(TraitImplDecl {
			file_id,
			target_span: name_span,
			namespace,
			members: vec![TraitMemberDecl {
				kind: MemberKind::AssociatedType(size_assoc_type_index),
				span: name_span,
			}],
			bindings: FxHashMap::from_iter([(size_symbol, MemberIdx::new(0))]),
		});
		(trait_impl_index, size_assoc_type_index)
	}

	/// Pre-allocates a global declaration's synthetic `impl Global for
	/// <global>` and, if `mutable`, the additional `impl GlobalMut for
	/// <global>` — see `GlobalDecl`'s own doc comment.
	fn synthesize_global_impl(
		&mut self,
		file_id: FileId,
		namespace: Scope,
		name_span: TextSpan,
		mutable: bool,
	) -> (TraitImplIdx, AliasIdx, Option<TraitImplIdx>) {
		let value_symbol = self.strings.get_or_intern("Value");
		let trait_impl_index = self.next_trait_impl_index();
		let value_assoc_type_index = self.push_generated_assoc_type(
			namespace,
			trait_impl_index,
			value_symbol,
			name_span,
		);
		self.push_trait_impl(TraitImplDecl {
			file_id,
			target_span: name_span,
			namespace,
			members: vec![TraitMemberDecl {
				kind: MemberKind::AssociatedType(value_assoc_type_index),
				span: name_span,
			}],
			bindings: FxHashMap::from_iter([(value_symbol, MemberIdx::new(0))]),
		});
		// `GlobalMut` declares no members of its own (`func set` has a
		// default body reusing `Global::Value`) — an empty impl is enough
		// to make it a dispatch candidate.
		let mut_trait_impl_index = mutable.then(|| {
			self.push_trait_impl(TraitImplDecl {
				file_id,
				target_span: name_span,
				namespace,
				members: Vec::new(),
				bindings: FxHashMap::default(),
			})
		});
		(
			trait_impl_index,
			value_assoc_type_index,
			mut_trait_impl_index,
		)
	}

	/// Pre-allocates a function's synthetic `impl <function>: Call` and
	/// `impl <function>: Function` — see `FunctionImpls`.
	fn synthesize_function_impls(
		&mut self,
		file_id: FileId,
		namespace: Scope,
		name_span: TextSpan,
	) -> FunctionImpls {
		let args_symbol = self.strings.get_or_intern("Args");
		let result_symbol = self.strings.get_or_intern("Result");
		let call_impl_index = self.next_trait_impl_index();
		let args_assoc_type_index = self.push_generated_assoc_type(
			namespace,
			call_impl_index,
			args_symbol,
			name_span,
		);
		let result_assoc_type_index = self.push_generated_assoc_type(
			namespace,
			call_impl_index,
			result_symbol,
			name_span,
		);
		self.push_trait_impl(TraitImplDecl {
			file_id,
			target_span: name_span,
			namespace,
			members: vec![
				TraitMemberDecl {
					kind: MemberKind::AssociatedType(args_assoc_type_index),
					span: name_span,
				},
				TraitMemberDecl {
					kind: MemberKind::AssociatedType(result_assoc_type_index),
					span: name_span,
				},
			],
			bindings: FxHashMap::from_iter([
				(args_symbol, MemberIdx::new(0)),
				(result_symbol, MemberIdx::new(1)),
			]),
		});
		let function_impl_index = self.push_trait_impl(TraitImplDecl {
			file_id,
			target_span: name_span,
			namespace,
			members: Vec::new(),
			bindings: FxHashMap::default(),
		});
		FunctionImpls {
			call_impl_index,
			args_assoc_type_index,
			result_assoc_type_index,
			function_impl_index,
		}
	}

	/// Reads the attributes written on one item. An unknown name is ignored
	/// with a warning, since no attribute changes what a program means; a
	/// known one on the wrong item, or in the wrong form, is an error.
	fn scan_attributes(
		&mut self,
		file_id: FileId,
		target: AttributeTarget,
		attributes: ast::List<ast::Attribute>,
	) -> Attributes {
		let attributes = self.ast(file_id).list(attributes);
		let mut flags = Attributes::empty();
		let mut first: [Option<TextSpan>; KnownAttribute::ALL.len()] =
			[None; KnownAttribute::ALL.len()];
		for attribute in attributes {
			let name = self.strings.resolve(attribute.name.inner).unwrap();
			let Some(known) = KnownAttribute::from_name(name) else {
				self.diagnostics.push(report_unknown_attribute(
					file_id,
					attribute.name,
					name,
				));
				continue;
			};
			if !known.targets().contains(&target) {
				self.diagnostics.push(report_misplaced_attribute(
					file_id,
					attribute.name.span,
					known,
					target,
				));
				continue;
			}
			let has_arguments =
				matches!(attribute.value, ast::AttributeValue::Named(_));
			if known.takes_arguments() != has_arguments {
				self.diagnostics.push(report_malformed_attribute(
					file_id,
					attribute.name.span,
					known,
				));
				continue;
			}
			let slot = &mut first[known as usize];
			if let Some(first_span) = *slot {
				self.diagnostics.push(report_duplicate_attribute(
					file_id,
					attribute.name.span,
					first_span,
					known,
				));
				continue;
			}
			*slot = Some(attribute.name.span);
			flags.insert(known.flag());
		}
		flags
	}

	fn report_intrinsic_outside_core(
		&mut self,
		file_id: FileId,
		attributes: ast::List<ast::Attribute>,
	) {
		let span = self
			.ast(file_id)
			.list(attributes)
			.iter()
			.find(|attribute| {
				self.strings.resolve(attribute.name.inner)
					== Some(KnownAttribute::Intrinsic.name())
			})
			.expect("the flag comes from a written `#[intrinsic]`")
			.name
			.span;
		self.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::IntrinsicOutsideCore.code())
				.with_message(
					"`#[intrinsic]` can only be written in a core package",
				)
				.with_label(SourceSpan::new(file_id, span).primary_label())
				.with_note("the compiler implements only core's intrinsics"),
		);
	}

	/// What a memory's `#[memory_limits]` says: the first one with an
	/// argument list (`scan_attributes` reports any other). An argument
	/// that says nothing (an unknown name, a name written twice, a value
	/// that is not a number) is reported (`InvalidMemoryLimits`) and left out.
	fn resolve_memory_limits(
		&mut self,
		file_id: FileId,
		attributes: ast::List<ast::Attribute>,
	) -> MemoryLimits {
		let ast = self.ast(file_id);
		let attributes = ast.list(attributes);
		let mut limits = MemoryLimits::default();
		let Some(arguments) =
			attributes
				.iter()
				.find_map(|attribute| match &attribute.value {
					ast::AttributeValue::Named(arguments)
						if KnownAttribute::from_name(
							self.strings.resolve(attribute.name.inner).unwrap(),
						) == Some(KnownAttribute::MemoryLimits) =>
					{
						Some(arguments)
					}
					_ => None,
				})
		else {
			return limits;
		};
		let mut written = [None::<TextSpan>; 2];
		for (&label, &value) in ast
			.list(arguments.labels)
			.iter()
			.zip(ast.list(arguments.values))
		{
			let name = self.strings.resolve(label.inner).unwrap();
			let (slot, bound) = match name {
				"min_pages" => (0, &mut limits.min_pages),
				"max_pages" => (1, &mut limits.max_pages),
				_ => {
					self.diagnostics.push(
						Diagnostic::error()
							.with_code(
								DiagnosticCode::InvalidMemoryLimits.code(),
							)
							.with_message(format!(
								"`#[memory_limits]` has no argument `{name}`"
							))
							.with_label(
								SourceSpan::new(file_id, label.span)
									.primary_label(),
							)
							.with_note(
								"its arguments are `min_pages` and `max_pages`",
							),
					);
					continue;
				}
			};
			if let Some(first) = written[slot] {
				self.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::InvalidMemoryLimits.code())
						.with_message(format!("`{name}` is written twice"))
						.with_label(
							SourceSpan::new(file_id, label.span)
								.primary_label(),
						)
						.with_label(
							SourceSpan::new(file_id, first)
								.secondary_label()
								.with_message("first written here"),
						),
				);
				continue;
			}
			written[slot] = Some(label.span);
			// A count of pages is an integer literal; the shorthand
			// `{ min_pages }` parses as a path over the label's span, so it
			// falls through to the same diagnostic.
			match ast.expr(value) {
				ast::Expression::Int { value: pages } => {
					*bound = Some(Spanned {
						inner: pages,
						span: ast.expr_span(value),
					})
				}
				_ => {
					self.diagnostics.push(
						Diagnostic::error()
							.with_code(
								DiagnosticCode::InvalidMemoryLimits.code(),
							)
							.with_message(format!(
								"`{name}` must be a number of pages"
							))
							.with_label(
								SourceSpan::new(file_id, ast.expr_span(value))
									.primary_label()
									.with_message(
										"expected an integer literal",
									),
							),
					);
				}
			}
		}
		limits
	}

	#[inline]
	fn push_inherent_impl(
		&mut self,
		item: InherentImplDecl,
	) -> InherentImplIdx {
		let index = InherentImplIdx::new(
			u32::try_from(self.inherent_impls.len()).unwrap(),
		);
		self.inherent_impls.push(item);
		index
	}

	#[inline]
	fn push_use_path(&mut self, segment: UsePathSegment) -> UsePathIndex {
		let index =
			UsePathIndex::new(u32::try_from(self.use_paths.len()).unwrap());
		self.use_paths.push(segment);
		index
	}

	#[inline]
	fn push_use_item(&mut self, item: UseItemDecl) -> UseItemIndex {
		let index =
			UseItemIndex::new(u32::try_from(self.use_items.len()).unwrap());
		self.use_items.push(item);
		index
	}

	fn push_decl(
		&mut self,
		namespace: Namespace,
		definition: ItemDecl,
	) -> ItemLoc {
		let items = &mut self.namespaces.symbols_mut(namespace).items;
		let decl_idx = DeclIdx::new(u32::try_from(items.len()).unwrap());
		items.push(definition);
		ItemLoc::new(namespace, decl_idx)
	}

	/// Where `loc`'s name is written, for a collision's label.
	fn definition_span(&self, loc: ItemLoc) -> SourceSpan {
		loc.source_span(&self.namespaces)
	}

	fn insert_binding(
		&mut self,
		namespace: Namespace,
		name: SymbolU32,
		binding: Binding,
		span: TextSpan,
	) {
		if let Err(collision_key) =
			self.namespaces.try_insert_binding(namespace, name, binding)
		{
			self.report_duplicate(namespace, name, collision_key, span);
		}
	}

	/// A struct's fields, or an enum's repr, as one run of `fields`: a
	/// duplicate name keeps its slot (positions still match the declaration)
	/// but is unreachable by name.
	fn scan_fields(
		&mut self,
		file_id: FileId,
		fields: &[ast::StructField],
		spans: &[TextSpan],
	) -> FieldRange {
		let start = u32::try_from(self.fields.names.len()).unwrap();
		for (field, &span) in fields.iter().zip(spans) {
			let name =
				(!field.binding.is_missing()).then_some(field.binding.name);
			if let Some(name) = name {
				if name.inner == Keyword::SelfLower.symbol() {
					self.diagnostics
						.push(report_self_field(file_id, name.span));
				}
				let before = FieldRange {
					start,
					len: u32::try_from(self.fields.names.len()).unwrap()
						- start,
				};
				if let Some(first) = self.fields.lookup(before, name.inner) {
					let first_name = Spanned {
						inner: name.inner,
						span: self.fields.name_span(before, first),
					};
					self.diagnostics.push(report_duplicate_struct_field(
						self.strings,
						file_id,
						name,
						first_name,
					));
				}
			}
			self.fields.push(field, span);
		}
		FieldRange {
			start,
			len: u32::try_from(fields.len()).unwrap(),
		}
	}

	fn report_duplicate(
		&mut self,
		namespace: Namespace,
		name: SymbolU32,
		collision_key: ItemLoc,
		span: TextSpan,
	) {
		self.diagnostics.push(
			DuplicateDefinitionDiagnostic {
				strings: self.strings,
				name,
				definitions: (
					self.definition_span(collision_key),
					SourceSpan::new(self.namespaces.file_id(namespace), span),
				),
			}
			.report(),
		);
	}

	fn record_crate_member(
		&mut self,
		file_id: FileId,
		namespace: Scope,
		name: Spanned<SymbolU32>,
		next_slot: u32,
	) -> Option<u32> {
		let package = self.namespaces.scope(namespace).package_id;
		let source = SourceSpan::new(file_id, name.span);
		let members = &mut self.package_members[package.as_usize()];
		match members.get(&name.inner) {
			// The ordinary namespace already reports same-module collisions.
			Some(previous) => {
				if previous.namespace != namespace {
					self.diagnostics.push(
						DuplicateDefinitionDiagnostic {
							strings: self.strings,
							name: name.inner,
							definitions: (previous.source, source),
						}
						.report(),
					);
				}
				Some(previous.slot)
			}
			None => {
				members.insert(
					name.inner,
					PackageMember {
						namespace,
						source,
						slot: next_slot,
					},
				);
				None
			}
		}
	}

	#[allow(clippy::too_many_arguments)]
	fn scan_package_param(
		&mut self,
		item: ast::ItemId,
		file_id: FileId,
		namespace: Scope,
		pub_at: Option<TextOffset>,
		name: Spanned<SymbolU32>,
		generic_params_span: Option<TextSpan>,
		kind: PackageParamKind,
	) {
		let package = self.namespaces.scope(namespace).package_id;
		let kw = match kind {
			PackageParamKind::Type => "package type",
			PackageParamKind::Const => "package const",
		};
		if package == self.namespaces.core_package {
			self.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::PackageParamInCore.code())
					.with_message(format!(
						"`{kw}` is not permitted in the core package"
					))
					.with_label(
						SourceSpan::new(file_id, name.span).primary_label(),
					),
			);
			self.insert_binding(
				Namespace::from(namespace),
				name.inner,
				Binding::poisoned(Visibility::from(pub_at)),
				name.span,
			);
			return;
		}
		if let Some(span) = generic_params_span {
			self.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::PackageTypeGenericParams.code())
					.with_message(
						"generic parameters are not allowed on `package type`",
					)
					.with_label(SourceSpan::new(file_id, span).primary_label()),
			);
		}
		let param_index = PackageParamIdx::new(
			u32::try_from(self.package_params.len()).unwrap(),
		);
		let decl_kind = match kind {
			PackageParamKind::Type => DeclKind::PackageType(param_index),
			PackageParamKind::Const => DeclKind::PackageConst(param_index),
		};
		let loc = self.push_decl(
			Namespace::from(namespace),
			ItemDecl::new(decl_kind, name, Visibility::from(pub_at)),
		);
		self.insert_binding(
			Namespace::from(namespace),
			name.inner,
			Binding::definition(loc, Visibility::from(pub_at)),
			name.span,
		);
		let next_slot =
			u32::try_from(self.package_param_lists[package.as_usize()].len())
				.unwrap();
		let slot = match self
			.record_crate_member(file_id, namespace, name, next_slot)
		{
			Some(existing_slot) => existing_slot,
			None => {
				self.package_param_lists[package.as_usize()].push(param_index);
				next_slot
			}
		};
		self.package_params.push(PackageParamDecl {
			loc,
			package,
			index: slot,
			kind,
		});
		self.ast_nodes.push(AstEntry {
			file_id,
			namespace,
			node: AstNodeRef::PackageParam { item, param_index },
		});
	}

	/// Decodes a quoted manifest key and looks it up in the enclosing
	/// package's declared dependencies, reporting `UnknownPackage` if absent.
	/// Returns `None` if the string literal itself failed to decode.
	fn resolve_package_key(
		&mut self,
		file_id: FileId,
		namespace: Scope,
		package: TextSpan,
	) -> Option<(Spanned<SymbolU32>, Option<PackageId>)> {
		// A key that cannot be decoded was reported by `intern_string`.
		let key = self.intern_string(file_id, package).ok()?;
		let package_name = Spanned {
			inner: key,
			span: package,
		};
		let owner = self.namespaces.scope(namespace).package_id;
		let package_id = self.packages[owner.as_usize()]
			.dependencies
			.get(&package_name.inner)
			.copied();
		if package_id.is_none() {
			self.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::UnknownPackage.code())
					.with_message(format!(
						"no dependency named `{}` is declared in `wx.json`",
						self.strings.resolve(package_name.inner).unwrap(),
					))
					.with_label(
						SourceSpan::new(file_id, package_name.span)
							.primary_label()
							.with_message("not a declared dependency"),
					),
			);
		}
		Some((package_name, package_id))
	}

	/// Pushes a module, its row in `parent`'s table and its scope, which
	/// binds `self` to the module, `package` to its package's root and
	/// `super` to the scope it was declared in.
	fn push_module(
		&mut self,
		parent: Scope,
		own_file: FileId,
		name: Spanned<SymbolU32>,
		pub_at: Option<TextOffset>,
	) -> ModuleIdx {
		let index = ModuleIdx::new(u32::try_from(self.modules.len()).unwrap());
		let package_id = self.namespaces.scope(parent).package_id;
		let loc = self.push_decl(
			parent.into(),
			ItemDecl::new(
				DeclKind::Module(index),
				name,
				Visibility::from(pub_at),
			),
		);
		let scope = self.namespaces.push_scope(
			SymbolTable::new(own_file),
			ScopeTable::child(
				ScopeOwner::Module(index),
				loc,
				parent,
				package_id,
			),
		);
		self.modules.push(ModuleDecl {
			loc,
			own_file,
			scope,
		});
		index
	}

	/// Pushes an import block, its row in `parent`'s table and its own
	/// signature scope, with the same `self`, `package` and `super`
	/// qualifiers as a module.
	fn push_import(
		&mut self,
		parent: Scope,
		file_id: FileId,
		external_name: Spanned<SymbolU32>,
		internal_name: Spanned<SymbolU32>,
		pub_at: Option<TextOffset>,
	) -> ImportIdx {
		let index = ImportIdx::new(u32::try_from(self.imports.len()).unwrap());
		let package_id = self.namespaces.scope(parent).package_id;
		let loc = self.push_decl(
			parent.into(),
			ItemDecl::new(
				DeclKind::Import(index),
				internal_name,
				Visibility::from(pub_at),
			),
		);
		let scope = self.namespaces.push_scope(
			SymbolTable::new(file_id),
			ScopeTable::child(
				ScopeOwner::Import(index),
				loc,
				parent,
				package_id,
			),
		);
		self.imports.push(ImportDecl {
			loc,
			external_name,
			scope,
		});
		index
	}

	/// Binds a child namespace's name in the scope it was declared in, to the
	/// child's own entry. `Err` carries the definition already holding it.
	fn bind_child(
		&mut self,
		parent: Scope,
		name: SymbolU32,
		child: ItemLoc,
		visibility: Visibility,
	) -> Result<(), ItemLoc> {
		self.namespaces.try_insert_binding(
			parent.into(),
			name,
			Binding::definition(child, visibility),
		)
	}
}

impl<'ast, 'ctx> DeclarationsBuilder<'ast, 'ctx> {
	fn scan_export_entry(
		&mut self,
		file_id: FileId,
		namespace: Scope,
		entry: &ast::ExportEntry,
	) {
		let package = self.namespaces.scope(namespace).package_id;
		if package != self.root_package {
			return;
		}
		let external = match entry.alias {
			Some(span) => {
				let Ok(symbol) = self.intern_string(file_id, span) else {
					return;
				};
				Spanned {
					inner: symbol,
					span,
				}
			}
			None => entry.name,
		};
		let reference = SourceSpan::new(file_id, external.span);
		match self.exports.entry(external.inner) {
			std::collections::hash_map::Entry::Occupied(first) => {
				self.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::DuplicateExport.code())
						.with_message(format!(
							"duplicate export name `{}`",
							self.strings.resolve(external.inner).unwrap()
						))
						.with_label(
							reference
								.primary_label()
								.with_message("exported again here"),
						)
						.with_label(
							first
								.get()
								.external_span
								.secondary_label()
								.with_message("first exported here"),
						),
				);
			}
			std::collections::hash_map::Entry::Vacant(slot) => {
				slot.insert(ExportEntrySource {
					namespace,
					name: entry.name,
					external_span: reference,
				});
			}
		}
	}

	/// A file's tree, borrowed for as long as the builder's input.
	fn ast(&self, file_id: FileId) -> &'ast ast::AST {
		&self.asts[file_id.as_usize()]
	}

	pub(super) fn scan_item(
		&mut self,
		file_id: FileId,
		namespace: Scope,
		id: ast::ItemId,
	) {
		let ast = self.ast(file_id);
		let item = &ast.item(id);
		let ast::ItemPrefix {
			attributes: written,
			pub_at,
			..
		} = ast.item_prefix(id);
		let attributes = match AttributeTarget::of_item(item) {
			Some(target) => {
				let mut attributes =
					self.scan_attributes(file_id, target, written);
				if attributes.contains(Attributes::INTRINSIC)
					&& self.namespaces.scope(namespace).package_id
						!= self.namespaces.core_package()
				{
					self.report_intrinsic_outside_core(file_id, written);
					attributes.remove(Attributes::INTRINSIC);
				}
				attributes
			}
			None => Attributes::empty(),
		};
		match item {
			ast::Item::Function { header, .. } => {
				let func_index = FunctionIdx::new(
					u32::try_from(self.functions.len()).unwrap(),
				);
				let loc = self.push_decl(
					Namespace::from(namespace),
					ItemDecl::new(
						DeclKind::Function(func_index),
						header.name,
						Visibility::from(pub_at),
					),
				);
				// A function is a value and, like a struct, its own type: each
				// one is a zero-sized type of its own (`foo<i32>`).
				let binding =
					Binding::definition(loc, Visibility::from(pub_at));
				self.insert_binding(
					Namespace::from(namespace),
					header.name.inner,
					binding,
					header.name.span,
				);

				let params =
					self.scan_free_function_params(file_id, header.params);
				let function_impls = self.synthesize_function_impls(
					file_id,
					namespace,
					header.name.span,
				);
				self.functions.push(FunctionDecl {
					loc,
					func_at: ast.item_span(id).start,
					owner: MemberOwner::Free,
					params,
					function_impls,
					attributes,
				});
				self.ast_nodes.push(AstEntry {
					file_id,
					namespace,
					node: AstNodeRef::Function {
						item: id,
						func_index,
					},
				});
			}
			ast::Item::Global { mut_at, name, .. } => {
				let global_index =
					GlobalIdx::new(u32::try_from(self.globals.len()).unwrap());
				let (
					trait_impl_index,
					value_assoc_type_index,
					mut_trait_impl_index,
				) = self.synthesize_global_impl(
					file_id,
					namespace,
					name.span,
					mut_at.is_some(),
				);
				let loc = self.push_decl(
					Namespace::from(namespace),
					ItemDecl::new(
						DeclKind::Global(global_index),
						*name,
						Visibility::from(pub_at),
					),
				);
				self.globals.push(GlobalDecl {
					loc,
					trait_impl_index,
					value_assoc_type_index,
					mut_trait_impl_index,
				});
				// The name is the global's zero-sized value and its own
				// type, the one `Global` is implemented for.
				let binding =
					Binding::definition(loc, Visibility::from(pub_at));
				self.insert_binding(
					Namespace::from(namespace),
					name.inner,
					binding,
					name.span,
				);
				self.ast_nodes.push(AstEntry {
					file_id,
					namespace,
					node: AstNodeRef::Global {
						global_index,
						item: id,
					},
				});
			}
			ast::Item::Struct { name, fields, .. } => {
				let struct_index =
					StructIdx::new(u32::try_from(self.structs.len()).unwrap());
				let loc = self.push_decl(
					Namespace::from(namespace),
					ItemDecl::new(
						DeclKind::Struct(struct_index),
						*name,
						Visibility::from(pub_at),
					),
				);
				// The name is also the struct's constructor, which is as
				// visible as the struct and every one of its fields; a
				// construction checks the fields.
				let spans = ast.spans(*fields);
				let fields = ast.list(*fields);
				self.insert_binding(
					Namespace::from(namespace),
					name.inner,
					Binding::definition(loc, Visibility::from(pub_at)),
					name.span,
				);

				let fields = self.scan_fields(file_id, fields, spans);

				if self.namespaces.scope(namespace).package_id
					== self.namespaces.core_package
					&& let Some(slot) = self.intrinsics.struct_slot_mut(
						self.strings.resolve(name.inner).unwrap(),
					) {
					*slot = Some(struct_index);
				}
				self.structs.push(StructDecl {
					loc,
					fields,
					order: if attributes.contains(Attributes::FIXED_ORDER) {
						FieldOrder::Fixed
					} else {
						FieldOrder::Optimal
					},
				});
				self.ast_nodes.push(AstEntry {
					file_id,
					namespace,
					node: AstNodeRef::Struct {
						struct_index,
						item: id,
					},
				});
			}
			ast::Item::Enum {
				repr,
				name,
				variants,
				..
			} => {
				let fields = self.scan_fields(
					file_id,
					ast.list(*repr),
					ast.spans(*repr),
				);
				let variants = || ast.ids(*variants).zip(ast.list(*variants));
				let enum_index =
					EnumIdx::new(u32::try_from(self.enums.len()).unwrap());
				let own_namespace = self.namespaces.next_index();
				let loc = self.push_decl(
					Namespace::from(namespace),
					ItemDecl::new(
						DeclKind::Enum(enum_index),
						*name,
						Visibility::from(pub_at),
					),
				);
				self.namespaces.entries.push(NamespaceData {
					symbols: SymbolTable::new(file_id),
					kind: NamespaceKind::Enum {
						owner: enum_index,
						scope: namespace,
					},
				});
				// Each variant's row, in the enum's own table.
				let first_variant =
					ConstIdx::new(u32::try_from(self.constants.len()).unwrap());
				let mut variant_locs = Vec::with_capacity(variants().len());
				for (offset, (_, variant)) in variants().enumerate() {
					let const_index = ConstIdx::new(
						u32::from(first_variant)
							+ u32::try_from(offset).unwrap(),
					);
					variant_locs.push(self.push_decl(
						own_namespace,
						ItemDecl::new(
							DeclKind::EnumVariant(const_index),
							variant.name,
							Visibility::Private,
						),
					));
				}
				// All of the enum's variants in one `extend`, which is what keeps
				// `EnumDecl::variants` contiguous.
				self.constants.extend(variant_locs.iter().map(|&loc| {
					ConstDecl {
						loc,
						owner: MemberOwner::Free,
					}
				}));
				let end_variant =
					ConstIdx::new(u32::try_from(self.constants.len()).unwrap());
				if self.namespaces.scope(namespace).package_id
					== self.namespaces.core_package
					&& self.strings.resolve(name.inner) == Some("Bool")
				{
					self.intrinsics.bool = Some(enum_index);
				}
				self.enums.push(EnumDecl {
					loc,
					namespace: own_namespace,
					variants: first_variant..end_variant,
					fields,
				});
				// In the value tier too, as a struct's name is: `Ordering(n)`
				// is a pattern over its repr, and `Ordering(5)` is reported as
				// a construction, which an enum never allows.
				let binding =
					Binding::definition(loc, Visibility::from(pub_at));
				self.insert_binding(
					Namespace::from(namespace),
					name.inner,
					binding,
					name.span,
				);
				self.ast_nodes.push(AstEntry {
					file_id,
					namespace,
					node: AstNodeRef::Enum {
						enum_index,
						item: id,
					},
				});

				// A variant's written value is read in the scope around the
				// enum, like any constant's initializer.
				for (offset, ((entry, variant), variant_key)) in
					variants().zip(variant_locs).enumerate()
				{
					let const_index = ConstIdx::new(
						u32::from(first_variant)
							+ u32::try_from(offset).unwrap(),
					);
					self.insert_binding(
						own_namespace,
						variant.name.inner,
						Binding::definition(variant_key, Visibility::Public),
						variant.name.span,
					);
					self.ast_nodes.push(AstEntry {
						file_id,
						namespace,
						node: AstNodeRef::EnumVariant {
							const_index,
							enum_index,
							variant: entry,
						},
					});
				}
			}
			ast::Item::PackageType { name, .. } => {
				self.scan_package_param(
					id,
					file_id,
					namespace,
					pub_at,
					*name,
					ast.item_scope(id)
						.and_then(|scope| scope.params)
						.map(|params| params.span),
					PackageParamKind::Type,
				);
			}
			ast::Item::TypeAlias { name, body, .. } => {
				let bodyless = body.is_none();
				let type_alias_index =
					AliasIdx::new(u32::try_from(self.aliases.len()).unwrap());
				let loc = self.push_decl(
					Namespace::from(namespace),
					ItemDecl::new(
						DeclKind::TypeAlias(type_alias_index),
						*name,
						Visibility::from(pub_at),
					),
				);
				self.insert_binding(
					Namespace::from(namespace),
					name.inner,
					Binding::definition(loc, Visibility::from(pub_at)),
					name.span,
				);
				if bodyless
					&& self.namespaces.scope(namespace).package_id
						== self.namespaces.core_package
					&& let Some(name_str) = self.strings.resolve(name.inner)
					&& let Some(slot) = self.intrinsics.type_slot_mut(name_str)
				{
					*slot = Some(type_alias_index);
				}
				self.aliases.push(AliasDecl {
					loc,
					owner: MemberOwner::Free,
				});
				self.ast_nodes.push(AstEntry {
					file_id,
					namespace,
					node: AstNodeRef::TypeAlias {
						item: id,
						type_alias_index,
					},
				});
			}
			ast::Item::Memory { name, .. } => {
				let memory_index =
					MemoryIdx::new(u32::try_from(self.memories.len()).unwrap());
				let (trait_impl_index, size_assoc_type_index) =
					self.synthesize_memory_impl(file_id, namespace, name.span);
				let limits = self.resolve_memory_limits(file_id, written);
				let loc = self.push_decl(
					Namespace::from(namespace),
					ItemDecl::new(
						DeclKind::Memory(memory_index),
						*name,
						Visibility::from(pub_at),
					),
				);
				self.memories.push(MemoryDecl {
					loc,
					trait_impl_index,
					size_assoc_type_index,
					limits,
				});
				let binding =
					Binding::definition(loc, Visibility::from(pub_at));
				self.insert_binding(
					Namespace::from(namespace),
					name.inner,
					binding,
					name.span,
				);
				self.ast_nodes.push(AstEntry {
					file_id,
					namespace,
					node: AstNodeRef::Memory {
						memory_index,
						item: id,
					},
				});
			}
			ast::Item::PackageConst { name, .. } => {
				self.scan_package_param(
					id,
					file_id,
					namespace,
					pub_at,
					*name,
					None,
					PackageParamKind::Const,
				);
			}
			ast::Item::Const { name, .. } => {
				let const_index =
					ConstIdx::new(u32::try_from(self.constants.len()).unwrap());
				let loc = self.push_decl(
					Namespace::from(namespace),
					ItemDecl::new(
						DeclKind::Const(const_index),
						*name,
						Visibility::from(pub_at),
					),
				);
				self.constants.push(ConstDecl {
					loc,
					owner: MemberOwner::Free,
				});
				self.insert_binding(
					Namespace::from(namespace),
					name.inner,
					Binding::definition(loc, Visibility::from(pub_at)),
					name.span,
				);
				self.ast_nodes.push(AstEntry {
					file_id,
					namespace,
					node: AstNodeRef::Constant {
						const_index,
						item: id,
					},
				});
			}
			ast::Item::Module { name, items, .. } => {
				let module =
					self.push_module(namespace, file_id, *name, pub_at);
				if let Err(collision) = self.bind_child(
					namespace,
					name.inner,
					self.modules[usize::from(module)].loc,
					Visibility::from(pub_at),
				) {
					self.diagnostics.push(
						DuplicateDefinitionDiagnostic {
							strings: self.strings,
							name: name.inner,
							definitions: (
								self.definition_span(collision),
								SourceSpan::new(file_id, name.span),
							),
						}
						.report(),
					);
				}

				for id in ast.ids(*items) {
					self.scan_item(
						file_id,
						self.modules[usize::from(module)].scope,
						id,
					);
				}
			}
			// Nothing to do: Phase 1a already created this module's
			// namespace (and its row) directly from vfs's
			// `SourceModule` tree, before any file's items were scanned.
			ast::Item::ModuleDeclaration { .. } => {}
			ast::Item::Trait { name, items, .. } => {
				let trait_index =
					TraitIdx::new(u32::try_from(self.traits.len()).unwrap());
				let loc = self.push_decl(
					Namespace::from(namespace),
					ItemDecl::new(
						DeclKind::Trait(trait_index),
						*name,
						Visibility::from(pub_at),
					),
				);
				self.insert_binding(
					Namespace::from(namespace),
					name.inner,
					Binding::definition(loc, Visibility::from(pub_at)),
					name.span,
				);
				if self.namespaces.scope(namespace).package_id
					== self.namespaces.core_package
					&& let Some(slot) = self.intrinsics.trait_slot_mut(
						self.strings.resolve(name.inner).unwrap(),
					) {
					*slot = Some(trait_index);
				}
				assert!(
					!attributes.contains(Attributes::INTRINSIC)
						|| self.intrinsics.is_compiler_implemented(trait_index),
					"core declares `#[intrinsic]` trait `{}`, which the compiler does not implement",
					self.strings.resolve(name.inner).unwrap(),
				);
				self.ast_nodes.push(AstEntry {
					file_id,
					namespace,
					node: AstNodeRef::Trait {
						trait_index,
						item: id,
					},
				});

				let mut members: Vec<TraitMemberDecl> = Vec::new();
				let mut bindings: FxHashMap<SymbolU32, MemberIdx> =
					FxHashMap::default();
				for (member_id, item) in ast.ids(*items).zip(ast.list(*items)) {
					let Some(target) = AttributeTarget::of_member(item) else {
						self.diagnostics.push(report_not_a_member(
							file_id,
							ast.item_span(member_id),
							MemberHolder::Trait,
						));
						continue;
					};
					let ast::ItemPrefix {
						attributes, pub_at, ..
					} = ast.item_prefix(member_id);
					if let Some(pub_at) = pub_at {
						self.diagnostics.push(
							report_visibility_not_permitted(file_id, pub_at)
								.with_note(
									"trait items always share the visibility \
									 of their trait",
								),
						);
					}
					let member_index =
						MemberIdx::new(u32::try_from(members.len()).unwrap());
					let attributes =
						self.scan_attributes(file_id, target, attributes);
					let (member, key) = match item {
						ast::Item::Function { header, .. } => {
							let params = self.scan_impl_function_params(
								file_id,
								header.params,
							);
							let is_method = self.params.names(params).first()
								== Some(&Some(Keyword::SelfLower.symbol()));
							let function_impls = self
								.synthesize_function_impls(
									file_id,
									namespace,
									header.name.span,
								);
							let function_index = FunctionIdx::new(
								u32::try_from(self.functions.len()).unwrap(),
							);
							let loc = self.push_decl(
								Namespace::from(namespace),
								ItemDecl::new(
									DeclKind::Function(function_index),
									header.name,
									Visibility::Private,
								),
							);
							self.functions.push(FunctionDecl {
								loc,
								func_at: ast.item_span(member_id).start,
								owner: MemberOwner::Trait(trait_index),
								params,
								function_impls,
								attributes,
							});
							self.ast_nodes.push(AstEntry {
								file_id,
								namespace,
								node: AstNodeRef::TraitFunction {
									trait_index,
									item: member_id,
									function_index,
								},
							});
							(
								TraitMemberDecl {
									kind: if is_method {
										MemberKind::Method(function_index)
									} else {
										MemberKind::Function(function_index)
									},
									span: header.name.span,
								},
								header.name.inner,
							)
						}
						ast::Item::Const { name, .. } => {
							let const_index = ConstIdx::new(
								u32::try_from(self.constants.len()).unwrap(),
							);
							let loc = self.push_decl(
								Namespace::from(namespace),
								ItemDecl::new(
									DeclKind::Const(const_index),
									*name,
									Visibility::Private,
								),
							);
							self.constants.push(ConstDecl {
								loc,
								owner: MemberOwner::Trait(trait_index),
							});
							self.ast_nodes.push(AstEntry {
								file_id,
								namespace,
								node: AstNodeRef::TraitConst {
									const_index,
									trait_index,
									item: member_id,
								},
							});
							(
								TraitMemberDecl {
									kind: MemberKind::Constant(const_index),
									span: name.span,
								},
								name.inner,
							)
						}
						ast::Item::TypeAlias { name, .. } => {
							let assoc_type_index = AliasIdx::new(
								u32::try_from(self.aliases.len()).unwrap(),
							);
							let loc = self.push_decl(
								Namespace::from(namespace),
								ItemDecl::new(
									DeclKind::AssocType(assoc_type_index),
									*name,
									Visibility::Private,
								),
							);
							self.aliases.push(AliasDecl {
								loc,
								owner: MemberOwner::Trait(trait_index),
							});
							self.ast_nodes.push(AstEntry {
								file_id,
								namespace,
								node: AstNodeRef::TraitAssocType {
									assoc_type_index,
									trait_index,
									item: member_id,
								},
							});
							(
								TraitMemberDecl {
									kind: MemberKind::AssociatedType(
										assoc_type_index,
									),
									span: name.span,
								},
								name.inner,
							)
						}
						_ => unreachable!(
							"the parser keeps only members in a body"
						),
					};
					if let Some(&collision) = bindings.get(&key) {
						self.diagnostics.push(
							DuplicateDefinitionDiagnostic {
								strings: self.strings,
								name: key,
								definitions: (
									SourceSpan::new(
										file_id,
										members[usize::from(collision)].span,
									),
									SourceSpan::new(file_id, member.span),
								),
							}
							.report(),
						);
					} else {
						bindings.insert(key, member_index);
					}
					members.push(member);
				}

				// A name never interned is no member's.
				let member = |name: &str| {
					let key = self.strings.get(name)?;
					Some(members[usize::from(*bindings.get(&key)?)].kind)
				};
				let declared = |name: &str| match member(name) {
					Some(MemberKind::AssociatedType(assoc)) => Some(assoc),
					_ => None,
				};
				let constant = |name: &str| match member(name) {
					Some(MemberKind::Constant(constant)) => Some(constant),
					_ => None,
				};
				let this = Some(trait_index);
				if self.intrinsics.call == this {
					self.intrinsics.call_args = declared("Args");
					self.intrinsics.call_result = declared("Result");
				} else if self.intrinsics.stack_value == this {
					self.intrinsics.stack_value_repr = declared("Repr");
					self.intrinsics.stack_value_flat = declared("Flat");
					self.intrinsics.stack_value_copy_out = declared("CopyOut");
				} else if self.intrinsics.sized == this {
					self.intrinsics.sized_size = constant("SIZE");
					self.intrinsics.sized_align = constant("ALIGN");
				} else if self.intrinsics.memory == this {
					self.intrinsics.memory_size = declared("Size");
					self.intrinsics.memory_data_end = constant("DATA_END");
					self.intrinsics.memory_self = constant("SELF");
				} else if self.intrinsics.global == this {
					self.intrinsics.global_self = constant("SELF");
				} else if self.intrinsics.function == this {
					self.intrinsics.function_self = constant("SELF");
				} else if self.intrinsics.slice == this {
					self.intrinsics.slice_value = declared("Value");
					self.intrinsics.slice_len = match member("len") {
						Some(
							MemberKind::Function(function)
							| MemberKind::Method(function),
						) => Some(function),
						_ => None,
					};
				} else if self.intrinsics.pointer == this {
					self.intrinsics.pointer_memory = declared("Memory");
					self.intrinsics.pointer_pointee = declared("Pointee");
					self.intrinsics.pointer_metadata = declared("Metadata");
				} else if self.intrinsics.array == this {
					self.intrinsics.array_len = constant("LEN");
				} else if self.intrinsics.vector == this {
					self.intrinsics.vector_lane = declared("Lane");
					self.intrinsics.vector_lanes = declared("Lanes");
					self.intrinsics.vector_lane_count = constant("LANES");
				} else if self.intrinsics.lane == this {
					self.intrinsics.lane_vector = declared("Vector");
				}
				let actual_index = self.push_trait(TraitDecl {
					loc,
					typeset: None,
					bindings,
					members,
					attributes,
				});
				debug_assert_eq!(trait_index, actual_index);
			}
			ast::Item::InherentImpl { target, items, .. } => {
				if let Some(pub_at) = pub_at {
					self.diagnostics.push(
						report_visibility_not_permitted(file_id, pub_at)
							.with_note(
								"an impl's members carry their own visibility",
							),
					);
				}
				let mut members: Vec<InherentMemberDecl> = Vec::new();
				let mut bindings: FxHashMap<SymbolU32, MemberIdx> =
					FxHashMap::default();
				let block_index = InherentImplIdx::new(
					u32::try_from(self.inherent_impls.len()).unwrap(),
				);
				self.ast_nodes.push(AstEntry {
					file_id,
					namespace,
					node: AstNodeRef::InherentImplBlock {
						item: id,
						block_index,
					},
				});
				for (member_id, impl_item) in
					ast.ids(*items).zip(ast.list(*items))
				{
					let Some(target) = AttributeTarget::of_member(impl_item)
					else {
						self.diagnostics.push(report_not_a_member(
							file_id,
							ast.item_span(member_id),
							MemberHolder::Impl,
						));
						continue;
					};
					let member_index =
						MemberIdx::new(u32::try_from(members.len()).unwrap());
					let ast::ItemPrefix {
						attributes, pub_at, ..
					} = ast.item_prefix(member_id);
					let attributes =
						self.scan_attributes(file_id, target, attributes);
					let (member, key, binding) = match impl_item {
						ast::Item::Function { header, .. } => {
							let params = self.scan_impl_function_params(
								file_id,
								header.params,
							);
							let is_method = self.params.names(params).first()
								== Some(&Some(Keyword::SelfLower.symbol()));
							let function_impls = self
								.synthesize_function_impls(
									file_id,
									namespace,
									header.name.span,
								);
							let function_index = FunctionIdx::new(
								u32::try_from(self.functions.len()).unwrap(),
							);
							let loc = self.push_decl(
								Namespace::from(namespace),
								ItemDecl::new(
									DeclKind::Function(function_index),
									header.name,
									Visibility::from(pub_at),
								),
							);
							self.functions.push(FunctionDecl {
								loc,
								func_at: ast.item_span(member_id).start,
								owner: MemberOwner::InherentImpl(block_index),
								params,
								function_impls,
								attributes,
							});
							self.ast_nodes.push(AstEntry {
								file_id,
								namespace,
								node: AstNodeRef::InherentImplFunction {
									item: member_id,
									block_index,
									function_index,
								},
							});
							(
								InherentMemberDecl {
									kind: if is_method {
										MemberKind::Method(function_index)
									} else {
										MemberKind::Function(function_index)
									},
									span: header.name.span,
								},
								header.name.inner,
								member_index,
							)
						}
						ast::Item::Const { name, .. } => {
							let const_index = ConstIdx::new(
								u32::try_from(self.constants.len()).unwrap(),
							);
							let loc = self.push_decl(
								Namespace::from(namespace),
								ItemDecl::new(
									DeclKind::Const(const_index),
									*name,
									Visibility::from(pub_at),
								),
							);
							self.constants.push(ConstDecl {
								loc,
								owner: MemberOwner::InherentImpl(block_index),
							});
							self.ast_nodes.push(AstEntry {
								file_id,
								namespace,
								node: AstNodeRef::InherentImplConst {
									const_index,
									item: member_id,
									block_index,
								},
							});
							(
								InherentMemberDecl {
									kind: MemberKind::Constant(const_index),
									span: name.span,
								},
								name.inner,
								member_index,
							)
						}
						ast::Item::TypeAlias { name, .. } => {
							let alias_index = AliasIdx::new(
								u32::try_from(self.aliases.len()).unwrap(),
							);
							let loc = self.push_decl(
								Namespace::from(namespace),
								ItemDecl::new(
									DeclKind::AssocType(alias_index),
									*name,
									Visibility::from(pub_at),
								),
							);
							self.aliases.push(AliasDecl {
								loc,
								owner: MemberOwner::InherentImpl(block_index),
							});
							self.ast_nodes.push(AstEntry {
								file_id,
								namespace,
								node: AstNodeRef::InherentImplAssocType {
									alias_index,
									item: member_id,
									block_index,
								},
							});
							(
								InherentMemberDecl {
									kind: MemberKind::AssociatedType(
										alias_index,
									),
									span: name.span,
								},
								name.inner,
								member_index,
							)
						}
						_ => unreachable!(
							"the parser keeps only members in a body"
						),
					};
					if let Some(&collision) = bindings.get(&key) {
						self.diagnostics.push(
							DuplicateDefinitionDiagnostic {
								strings: self.strings,
								name: key,
								definitions: (
									SourceSpan::new(
										file_id,
										members[usize::from(collision)].span,
									),
									SourceSpan::new(file_id, member.span),
								),
							}
							.report(),
						);
					} else {
						bindings.insert(key, binding);
					}
					members.push(member);
				}

				let actual_index = self.push_inherent_impl(InherentImplDecl {
					file_id,
					target_span: target.span(ast),
					namespace,
					members,
					bindings,
				});
				debug_assert_eq!(block_index, actual_index);
			}
			ast::Item::Import {
				internal_name,
				external_name,
				entries,
				..
			} => {
				let internal_name = *internal_name;
				let external_name = Spanned {
					inner: self
						.intern_string(file_id, *external_name)
						.unwrap_or(Keyword::Error.symbol()),
					span: *external_name,
				};

				let import = self.push_import(
					namespace,
					file_id,
					external_name,
					internal_name,
					pub_at,
				);
				let own_namespace =
					self.imports[usize::from(import)].scope.into();
				if let Err(collision) = self.bind_child(
					namespace,
					internal_name.inner,
					self.imports[usize::from(import)].loc,
					Visibility::from(pub_at),
				) {
					self.diagnostics.push(
						DuplicateDefinitionDiagnostic {
							strings: self.strings,
							name: internal_name.inner,
							definitions: (
								self.definition_span(collision),
								SourceSpan::new(file_id, internal_name.span),
							),
						}
						.report(),
					);
				}

				// Imported declarations are written inside the block: resolve
				// their signatures (and synthetic impls) in its sibling scope.
				let namespace = self.imports[usize::from(import)].scope;
				for ((entry, item), &item_span) in ast
					.ids(*entries)
					.zip(ast.list(*entries))
					.zip(ast.spans(*entries))
				{
					let (import_block, external_name) = match item {
						ast::ImportEntry::Use { tree, pub_at } => {
							self.scan_use_tree(
								file_id, namespace, *tree, None, *pub_at,
							);
							continue;
						}
						ast::ImportEntry::Declaration {
							pub_at,
							declaration,
							external_name,
						} => {
							if let Some(pub_at) = *pub_at {
								self.diagnostics.push(
									report_visibility_not_permitted(
										file_id, pub_at,
									)
									.with_note(
										"inside an import block, `pub` is \
										 supported on `use` items only",
									),
								);
							}
							(declaration, *external_name)
						}
					};
					match import_block {
						ast::ImportDeclaration::Memory { name, .. } => {
							let memory_index = MemoryIdx::new(
								u32::try_from(self.memories.len()).unwrap(),
							);
							let (trait_impl_index, size_assoc_type_index) =
								self.synthesize_memory_impl(
									file_id, namespace, name.span,
								);
							let loc = self.push_decl(
								own_namespace,
								ItemDecl::new(
									DeclKind::Memory(memory_index),
									*name,
									Visibility::Private,
								),
							);
							self.push_import_entry(
								file_id,
								loc,
								external_name,
								*name,
								item_span,
							);
							self.memories.push(MemoryDecl {
								loc,
								trait_impl_index,
								size_assoc_type_index,
								limits: MemoryLimits::default(),
							});
							let binding =
								Binding::definition(loc, Visibility::Public);
							self.insert_binding(
								own_namespace,
								name.inner,
								binding,
								name.span,
							);
							self.ast_nodes.push(AstEntry {
								file_id,
								namespace,
								node: AstNodeRef::ImportedMemory {
									memory_index,
									import_entry: entry,
								},
							});
						}
						ast::ImportDeclaration::Function {
							func_at,
							header,
							..
						} => {
							let params = self.scan_free_function_params(
								file_id,
								header.params,
							);
							let function_impls = self
								.synthesize_function_impls(
									file_id,
									namespace,
									header.name.span,
								);
							let function_index = FunctionIdx::new(
								u32::try_from(self.functions.len()).unwrap(),
							);
							let loc = self.push_decl(
								Namespace::from(namespace),
								ItemDecl::new(
									DeclKind::Function(function_index),
									header.name,
									Visibility::Private,
								),
							);
							self.functions.push(FunctionDecl {
								loc,
								func_at: *func_at,
								owner: MemberOwner::Free,
								params,
								function_impls,
								attributes: Attributes::empty(),
							});
							self.push_import_entry(
								file_id,
								loc,
								external_name,
								header.name,
								item_span,
							);
							let binding =
								Binding::definition(loc, Visibility::Public);
							self.insert_binding(
								own_namespace,
								header.name.inner,
								binding,
								header.name.span,
							);
							self.ast_nodes.push(AstEntry {
								file_id,
								namespace,
								node: AstNodeRef::ImportedFunction {
									function_index,
									import_index: import,
									import_entry: entry,
								},
							});
						}
						ast::ImportDeclaration::Global {
							mut_at, name, ..
						} => {
							let global_index = GlobalIdx::new(
								u32::try_from(self.globals.len()).unwrap(),
							);
							let (
								trait_impl_index,
								value_assoc_type_index,
								mut_trait_impl_index,
							) = self.synthesize_global_impl(
								file_id,
								namespace,
								name.span,
								mut_at.is_some(),
							);
							let loc = self.push_decl(
								own_namespace,
								ItemDecl::new(
									DeclKind::Global(global_index),
									*name,
									Visibility::Private,
								),
							);
							self.globals.push(GlobalDecl {
								loc,
								trait_impl_index,
								value_assoc_type_index,
								mut_trait_impl_index,
							});
							self.push_import_entry(
								file_id,
								loc,
								external_name,
								*name,
								item_span,
							);
							let binding =
								Binding::definition(loc, Visibility::Public);
							self.insert_binding(
								own_namespace,
								name.inner,
								binding,
								name.span,
							);
							self.ast_nodes.push(AstEntry {
								file_id,
								namespace,
								node: AstNodeRef::ImportedGlobal {
									global_index,
									import_entry: entry,
								},
							});
						}
					}
				}
			}
			ast::Item::Use { tree } => {
				self.scan_use_tree(file_id, namespace, *tree, None, pub_at);
			}
			ast::Item::Export { entry } => {
				if let Some(pub_at) = pub_at {
					self.diagnostics
						.push(report_visibility_not_permitted(file_id, pub_at));
				}
				self.scan_export_entry(file_id, namespace, entry);
			}
			ast::Item::ExportBlock { entries, .. } => {
				if let Some(pub_at) = pub_at {
					self.diagnostics
						.push(report_visibility_not_permitted(file_id, pub_at));
				}
				for entry in ast.list(*entries) {
					self.scan_export_entry(file_id, namespace, entry);
				}
			}
			ast::Item::TypeSet { name, members, .. } => {
				let typeset_index = TypesetIdx::new(
					u32::try_from(self.typesets.len()).unwrap(),
				);
				if self.namespaces.scope(namespace).package_id
					== self.namespaces.core_package
					&& let Some(name_str) = self.strings.resolve(name.inner)
					&& let Some(slot) =
						self.intrinsics.typeset_slot_mut(name_str)
				{
					*slot = Some(typeset_index);
				}
				let loc = self.push_decl(
					Namespace::from(namespace),
					ItemDecl::new(
						DeclKind::TypeSet(typeset_index),
						*name,
						Visibility::from(pub_at),
					),
				);
				self.insert_binding(
					Namespace::from(namespace),
					name.inner,
					Binding::definition(loc, Visibility::from(pub_at)),
					name.span,
				);
				// Its trait is generated: a row of its own, with the typeset's
				// name and visibility and an empty span at the typeset's name.
				let trait_index =
					TraitIdx::new(u32::try_from(self.traits.len()).unwrap());
				let trait_decl = self.push_decl(
					Namespace::from(namespace),
					ItemDecl::new(
						DeclKind::Trait(trait_index),
						Spanned {
							inner: name.inner,
							span: TextSpan::new(
								name.span.start,
								name.span.start,
							),
						},
						Visibility::from(pub_at),
					),
				);
				let actual_index = self.push_trait(TraitDecl {
					loc: trait_decl,
					typeset: Some(typeset_index),
					bindings: FxHashMap::default(),
					members: Vec::new(),
					attributes: Attributes::empty(),
				});
				let member_impls: Box<[TraitImplIdx]> = ast
					.list(*members)
					.iter()
					.map(|member| {
						self.push_trait_impl(TraitImplDecl {
							file_id,
							target_span: member.span(ast),
							namespace,
							members: Vec::new(),
							bindings: FxHashMap::default(),
						})
					})
					.collect();
				debug_assert_eq!(trait_index, actual_index);
				self.typesets.push(TypesetDecl {
					loc,
					trait_index,
					member_impls,
				});
				self.ast_nodes.push(AstEntry {
					file_id,
					namespace,
					node: AstNodeRef::TypeSet {
						typeset_index,
						item: id,
					},
				});
			}
			ast::Item::TraitImpl { target, items, .. } => {
				// A trait impl and its members are reachable exactly where the
				// trait is, so a `pub` on either decides nothing.
				let member_pubs = ast
					.ids(*items)
					.filter_map(|member| ast.item_prefix(member).pub_at);
				for pub_at in pub_at.iter().copied().chain(member_pubs) {
					self.diagnostics.push(
						report_visibility_not_permitted(file_id, pub_at)
							.with_note(
								"a trait impl and its items share the \
								 visibility of the trait they implement",
							),
					);
				}
				let mut members: Vec<TraitMemberDecl> = Vec::new();
				let mut bindings: FxHashMap<SymbolU32, MemberIdx> =
					FxHashMap::default();
				// Reserved before the members, whose synthetic impls (each
				// function's `Call` and `Function`) take slots after it.
				let block_index = self.push_trait_impl(TraitImplDecl {
					file_id,
					target_span: target.span(ast),
					namespace,
					members: Vec::new(),
					bindings: FxHashMap::default(),
				});
				self.ast_nodes.push(AstEntry {
					file_id,
					namespace,
					node: AstNodeRef::TraitImplBlock {
						item: id,
						block_index,
					},
				});
				for (member_id, item) in ast.ids(*items).zip(ast.list(*items)) {
					let Some(target) = AttributeTarget::of_member(item) else {
						self.diagnostics.push(report_not_a_member(
							file_id,
							ast.item_span(member_id),
							MemberHolder::Impl,
						));
						continue;
					};
					let member_index =
						MemberIdx::new(u32::try_from(members.len()).unwrap());
					let attributes = self.scan_attributes(
						file_id,
						target,
						ast.item_prefix(member_id).attributes,
					);
					let (member, key) = match item {
						ast::Item::Function { header, .. } => {
							let params = self.scan_impl_function_params(
								file_id,
								header.params,
							);
							let is_method = self.params.names(params).first()
								== Some(&Some(Keyword::SelfLower.symbol()));
							let function_impls = self
								.synthesize_function_impls(
									file_id,
									namespace,
									header.name.span,
								);
							let function_index = FunctionIdx::new(
								u32::try_from(self.functions.len()).unwrap(),
							);
							let loc = self.push_decl(
								Namespace::from(namespace),
								ItemDecl::new(
									DeclKind::Function(function_index),
									header.name,
									Visibility::Private,
								),
							);
							self.functions.push(FunctionDecl {
								loc,
								func_at: ast.item_span(member_id).start,
								owner: MemberOwner::TraitImpl(block_index),
								params,
								function_impls,
								attributes,
							});
							self.ast_nodes.push(AstEntry {
								file_id,
								namespace,
								node: AstNodeRef::TraitImplFunction {
									item: member_id,
									block_index,
									function_index,
								},
							});
							(
								TraitMemberDecl {
									kind: if is_method {
										MemberKind::Method(function_index)
									} else {
										MemberKind::Function(function_index)
									},
									span: header.name.span,
								},
								header.name.inner,
							)
						}
						ast::Item::Const { name, .. } => {
							let const_index = ConstIdx::new(
								u32::try_from(self.constants.len()).unwrap(),
							);
							let loc = self.push_decl(
								Namespace::from(namespace),
								ItemDecl::new(
									DeclKind::Const(const_index),
									*name,
									Visibility::Private,
								),
							);
							self.constants.push(ConstDecl {
								loc,
								owner: MemberOwner::TraitImpl(block_index),
							});
							self.ast_nodes.push(AstEntry {
								file_id,
								namespace,
								node: AstNodeRef::TraitImplConstant {
									const_index,
									item: member_id,
									block_index,
								},
							});
							(
								TraitMemberDecl {
									kind: MemberKind::Constant(const_index),
									span: name.span,
								},
								name.inner,
							)
						}
						ast::Item::TypeAlias { name, bounds, .. } => {
							// The trait declares what it satisfies; the impl
							// gives only its value.
							if let Some(bounds) = bounds {
								self.diagnostics.push(
									Diagnostic::error()
										.with_code(
											DiagnosticCode::ImplAssocTypeBounds
												.code(),
										)
										.with_message(
											"an impl's associated type cannot \
											 declare bounds",
										)
										.with_label(
											SourceSpan::new(
												file_id,
												ast.bound_span(*bounds),
											)
											.primary_label(),
										)
										.with_note(
											"the trait's declaration states what \
											 it satisfies",
										),
								);
							}
							let assoc_type_index = AliasIdx::new(
								u32::try_from(self.aliases.len()).unwrap(),
							);
							let loc = self.push_decl(
								Namespace::from(namespace),
								ItemDecl::new(
									DeclKind::AssocType(assoc_type_index),
									*name,
									Visibility::Private,
								),
							);
							self.aliases.push(AliasDecl {
								loc,
								owner: MemberOwner::TraitImpl(block_index),
							});
							self.ast_nodes.push(AstEntry {
								file_id,
								namespace,
								node: AstNodeRef::TraitImplAssocType {
									assoc_type_index,
									item: member_id,
									block_index,
								},
							});
							(
								TraitMemberDecl {
									kind: MemberKind::AssociatedType(
										assoc_type_index,
									),
									span: name.span,
								},
								name.inner,
							)
						}
						_ => unreachable!(
							"the parser keeps only members in a body"
						),
					};

					if let Some(&collision) = bindings.get(&key) {
						self.diagnostics.push(
							DuplicateDefinitionDiagnostic {
								strings: self.strings,
								name: key,
								definitions: (
									SourceSpan::new(
										file_id,
										members[usize::from(collision)].span,
									),
									SourceSpan::new(file_id, member.span),
								),
							}
							.report(),
						);
					} else {
						bindings.insert(key, member_index);
					}
					members.push(member);
				}

				self.trait_impls[usize::from(block_index)] = TraitImplDecl {
					file_id,
					target_span: target.span(ast),
					namespace,
					bindings,
					members,
				};
			}
		}
	}

	fn scan_use_tree(
		&mut self,
		file_id: FileId,
		namespace: Scope,
		tree: ast::UseTreeId,
		parent_segment: Option<UsePathIndex>,
		pub_at: Option<TextOffset>,
	) {
		let ast = self.ast(file_id);
		if let ast::UseTree::Package { package, rest, .. } = ast.use_tree(tree)
		{
			let span = ast.use_tree_span(tree);
			self.scan_use_package(
				file_id, namespace, tree, span, package, rest, pub_at,
			);
			return;
		}
		self.scan_use_node(
			file_id,
			namespace,
			Spanned {
				inner: ast.use_tree(tree),
				span: ast.use_tree_span(tree),
			},
			parent_segment,
			pub_at,
		);
	}

	fn scan_use_package(
		&mut self,
		file_id: FileId,
		namespace: Scope,
		tree: ast::UseTreeId,
		span: TextSpan,
		package: TextSpan,
		rest: ast::UsePackageRest,
		pub_at: Option<TextOffset>,
	) {
		let Some((package_name, package_id)) =
			self.resolve_package_key(file_id, namespace, package)
		else {
			return;
		};
		let kind = match package_id {
			Some(package) => PackageInstanceKind::Dependency {
				key: package_name,
				package,
			},
			None => PackageInstanceKind::Unknown { key: package_name },
		};
		match rest {
			ast::UsePackageRest::Alias(alias) => {
				if alias.inner == Keyword::Error.symbol() {
					return;
				}
				let index = PackageInstanceIdx::new(
					u32::try_from(self.namespaces.package_instances.len())
						.unwrap(),
				);
				let visibility = Visibility::from(pub_at);
				let loc = self.push_decl(
					Namespace::from(namespace),
					ItemDecl::new(
						DeclKind::PackageInstance(index),
						alias,
						visibility,
					),
				);
				self.namespaces.package_instances.push(PackageInstanceDecl {
					scope: namespace,
					kind,
				});
				let binding = if package_id.is_some() {
					Binding::definition(loc, visibility)
				} else {
					Binding::poisoned(visibility)
				};
				self.insert_binding(
					Namespace::from(namespace),
					alias.inner,
					binding,
					alias.span,
				);
				self.ast_nodes.push(AstEntry {
					file_id,
					namespace,
					node: AstNodeRef::PackageInstance {
						instance: index,
						tree,
					},
				});
			}
			ast::UsePackageRest::Path(_)
			| ast::UsePackageRest::Group { .. }
			| ast::UsePackageRest::Glob => {
				let index = PackageInstanceIdx::new(
					u32::try_from(self.namespaces.package_instances.len())
						.unwrap(),
				);
				self.namespaces.package_instances.push(PackageInstanceDecl {
					scope: namespace,
					kind,
				});
				self.ast_nodes.push(AstEntry {
					file_id,
					namespace,
					node: AstNodeRef::PackageInstance {
						instance: index,
						tree,
					},
				});
				let pkg_path = self.push_use_path(UsePathSegment::Package {
					instance: index,
					name: package_name.inner,
					span: package,
				});
				match rest {
					ast::UsePackageRest::Path(child) => {
						self.scan_use_tree(
							file_id,
							namespace,
							child,
							Some(pkg_path),
							pub_at,
						);
					}
					ast::UsePackageRest::Group { branches, .. } => {
						for branch in self.ast(file_id).spanned(branches) {
							self.scan_use_node(
								file_id,
								namespace,
								branch,
								Some(pkg_path),
								pub_at,
							);
						}
					}
					ast::UsePackageRest::Glob => {
						let item_index = self.push_use_item(UseItemDecl {
							kind: UseItemKind::Glob {
								path: pkg_path,
								span,
							},
							namespace,
							pub_at,
						});
						self.pending_glob_targets
							.entry(namespace)
							.or_default()
							.push(item_index);
					}
					ast::UsePackageRest::Alias(_) => unreachable!(),
				}
			}
		}
	}

	fn scan_use_node(
		&mut self,
		file_id: FileId,
		namespace: Scope,
		tree: Spanned<ast::UseTree>,
		parent_segment: Option<UsePathIndex>,
		pub_at: Option<TextOffset>,
	) {
		match &tree.inner {
			ast::UseTree::Name { segment, alias } => {
				let local_name = (*alias).unwrap_or(*segment).inner;
				let item_index = self.push_use_item(UseItemDecl {
					kind: UseItemKind::Name {
						name: *segment,
						alias: *alias,
						prefix: parent_segment,
					},
					namespace,
					pub_at,
				});
				self.pending_named_imports
					.entry((namespace, local_name))
					.or_default()
					.push(item_index);
			}
			ast::UseTree::Glob { segment } => {
				let path = self.push_use_path(UsePathSegment::Name {
					segment: *segment,
					parent: parent_segment,
				});
				let item_index = self.push_use_item(UseItemDecl {
					kind: UseItemKind::Glob {
						path,
						span: tree.span,
					},
					namespace,
					pub_at,
				});
				self.pending_glob_targets
					.entry(namespace)
					.or_default()
					.push(item_index);
			}
			ast::UseTree::Path { segment, rest } => {
				let path = self.push_use_path(UsePathSegment::Name {
					segment: *segment,
					parent: parent_segment,
				});
				self.scan_use_tree(
					file_id,
					namespace,
					*rest,
					Some(path),
					pub_at,
				);
			}
			ast::UseTree::Group {
				segment, branches, ..
			} => {
				let path = self.push_use_path(UsePathSegment::Name {
					segment: *segment,
					parent: parent_segment,
				});
				for branch in self.ast(file_id).spanned(*branches) {
					self.scan_use_node(
						file_id,
						namespace,
						branch,
						Some(path),
						pub_at,
					);
				}
			}
			ast::UseTree::Package { .. } => {
				unreachable!("package(...) only appears at the root of a use")
			}
		}
	}

	/// Collects parameters for free definitions, declarations, and imports.
	/// Reports duplicate names, rejects `self`, and preserves every slot.
	fn scan_free_function_params(
		&mut self,
		file_id: FileId,
		params: ast::List<ast::FunctionParam>,
	) -> ParamRange {
		let range = self.scan_param_names(file_id, params);
		for (at, &name) in self.params.names(range).iter().enumerate() {
			if name == Some(Keyword::SelfLower.symbol()) {
				let span = self.params.name_span(range, at);
				self.diagnostics
					.push(report_self_param_position(file_id, span));
			}
		}
		range
	}

	/// Validates a trait/impl function's parameter list: every name unique,
	/// `self` (if present) only as the very first parameter. Whether `self`
	/// is actually present — i.e. whether this member is
	/// `MemberKind::Method` or `MemberKind::Function` — is for the caller
	/// to read straight off the first name against
	/// `Keyword::SelfLower.symbol()`, same constant-time check this uses;
	/// nothing here needs to hand that fact back out.
	fn scan_impl_function_params(
		&mut self,
		file_id: FileId,
		params: ast::List<ast::FunctionParam>,
	) -> ParamRange {
		let range = self.scan_param_names(file_id, params);
		for (at, &name) in self.params.names(range).iter().enumerate().skip(1) {
			if name == Some(Keyword::SelfLower.symbol()) {
				let span = self.params.name_span(range, at);
				self.diagnostics
					.push(report_self_param_position(file_id, span));
			}
		}
		range
	}

	/// Each parameter's name, `None` for one the parser reported missing, as
	/// one run of `params`, reporting a name bound twice. Missing names never
	/// clash.
	fn scan_param_names(
		&mut self,
		file_id: FileId,
		params: ast::List<ast::FunctionParam>,
	) -> ParamRange {
		let ast = self.ast(file_id);
		let start = u32::try_from(self.params.names.len()).unwrap();
		for (param, &span) in ast.list(params).iter().zip(ast.spans(params)) {
			let name =
				(!param.binding.is_missing()).then_some(param.binding.name);
			if let Some(name) = name {
				let before = ParamRange {
					start,
					len: u32::try_from(self.params.names.len()).unwrap()
						- start,
				};
				if let Some(first) = self
					.params
					.names(before)
					.iter()
					.position(|&first| first == Some(name.inner))
				{
					let first = Spanned {
						inner: name.inner,
						span: self.params.name_span(before, first),
					};
					self.diagnostics.push(report_duplicate_parameter(
						self.strings,
						file_id,
						name,
						first,
					));
				}
			}
			self.params.names.push(name.map(|name| name.inner));
			self.params.name_spans.push(
				name.map_or(TextSpan::new(span.start, span.start), |name| {
					name.span
				}),
			);
			self.params
				.modes
				.push(BindingMode::from_ast(param.binding.borrow()));
		}
		ParamRange {
			start,
			len: u32::try_from(params.len()).unwrap(),
		}
	}
}

fn report_duplicate_struct_field(
	strings: &StringInterner,
	file_id: FileId,
	name: Spanned<SymbolU32>,
	first: Spanned<SymbolU32>,
) -> Diagnostic<FileId> {
	let name_str = strings.resolve(name.inner).unwrap();
	Diagnostic::error()
		.with_code(DiagnosticCode::DuplicateStructField.code())
		.with_message(format!("field `{name_str}` is already declared"))
		.with_label(
			SourceSpan::new(file_id, name.span)
				.primary_label()
				.with_message("already declared"),
		)
		.with_label(
			SourceSpan::new(file_id, first.span)
				.secondary_label()
				.with_message(format!("`{name_str}` first declared here")),
		)
}

pub(super) fn report_duplicate_parameter(
	strings: &StringInterner,
	file_id: FileId,
	name: Spanned<SymbolU32>,
	first: Spanned<SymbolU32>,
) -> Diagnostic<FileId> {
	let name_str = strings.resolve(name.inner).unwrap();
	Diagnostic::error()
		.with_code(DiagnosticCode::DuplicateParameter.code())
		.with_message(format!(
			"identifier `{name_str}` is bound more than once in this parameter list"
		))
		.with_label(
			SourceSpan::new(file_id, name.span)
				.primary_label()
				.with_message("used as parameter more than once"),
		)
		.with_label(
			SourceSpan::new(file_id, first.span)
				.secondary_label()
				.with_message(format!(
					"first use of `{name_str}` as a parameter"
				)),
		)
}

/// A `pub` where visibility decides nothing: on an impl, an export, a
/// trait impl's member or a host import declaration.
/// What holds members: a body whose items are only functions, constants and
/// associated types.
#[derive(Clone, Copy)]
enum MemberHolder {
	Trait,
	Impl,
}

/// An item written in a trait's or an impl's body that neither holds.
fn report_not_a_member(
	file_id: FileId,
	span: TextSpan,
	holder: MemberHolder,
) -> Diagnostic<FileId> {
	let owner = match holder {
		MemberHolder::Trait => "a trait",
		MemberHolder::Impl => "an impl",
	};
	Diagnostic::error()
		.with_code(DiagnosticCode::InvalidItem.code())
		.with_message(format!("this item cannot be declared in {owner}"))
		.with_label(SourceSpan::new(file_id, span).primary_label())
		.with_note(format!("{owner} holds functions, constants and types"))
}

fn report_visibility_not_permitted(
	file_id: FileId,
	pub_at: TextOffset,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::VisibilityNotPermitted.code())
		.with_message("visibility qualifiers are not permitted here")
		.with_label(
			SourceSpan::new(file_id, Keyword::Pub.span_at(pub_at))
				.primary_label()
				.with_message("remove the qualifier"),
		)
}

fn report_self_param_position(
	file_id: FileId,
	span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::SelfParamPosition.code())
		.with_message(
			"`self` parameter is only allowed as the first parameter of an associated function",
		)
		.with_label(SourceSpan::new(file_id, span).primary_label())
}

fn report_unknown_attribute(
	file_id: FileId,
	name: Spanned<SymbolU32>,
	text: &str,
) -> Diagnostic<FileId> {
	Diagnostic::warning()
		.with_code(DiagnosticCode::UnknownAttribute.code())
		.with_message(format!("unknown attribute `{text}`"))
		.with_label(
			SourceSpan::new(file_id, name.span)
				.primary_label()
				.with_message("ignored"),
		)
}

fn report_misplaced_attribute(
	file_id: FileId,
	span: TextSpan,
	attribute: KnownAttribute,
	target: AttributeTarget,
) -> Diagnostic<FileId> {
	let name = attribute.name();
	let mut note = format!("`#[{name}]` applies only to ");
	for (at, applies) in attribute.targets().iter().enumerate() {
		if at > 0 {
			note.push_str(" or ");
		}
		note.push_str(applies.description());
	}
	Diagnostic::error()
		.with_code(DiagnosticCode::MisplacedAttribute.code())
		.with_message(format!(
			"`#[{name}]` cannot be written on {}",
			target.description()
		))
		.with_label(SourceSpan::new(file_id, span).primary_label())
		.with_note(note)
}

fn report_malformed_attribute(
	file_id: FileId,
	span: TextSpan,
	attribute: KnownAttribute,
) -> Diagnostic<FileId> {
	let name = attribute.name();
	let (message, form) = if attribute.takes_arguments() {
		(
			format!("`#[{name}]` takes arguments"),
			format!("#[{name}({{ .. }})]"),
		)
	} else {
		(
			format!("`#[{name}]` takes no arguments"),
			format!("#[{name}]"),
		)
	};
	Diagnostic::error()
		.with_code(DiagnosticCode::MalformedAttribute.code())
		.with_message(message)
		.with_label(SourceSpan::new(file_id, span).primary_label())
		.with_note(format!("write it as `{form}`"))
}

fn report_duplicate_attribute(
	file_id: FileId,
	span: TextSpan,
	first: TextSpan,
	attribute: KnownAttribute,
) -> Diagnostic<FileId> {
	Diagnostic::warning()
		.with_code(DiagnosticCode::DuplicateAttribute.code())
		.with_message(format!("`#[{}]` is written twice", attribute.name()))
		.with_label(
			SourceSpan::new(file_id, span)
				.primary_label()
				.with_message("redundant"),
		)
		.with_label(
			SourceSpan::new(file_id, first)
				.secondary_label()
				.with_message("first written here"),
		)
}

fn report_self_field(file_id: FileId, span: TextSpan) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::ReservedIdentifier.code())
		.with_message("a field cannot be named `self`")
		.with_label(SourceSpan::new(file_id, span).primary_label())
}

#[cfg(test)]
mod tests {
	use std::collections::HashMap;

	use indoc::indoc;

	use super::super::paths::{PathResolver, PathTarget};
	use super::*;
	use crate::testing::DiagnosticView;
	use crate::vfs;

	#[test]
	fn package_members_of_different_kinds_clash_across_modules() {
		let case = TestCase::new(indoc! {"
			mod first { pub package type Shared; }
			mod second { package const Shared: i32; }
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::DuplicateDefinition]);
	}

	#[test]
	fn crate_contract_rejects_duplicate_keys_in_different_modules() {
		let case = TestCase::new(indoc! {"
			mod first { package type Shared; }
			mod second { package type Shared; }
		"});
		let duplicates: Vec<_> = case
			.diagnostics
			.iter()
			.filter(|diagnostic| {
				diagnostic.code.as_deref()
					== Some(DiagnosticCode::DuplicateDefinition.code())
			})
			.collect();
		assert_eq!(duplicates.len(), 1);
		assert_eq!(duplicates[0].labels.len(), 2);
		assert_eq!(
			case.decls.package_param_lists[case.decls.root_package.as_usize()]
				.len(),
			1
		);
	}

	/// The parser keeps a `pub` wherever one is written; checking rejects it
	/// where visibility decides nothing, and keeps reading the item.
	#[test]
	fn pub_is_rejected_where_it_decides_nothing() {
		let case = TestCase::new(indoc! {r#"
			trait Widget {
				pub const SIZE: u32;
				pub type Assoc;
				pub func render(self: Self);
			}
			struct Button();
			pub impl Button: Widget {
				pub const SIZE: u32 = 1;
				pub type Assoc = u32;
				pub func render(self: Self) {}
			}
			pub impl Button {
				pub func area(self: Self) -> u32 { 1 }
			}
			import "host" as host { pub func send(); func next(); }
			func run() {}
			pub export { run }
			pub export run as "go";
		"#});
		case.diagnostics().assert_codes(&[
			// The trait's members.
			DiagnosticCode::VisibilityNotPermitted,
			DiagnosticCode::VisibilityNotPermitted,
			DiagnosticCode::VisibilityNotPermitted,
			// The trait impl and its members; the inherent impl, whose
			// member keeps its `pub`.
			DiagnosticCode::VisibilityNotPermitted,
			DiagnosticCode::VisibilityNotPermitted,
			DiagnosticCode::VisibilityNotPermitted,
			DiagnosticCode::VisibilityNotPermitted,
			DiagnosticCode::VisibilityNotPermitted,
			// The host import declaration and both exports.
			DiagnosticCode::VisibilityNotPermitted,
			DiagnosticCode::VisibilityNotPermitted,
			DiagnosticCode::VisibilityNotPermitted,
		]);
		assert_eq!(case.decls.traits.last().unwrap().members.len(), 3);
	}

	#[test]
	fn package_type_rejects_generic_params() {
		let case = TestCase::new("package type Ptr<M>;");
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::PackageTypeGenericParams]);
	}

	#[test]
	fn package_params_rejected_in_core() {
		let case = TestCase::new_core(indoc! {"
			package type Word;
			package const LIMIT: u32;
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::PackageParamInCore,
			DiagnosticCode::PackageParamInCore,
		]);
		assert!(
			case.decls.package_param_lists
				[case.decls.namespaces.core_package().as_usize()]
			.is_empty()
		);
	}

	struct TestCase {
		graph: vfs::CompilationUnit,
		strings: StringInterner,
		decls: Declarations,
		diagnostics: Vec<Diagnostic<FileId>>,
		/// What Phase 1 recorded: imports and package instances' keys.
		resolutions: NameResolutions,
	}

	/// The written trait impl declaring `member`, among the synthetic impls
	/// every function brings.
	fn written_trait_impl<'a>(
		case: &'a TestCase,
		member: &str,
	) -> &'a TraitImplDecl {
		let key = case.strings.get(member).unwrap();
		case.decls
			.trait_impls
			.iter()
			.find(|owner| owner.bindings.contains_key(&key))
			.expect("a written trait impl declares the member")
	}

	#[must_use]
	struct ResolutionResult<'a> {
		case: &'a TestCase,
		target: PathTarget,
		diagnostics: Vec<Diagnostic<FileId>>,
	}

	impl ResolutionResult<'_> {
		fn target(&self) -> PathTarget {
			self.target
		}

		fn diagnostics(&self) -> DiagnosticView<'_> {
			DiagnosticView::new(
				"resolution",
				&self.diagnostics,
				&self.case.graph.files,
			)
		}

		/// The namespace the resolved definition leads into.
		fn expect_namespace(&self) -> Namespace {
			self.expect_success();
			let PathTarget::Accessible(key) = self.target else {
				unreachable!("`expect_success` found an accessible definition")
			};
			self.case
				.decls
				.entered_by(key)
				.expect("expected a namespace")
		}

		fn expect_success(&self) -> DeclKind {
			self.diagnostics().assert_none();
			let PathTarget::Accessible(key) = self.target else {
				panic!(
					"expected an accessible definition, got {:?}",
					self.target
				);
			};
			key.symbol_kind(&self.case.decls)
		}
	}

	impl TestCase {
		fn from_graph(
			graph: vfs::CompilationUnit,
			mut strings: StringInterner,
		) -> Self {
			let parser_diagnostics = graph.collect_parser_diagnostics();
			DiagnosticView::new("parse", &parser_diagnostics, &graph.files)
				.assert_no_errors();
			let linker_diagnostics = graph.collect_linker_diagnostics();
			DiagnosticView::new("link", &linker_diagnostics, &graph.files)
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
			// Only Phase 1 (this file) is under test here — `ast_nodes` is
			// Phase 2's input, and dropping it now is what lets `decls` (and
			// `graph`, moved below) outlive this constructor with no
			// lingering borrow between them.
			drop(ast_nodes);

			TestCase {
				graph,
				strings,
				decls,
				diagnostics,
				resolutions,
			}
		}

		fn new(source: &str) -> Self {
			let mut strings = Keyword::create_interner();
			let mut builder = vfs::CompilationUnitBuilder::new(&mut strings);
			builder.load_core();
			let root_id = builder
				.load_package(
					vfs::AbsolutePath::new("/main.wx"),
					&vfs::VirtualFileSource::from_relative(HashMap::from([(
						"main.wx".to_string(),
						source.to_string(),
					)])),
				)
				.unwrap();
			Self::from_graph(builder.build(root_id), strings)
		}

		fn new_workspace(
			entry_path: vfs::AbsolutePath,
			workspace: HashMap<vfs::AbsolutePath, String>,
		) -> Self {
			let mut strings = Keyword::create_interner();
			let mut builder = vfs::CompilationUnitBuilder::new(&mut strings);
			builder.load_core();
			let root_id = builder
				.load_package(
					entry_path,
					&vfs::VirtualFileSource::new(workspace),
				)
				.unwrap();
			Self::from_graph(builder.build(root_id), strings)
		}

		/// A `"type": "core"` root — no embedded core loaded, so `source`
		/// is the *entire* package graph, and `core_package == root_package`.
		/// For tests that need to control every `#[intrinsic]` declaration
		/// themselves rather than asserting against the real, separately
		/// evolving `core/main.wx`.
		fn new_core(source: &str) -> Self {
			let mut strings = Keyword::create_interner();
			let workspace = vfs::VirtualFileSource::new(HashMap::from([
				(
					vfs::AbsolutePath::new("/core/wx.json"),
					r#"{ "type": "core", "entry": "main.wx" }"#.to_string(),
				),
				(vfs::AbsolutePath::new("/core/main.wx"), source.to_string()),
			]));
			let graph = vfs::open_manifest(
				vfs::AbsolutePath::new("/core"),
				&workspace,
				&mut strings,
			)
			.unwrap();
			Self::from_graph(graph, strings)
		}

		fn root_namespace(&self) -> Scope {
			self.decls.namespaces.package_scope(self.decls.root_package)
		}

		fn diagnostics(&self) -> DiagnosticView<'_> {
			DiagnosticView::new("prescan", &self.diagnostics, &self.graph.files)
		}

		/// String queries use synthetic spans. Use `resolve_segments` with
		/// source path segments when asserting diagnostic locations.
		fn resolve(&mut self, path: &str) -> ResolutionResult<'_> {
			self.resolve_from(self.root_namespace(), path)
		}

		fn resolve_from(
			&mut self,
			namespace: Scope,
			path: &str,
		) -> ResolutionResult<'_> {
			let file_id = self.decls.namespaces.file_id(namespace.into());
			let segments: Box<[ast::PathSegment]> = path
				.split("::")
				.map(|segment| {
					ast::PathSegment::new(Spanned {
						inner: self.strings.get_or_intern(segment),
						span: TextSpan::empty_at(TextOffset::ZERO),
					})
				})
				.collect();
			self.resolve_segments(file_id, namespace, &segments)
		}

		fn resolve_segments(
			&self,
			file_id: FileId,
			namespace: Scope,
			segments: &[ast::PathSegment],
		) -> ResolutionResult<'_> {
			let mut diagnostics = Vec::new();
			let mut resolutions = NameResolutions::default();
			let target = PathResolver::new(
				&mut diagnostics,
				&mut resolutions,
				&self.strings,
				&self.decls,
				&[],
			)
			.resolve_path(file_id, namespace, segments);
			ResolutionResult {
				case: self,
				target,
				diagnostics,
			}
		}

		fn namespace(&mut self, path: &str) -> Namespace {
			self.resolve(path).expect_namespace()
		}

		fn scope(&mut self, path: &str) -> Scope {
			let namespace = self.namespace(path);
			self.decls
				.namespaces
				.as_scope(namespace)
				.expect("expected a scope")
		}
	}

	#[test]
	fn resolution_diagnostics_are_kept_separate_from_other_queries_and_prescan()
	{
		let mut case = TestCase::new("func f(x: i32, x: i32) {}");
		case.diagnostics()
			.assert_error(DiagnosticCode::DuplicateParameter);

		let missing = case.resolve("missing");
		missing
			.diagnostics()
			.assert_error(DiagnosticCode::UndeclaredIdentifier);
		assert!(matches!(missing.target(), PathTarget::Error));

		assert!(matches!(
			case.resolve("f").expect_success(),
			DeclKind::Function(_)
		));
		assert_eq!(case.diagnostics().all().len(), 1);
	}

	#[test]
	fn resolution_preserves_privacy_diagnostics_and_source_spans_with_a_recovered_target()
	 {
		let case = TestCase::new(indoc! {"
			mod outer {
				mod hidden { pub struct Visible(); }
			}
			type Alias = outer::hidden::Visible;
		"});
		case.diagnostics().assert_none();
		let package = &case.graph.packages[case.decls.root_package.as_usize()];
		let module = &package.modules[package.root.as_usize()];
		let tree = case.graph.ast(module.file_id);
		let ast::Item::TypeAlias {
			body: Some(body), ..
		} = tree.list(tree.root).last().unwrap()
		else {
			panic!("expected an alias");
		};
		let ast::TypeExpression::Path(segments) = tree.ty(*body) else {
			panic!("expected a type path");
		};
		let segments = tree.list(segments);
		let result = case.resolve_segments(
			module.file_id,
			case.root_namespace(),
			segments,
		);
		result.diagnostics().assert_error_with(
			DiagnosticCode::PrivateItem,
			|diagnostic| {
				assert_eq!(diagnostic.labels[0].file_id, module.file_id);
				assert_eq!(
					diagnostic.labels[0].range,
					std::ops::Range::from(segments[1].ident.span)
				);
			},
		);
		let PathTarget::Accessible(key) = result.target() else {
			panic!("expected the public terminal definition to be recovered");
		};
		assert!(matches!(key.symbol_kind(&case.decls), DeclKind::Struct(_)));
	}

	#[test]
	#[should_panic(expected = "expected no resolution diagnostics")]
	fn resolution_success_rejects_privacy_errors_even_with_an_accessible_target()
	 {
		let mut case =
			TestCase::new("mod outer { mod hidden { pub struct Visible(); } }");
		case.resolve("outer::hidden::Visible").expect_success();
	}

	#[test]
	fn core_primitive_slots_reference_the_matching_aliases() {
		let case = TestCase::new_core(indoc! {"
			type u8;
			type i8;
			type u16;
			type i16;
			type u32;
			type i32;
			type u64;
			type i64;
			type f32;
			type f64;
			type funcref;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"});
		case.diagnostics().assert_none();

		let intrinsics = &case.decls.intrinsics;
		for (slot, expected_name) in [
			(intrinsics.u8, "u8"),
			(intrinsics.i8, "i8"),
			(intrinsics.u16, "u16"),
			(intrinsics.i16, "i16"),
			(intrinsics.u32, "u32"),
			(intrinsics.i32, "i32"),
			(intrinsics.u64, "u64"),
			(intrinsics.i64, "i64"),
			(intrinsics.f32, "f32"),
			(intrinsics.f64, "f64"),
			(intrinsics.funcref, "funcref"),
		] {
			let index = slot.unwrap_or_else(|| {
				panic!("missing intrinsic `{expected_name}`")
			});
			let name = case.decls.name(index).inner;
			assert_eq!(case.strings.resolve(name), Some(expected_name));
		}
		let bool = intrinsics.bool.expect("`Bool` is recorded");
		let name = case.decls.name(bool).inner;
		assert_eq!(case.strings.resolve(name), Some("Bool"));
		let char = intrinsics.char.expect("`Char` is recorded");
		let name = case.decls.name(char).inner;
		assert_eq!(case.strings.resolve(name), Some("Char"));
	}

	#[test]
	fn core_operator_slots_reference_the_matching_traits() {
		let case = TestCase::new_core(indoc! {"
			trait Add {}
			trait Sub {}
			trait Mul {}
			trait Div {}
			trait Rem {}
			trait Neg {}
			trait BitAnd {}
			trait BitOr {}
			trait BitXor {}
			trait Shl {}
			trait Shr {}
			trait BitNot {}
			trait Not {}
			trait PartialEq {}
			trait PartialOrd {}
			trait Eq {}
			trait Copy {}
		"});
		case.diagnostics().assert_none();

		let intrinsics = &case.decls.intrinsics;
		for (slot, expected_name) in [
			(intrinsics.add, "Add"),
			(intrinsics.sub, "Sub"),
			(intrinsics.mul, "Mul"),
			(intrinsics.div, "Div"),
			(intrinsics.rem, "Rem"),
			(intrinsics.neg, "Neg"),
			(intrinsics.bitand, "BitAnd"),
			(intrinsics.bitor, "BitOr"),
			(intrinsics.bitxor, "BitXor"),
			(intrinsics.shl, "Shl"),
			(intrinsics.shr, "Shr"),
			(intrinsics.bitnot, "BitNot"),
			(intrinsics.not, "Not"),
			(intrinsics.partial_eq, "PartialEq"),
			(intrinsics.partial_ord, "PartialOrd"),
			(intrinsics.eq, "Eq"),
			(intrinsics.copy, "Copy"),
		] {
			let index = slot.unwrap_or_else(|| {
				panic!("missing intrinsic `{expected_name}`")
			});
			let name = case.decls.name(index).inner;
			assert_eq!(case.strings.resolve(name), Some(expected_name));
		}
	}

	#[test]
	fn core_integer_typeset_is_recorded() {
		let case = TestCase::new_core(indoc! {"
			type u8;
			typeset Integer { u8 }
		"});
		case.diagnostics().assert_none();
		let integer = case
			.decls
			.intrinsics
			.integer
			.expect("`Integer` is recorded");
		let name = case.decls.name(integer).inner;
		assert_eq!(case.strings.resolve(name), Some("Integer"));
	}

	#[test]
	fn core_missing_an_intrinsic_leaves_its_slot_empty() {
		let case = TestCase::new_core(indoc! {"
			type u8;
		"});
		case.diagnostics().assert_none();
		assert!(case.decls.intrinsics.u8.is_some());
		assert!(case.decls.intrinsics.char.is_none());
		assert!(case.decls.intrinsics.add.is_none());
		assert!(case.decls.intrinsics.eq.is_none());
		assert!(case.decls.intrinsics.integer.is_none());
	}

	#[test]
	fn reserved_name_outside_core_is_not_recorded_as_intrinsic() {
		let case = TestCase::new(indoc! {"
			type u8;
		"});
		case.diagnostics().assert_none();

		// The real core's own `u8` must still be the one on record — the
		// same-named declaration in the binary package must not clobber it,
		// and (since it isn't in the core package) must not be recorded
		// as an intrinsic at all.
		let root_namespace = case.root_namespace();
		let core_namespace =
			case.decls.namespaces.package_scope(case.graph.core_package);
		assert_ne!(
			root_namespace, core_namespace,
			"the binary package must not be the core package"
		);
		let u8_index =
			case.decls.intrinsics.u8.expect("u8 should still resolve");
		assert_eq!(
			case.decls
				.scope(case.decls.aliases[usize::from(u8_index)].loc),
			core_namespace,
			"u8 must still point into the core package, not the binary one"
		);
	}

	#[test]
	fn type_and_trait_intrinsics_cannot_clobber_each_other() {
		// A type alias and a trait sharing a reserved name must land in
		// distinct slots — `type_slot_mut`/`trait_slot_mut` are separate
		// lookups specifically so this can't happen.
		let case = TestCase::new_core(indoc! {"
			type Add;
			trait u8 { func f(self: Self) -> Self; }
		"});
		case.diagnostics().assert_none();
		assert!(
			case.decls.intrinsics.add.is_none(),
			"a type alias named `Add` must not populate the trait slot"
		);
		assert!(
			case.decls.intrinsics.u8.is_none(),
			"a trait named `u8` must not populate the type slot"
		);
	}

	#[test]
	fn memory_identity_is_registered_without_resolving_bounds() {
		let mut case = TestCase::new(indoc! {r#"
			memory heap: UnknownSize;
			import "env" as host {
				memory shared: UnknownSize;
				func log(value: UnknownType);
				global counter: UnknownType;
			}
			use host::shared as shared_alias;
		"#});
		case.diagnostics().assert_no_errors();

		// Imported declarations are written in their block's own scope.
		let root = case.root_namespace();
		let imported = case.decls.imports[0].scope;
		let mut indices = Vec::new();
		for (path, name, namespace) in
			[("heap", "heap", root), ("host::shared", "shared", imported)]
		{
			let kind = case.resolve(path).expect_success();
			assert_eq!(kind, case.resolve(path).expect_success());
			let DeclKind::Memory(index) = kind else {
				panic!("expected `{path}` to be a memory");
			};
			let memory = &case.decls.memories[usize::from(index)];
			assert_eq!(
				case.strings.resolve(case.decls.item(memory.loc).name.inner),
				Some(name)
			);
			assert_eq!(case.decls.scope(memory.loc), namespace);
			assert_eq!(
				case.decls.file_id(memory.loc),
				case.decls.namespaces.file_id(root.into())
			);
			indices.push(index);
		}
		assert_ne!(indices[0], indices[1]);
		assert_eq!(
			case.resolve("shared_alias").expect_success(),
			DeclKind::Memory(indices[1]),
		);
		let DeclKind::Function(index) =
			case.resolve("host::log").expect_success()
		else {
			panic!("expected an imported function");
		};
		let function = &case.decls.functions[usize::from(index)];
		assert_eq!(case.decls.scope(function.loc), imported);
		assert_eq!(
			case.strings
				.resolve(case.decls.item(function.loc).name.inner),
			Some("log")
		);
		assert!(matches!(
			case.resolve("host::counter").expect_success(),
			DeclKind::Global(_),
		));
	}

	/// A module does not bind its own name inside itself (`self` names it),
	/// so an item there may share the module's name, as `math::sin::sin`.
	#[test]
	fn a_module_item_may_share_the_modules_name() {
		let mut case = TestCase::new(indoc! {r#"
			mod sin { pub func sin() {} pub struct cos(); }
			mod cos { pub struct cos(); }
		"#});
		case.diagnostics().assert_none();
		assert!(matches!(
			case.resolve("sin::sin").expect_success(),
			DeclKind::Function(_),
		));
		assert!(matches!(
			case.resolve("cos::cos").expect_success(),
			DeclKind::Struct(_),
		));
	}

	#[test]
	fn an_import_block_has_the_same_scope_qualifiers_as_a_module() {
		let mut case = TestCase::new(indoc! {r#"
			import "env" as host { func log(); }
		"#});
		case.diagnostics().assert_none();
		assert!(matches!(
			case.resolve("host::log").expect_success(),
			DeclKind::Function(_),
		));
		let host = case.resolve("host").expect_success();
		assert_eq!(case.resolve("host::mod").expect_success(), host);
		let root = DeclKind::PackageInstance(
			case.decls.namespaces.self_instance(case.decls.root_package),
		);
		assert_eq!(case.resolve("host::package").expect_success(), root);
		// `super` is private to the block: from outside it is no path.
		assert!(matches!(
			case.resolve("host::super").target,
			PathTarget::Inaccessible(_)
		));
		case.resolve("host::host")
			.diagnostics()
			.assert_error(DiagnosticCode::UndeclaredIdentifier);
	}

	/// Each host import records the entry it is written in and the field it
	/// is imported as: the string written before it, or else its own name, at
	/// the name's span. A string that does not decode keeps its span, so the
	/// field is still the one written.
	#[test]
	fn a_host_import_records_its_entry_and_field() {
		let source = indoc! {r#"
			import "env" as host {
				func log(value: i32);
				"Tick": func tick();
				"b\q": global depth: i32;
			}
		"#};
		let mut case = TestCase::new(source);
		let at = |text: &str| {
			let start = u32::try_from(source.find(text).unwrap()).unwrap();
			TextSpan::from(start..start + u32::try_from(text.len()).unwrap())
		};
		let mut entry = |path: &str| {
			let loc = case.resolve(path).target().loc().unwrap();
			let entry = case.decls.import_entry(loc).unwrap();
			let field = case.strings.resolve(entry.field.inner).unwrap();
			(field.to_owned(), entry.field.span, entry.span.start)
		};
		assert_eq!(
			entry("host::log"),
			("log".to_owned(), at("log"), at("func log").start),
		);
		assert_eq!(
			entry("host::tick"),
			("Tick".to_owned(), at(r#""Tick""#), at(r#""Tick""#).start),
		);
		assert_eq!(
			entry("host::depth"),
			("depth".to_owned(), at(r#""b\q""#), at(r#""b\q""#).start),
		);
	}

	#[test]
	fn namespace_arena_indexes_all_owner_kinds_and_preserves_lexical_scopes() {
		let case = TestCase::new(indoc! {r#"
			mod outer {
				enum Kind(value: u32) { First = 1 }
				import "env" as host { func external(); }
				mod nested {}
			}
			mod sibling {}
		"#});
		case.diagnostics().assert_none();
		let decls = &case.decls;
		let namespaces = &decls.namespaces;
		for (index, namespace) in namespaces.indices().enumerate() {
			assert_eq!(usize::from(namespace), index);
			let loc = match namespaces.owner(namespace) {
				NamespaceOwner::Package(id) => {
					let scope = namespaces.package_scope(id);
					assert_eq!(NamespaceIdx::from(scope), namespace);
					namespaces.scope(scope).declaration
				}
				NamespaceOwner::Module(id) => {
					let module = &decls.modules[usize::from(id)];
					assert_eq!(NamespaceIdx::from(module.scope), namespace);
					module.loc
				}
				NamespaceOwner::Import(id) => {
					let import = &decls.imports[usize::from(id)];
					assert_eq!(NamespaceIdx::from(import.scope), namespace);
					import.loc
				}
				NamespaceOwner::Enum(id) => {
					let enumeration = &decls.enums[usize::from(id)];
					assert_eq!(enumeration.namespace, namespace);
					assert!(namespaces.as_scope(namespace).is_none());
					assert_eq!(
						namespaces.lexical_scope(namespace),
						decls.scope(enumeration.loc),
					);
					enumeration.loc
				}
			};
			assert_eq!(decls.entered_by(loc), Some(namespace));
			if let Some(scope) = namespaces.as_scope(namespace) {
				assert_eq!(namespaces.scope(scope).declaration, loc);
				assert_eq!(namespaces.lexical_scope(namespace), scope);
			}
		}
		assert_eq!(
			namespaces.scopes().count() + decls.enums.len(),
			namespaces.indices().count(),
		);
	}

	/// A module and an import block are declared where their names are
	/// written: a row in the table of the scope around them, which `self`
	/// inside them and `super` inside their children name too.
	#[test]
	fn a_module_and_an_import_block_are_rows_where_their_names_are_written() {
		let source = indoc! {r#"
			mod geo {
				import "env" as host { func log(); }
			}
		"#};
		let mut case = TestCase::new(source);
		case.diagnostics().assert_none();
		let mut key = |path| case.resolve(path).target().loc().unwrap();
		let (geo, host) = (key("geo"), key("geo::host"));
		assert_eq!(key("geo::mod"), geo);
		assert_eq!(key("geo::host::mod"), host);
		assert_eq!(key("geo::host::super"), geo);
		let root = case.decls.root_package;
		assert_eq!(
			geo.namespace,
			case.decls.namespaces.package_scope(root).into()
		);
		let DeclKind::Module(module) = case.decls.namespaces.kind(geo) else {
			panic!("`geo` is a module");
		};
		assert_eq!(
			host.namespace,
			case.decls.modules[usize::from(module)].scope.into()
		);
		for (key, name) in [(geo, "geo"), (host, "host")] {
			let span = key.source_span(&case.decls.namespaces).span;
			assert_eq!(span.extract_str(source), name);
		}
	}

	/// Every declaration is a row, and its arena entry points back at it:
	/// the row's kind leads back to the entry, and every row but a package's
	/// own entry is exactly one entry's. Run over the user's package and core,
	/// which between them declare every kind (and core every generated one).
	/// The rows hold what is written: members, generated declarations and
	/// import entries are rows of the scope they are written in, a generated
	/// one's name span is empty, and the visibility is whether `pub` is
	/// written.
	#[test]
	fn every_declaration_is_a_row_its_arena_entry_points_at() {
		let source = indoc! {r#"
			pub struct Point(x: u32, y: u32);
			enum Color(value: u8) { Red = 0, Green }
			pub trait Shape {
				type Unit;
				const SIDES: u32;
				func area(self: Self) -> u32;
			}
			impl Point: Shape {
				type Unit = u32;
				const SIDES: u32 = 0;
				func area(self: Self) -> u32 { 0 }
			}
			impl Point {
				pub func origin() -> Point { Point(0, 0) }
				const ZERO: u32 = 0;
			}
			typeset Small: StackValue { u8, u16 }
			type Alias = u32;
			memory heap: u32;
			pub global mut counter: u32 = 0;
			const LIMIT: u32 = 4;
			func run() {}
			pub mod geo {
				import "env" as host {
					"Log": func log(value: u32);
					global base: u32;
					memory mem: u32;
				}
			}
		"#};
		let case = TestCase::new(source);
		case.diagnostics().assert_no_errors();
		let decls = &case.decls;
		let namespaces = &decls.namespaces;
		let mut rows = 0;
		let mut check = |decl: ItemLoc, kind: DeclKind| {
			assert_eq!(namespaces.kind(decl), kind);
			rows += 1;
		};
		for (index, decl) in decls.structs.iter().enumerate() {
			let kind = DeclKind::Struct(StructIdx::new(index as u32));
			check(decl.loc, kind);
		}
		for (index, decl) in decls.enums.iter().enumerate() {
			let kind = DeclKind::Enum(EnumIdx::new(index as u32));
			check(decl.loc, kind);
		}
		let variants: Vec<ConstIdx> = decls
			.enums
			.iter()
			.flat_map(|decl| {
				(u32::from(decl.variants.start)..u32::from(decl.variants.end))
					.map(ConstIdx::new)
			})
			.collect();
		for (index, decl) in decls.constants.iter().enumerate() {
			let index = ConstIdx::new(index as u32);
			let kind = if variants.contains(&index) {
				DeclKind::EnumVariant(index)
			} else {
				DeclKind::Const(index)
			};
			check(decl.loc, kind);
		}
		for (index, decl) in decls.traits.iter().enumerate() {
			let kind = DeclKind::Trait(TraitIdx::new(index as u32));
			// A typeset's trait has the typeset's name, written nowhere.
			if decl.typeset.is_some() {
				let name = namespaces.item(decl.loc).name;
				assert_eq!(name.span.start, name.span.end);
			}
			check(decl.loc, kind);
		}
		for (index, decl) in decls.typesets.iter().enumerate() {
			let kind = DeclKind::TypeSet(TypesetIdx::new(index as u32));
			check(decl.loc, kind);
		}
		for (index, decl) in decls.aliases.iter().enumerate() {
			let index = AliasIdx::new(index as u32);
			let kind = match decl.owner {
				MemberOwner::Free => DeclKind::TypeAlias(index),
				_ => DeclKind::AssocType(index),
			};
			check(decl.loc, kind);
		}
		for (index, decl) in decls.functions.iter().enumerate() {
			let kind = DeclKind::Function(FunctionIdx::new(index as u32));
			check(decl.loc, kind);
		}
		for (index, decl) in decls.memories.iter().enumerate() {
			let kind = DeclKind::Memory(MemoryIdx::new(index as u32));
			check(decl.loc, kind);
		}
		for (index, decl) in decls.globals.iter().enumerate() {
			let kind = DeclKind::Global(GlobalIdx::new(index as u32));
			check(decl.loc, kind);
		}
		for (index, decl) in decls.modules.iter().enumerate() {
			let kind = DeclKind::Module(ModuleIdx::new(index as u32));
			check(decl.loc, kind);
		}
		for (index, decl) in decls.imports.iter().enumerate() {
			let kind = DeclKind::Import(ImportIdx::new(index as u32));
			check(decl.loc, kind);
		}
		for loc in namespaces.keys() {
			if let DeclKind::PackageInstance(_) = namespaces.kind(loc) {
				rows += 1;
			}
		}
		assert_eq!(namespaces.keys().count(), rows);
		for package in &namespaces.packages {
			let own = ItemLoc::new((*package).into(), DeclIdx::SELF);
			let row = namespaces.item(own);
			assert_eq!(
				row.kind,
				DeclKind::PackageInstance(
					namespaces
						.self_instance(namespaces.scope(*package).package_id)
				)
			);
			assert_eq!(row.name.inner, Keyword::Package.symbol());
			assert_eq!(row.name.span, TextSpan::empty_at(TextOffset::ZERO));
		}
		// The user's members, generated rows and import entries are rows of
		// the scope they are written in, under their own names.
		let root = decls.namespaces.package_scope(decls.root_package).into();
		let names_in = |namespace: Namespace| -> Vec<(&str, bool, Visibility)> {
			namespaces
				.symbols(namespace)
				.items
				.iter()
				.map(|row| {
					(
						case.strings.resolve(row.name.inner).unwrap(),
						row.name.span.start == row.name.span.end,
						row.visibility,
					)
				})
				.collect()
		};
		let root_rows = names_in(root);
		for (written, visibility) in [
			("Point", Visibility::Public),
			("Color", Visibility::Private),
			("Shape", Visibility::Public),
			("area", Visibility::Private),
			("SIDES", Visibility::Private),
			("Unit", Visibility::Private),
			("origin", Visibility::Public),
			("ZERO", Visibility::Private),
			("counter", Visibility::Public),
			("geo", Visibility::Public),
		] {
			assert!(
				root_rows.contains(&(written, false, visibility)),
				"{written}"
			);
		}
		// A typeset's trait is generated, with the typeset's visibility.
		for generated in ["Small", "Args", "Result", "Size", "Value"] {
			assert!(
				root_rows.contains(&(generated, true, Visibility::Private)),
				"{generated}"
			);
		}
		let DeclKind::Import(import) = namespaces
			.kind(case.decls.imports.last().expect("`host` is an import").loc)
		else {
			unreachable!()
		};
		let host_rows =
			names_in(decls.imports[usize::from(import)].scope.into());
		for written in ["log", "base", "mem"] {
			assert!(
				host_rows.contains(&(written, false, Visibility::Private)),
				"{written}"
			);
		}
	}

	/// An import block is a namespace like an enum is: `use` can reach its
	/// declarations by name, by glob, or through a re-export, and all three
	/// name the same function.
	#[test]
	fn an_import_blocks_declarations_can_be_brought_in_by_use() {
		let block = r#"import "console" as console { func log(x: i32); }"#;
		for imports in [
			"use console::log;",
			"use console::*;",
			"mod m { pub use super::console::log; } use m::log;",
		] {
			let mut case = TestCase::new(&format!("{block} {imports}"));
			case.diagnostics().assert_none();
			let original = case.resolve("console::log").expect_success();
			assert!(matches!(original, DeclKind::Function(_)), "{imports}");
			assert_eq!(
				case.resolve("log").expect_success(),
				original,
				"{imports}"
			);
		}
	}

	#[test]
	fn member_identities_and_function_kinds_are_preserved_without_resolving_types()
	 {
		let mut case = TestCase::new_core(indoc! {"
			const VALUE: Unknown = missing;
			trait Api {
				func make() -> Unknown;
				func get(self: Self, value: Unknown) -> Unknown;
				const VALUE: Unknown;
				type Item: Unknown;
			}
			struct Host();
			impl Host {
				func make() -> Unknown { missing }
				func get(self: Self, value: Unknown) -> Unknown { missing }
				const VALUE: Unknown = missing;
			}
			impl Host: Api {
				func make() -> Unknown { missing }
				func get(self: Self, value: Unknown) -> Unknown { missing }
				const VALUE: Unknown = missing;
				type Item = Unknown;
			}
		"});
		case.diagnostics().assert_no_errors();

		let DeclKind::Const(free_constant) =
			case.resolve("VALUE").expect_success()
		else {
			panic!("expected a free constant");
		};
		let mut ids =
			std::collections::HashSet::from([free_constant.loc(&case.decls)]);
		let members = case.decls.traits[0]
			.members
			.iter()
			.map(|member| member.kind)
			.chain(
				case.decls.inherent_impls[0]
					.members
					.iter()
					.map(|member| member.kind),
			)
			.chain(
				written_trait_impl(&case, "make")
					.members
					.iter()
					.map(|member| member.kind),
			);
		for kind in members {
			assert!(
				ids.insert(kind.loc(&case.decls)),
				"members must have distinct identities"
			);
			let (name, expected) = match kind {
				MemberKind::Function(index) => (case.decls.name(index), "make"),
				MemberKind::Method(index) => (case.decls.name(index), "get"),
				MemberKind::Constant(index) => {
					(case.decls.name(index), "VALUE")
				}
				MemberKind::AssociatedType(index) => {
					(case.decls.name(index), "Item")
				}
			};
			assert_eq!(case.strings.resolve(name.inner), Some(expected));
		}
		assert_eq!(ids.len(), 12);
		for decl in &case.decls.constants {
			assert_eq!(case.decls.scope(decl.loc), case.root_namespace());
		}
		for decl in case
			.decls
			.aliases
			.iter()
			.filter(|decl| !matches!(decl.owner, MemberOwner::Free))
		{
			assert_eq!(case.decls.scope(decl.loc), case.root_namespace());
		}
	}

	#[test]
	fn a_type_and_a_value_cannot_share_a_name() {
		for source in [
			"trait Item {} const Item: i32 = 1;",
			"struct P(x: i32); type Item = P; const Item: i32 = 1;",
			"mod Item {} const Item: i32 = 1;",
			"typeset Item { i32 } const Item: i32 = 1;",
		] {
			TestCase::new(source)
				.diagnostics()
				.assert_codes(&[DiagnosticCode::DuplicateDefinition]);
		}
	}

	#[test]
	fn a_name_of_another_kind_is_what_lookup_finds() {
		// The constant is the nearest `u8`; the type in the prelude is not
		// looked up past it, and the path walk returns the constant directly.
		let mut case = TestCase::new("const u8: i32 = 1;");
		case.diagnostics().assert_none();
		assert!(matches!(
			case.resolve("u8").expect_success(),
			DeclKind::Const(_)
		));
	}

	#[test]
	fn a_function_name_is_also_its_type() {
		// A function is its own zero-sized type, and any other declaration of
		// its name is a duplicate definition.
		let mut case = TestCase::new("func f() {}");
		case.diagnostics().assert_none();
		assert!(matches!(
			case.resolve("f").expect_success(),
			DeclKind::Function(_)
		));
		for source in [
			"trait Item {} func Item() {}",
			"func Item() {} const Item: i32 = 1;",
			"func f() {} func f() {}",
		] {
			TestCase::new(source)
				.diagnostics()
				.assert_codes(&[DiagnosticCode::DuplicateDefinition]);
		}
	}

	#[test]
	fn trait_and_impl_members_share_one_namespace() {
		// Any two members with the same name in a trait, trait impl, or
		// inherent impl are a duplicate definition, regardless of kind.
		for source in [
			"trait T { type X; func X(); }",
			"trait T { type X; const X: i32; }",
			"trait T {} struct S(); impl S: T { type X = (); func X() {} }",
			"trait T {} struct S(); impl S: T { type X = (); const X: i32 = 1; }",
			"struct S(); impl S { type X = (); const X: i32 = 1; }",
		] {
			TestCase::new_core(source)
				.diagnostics()
				.assert_codes(&[DiagnosticCode::DuplicateDefinition]);
		}
		let case = TestCase::new_core("struct S(); impl S { func f() {} }");
		case.diagnostics().assert_none();
		let symbol = case.strings.get("f").unwrap();
		let owner = &case.decls.inherent_impls[0];
		assert!(owner.bindings.contains_key(&symbol));
	}

	#[test]
	fn a_struct_name_is_also_its_constructor() {
		// A struct is constructed by calling its name, and a function cannot
		// share it. (The constructor is accessible where every field is, so
		// the field is `pub`.)
		let mut case = TestCase::new("struct Item(pub x: i32);");
		case.diagnostics().assert_none();
		assert!(matches!(
			case.resolve("Item").expect_success(),
			DeclKind::Struct(_)
		));
		let case = TestCase::new("struct Item(); func Item() {}");
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::DuplicateDefinition]);
	}

	#[test]
	fn duplicate_function_keeps_the_original_binding_and_continues_collection()
	{
		let source = "func f(original: i32) {} func f(replacement: i32) {} func after() {}";
		let mut case = TestCase::new(source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::DuplicateDefinition]);
		let file_id =
			case.decls.namespaces.file_id(case.root_namespace().into());
		case.diagnostics().assert_error_with(
			DiagnosticCode::DuplicateDefinition,
			|diagnostic| {
				let first = source.find("f(").unwrap();
				let second = source.rfind("f(").unwrap();
				assert_eq!(diagnostic.labels[0].file_id, file_id);
				assert_eq!(diagnostic.labels[0].range, second..second + 1);
				assert_eq!(diagnostic.labels[1].file_id, file_id);
				assert_eq!(diagnostic.labels[1].range, first..first + 1);
			},
		);
		let DeclKind::Function(index) = case.resolve("f").expect_success()
		else {
			panic!("expected a function");
		};
		assert_eq!(
			case.strings.resolve(
				case.decls
					.params
					.name(case.decls.functions[usize::from(index)].params, 0)
					.unwrap()
			),
			Some("original")
		);
		assert!(matches!(
			case.resolve("after").expect_success(),
			DeclKind::Function(_)
		));
	}

	#[test]
	fn duplicate_module_labels_declarations_in_source_order_and_keeps_the_file_module()
	 {
		// File modules are registered before inline modules, independently of source order.
		let source = "mod clash { pub func inline_only() {} } mod clash; func after() {}";
		let mut case = TestCase::new_workspace(
			vfs::AbsolutePath::new("/main.wx"),
			HashMap::from([
				(vfs::AbsolutePath::new("/main.wx"), source.to_string()),
				(
					vfs::AbsolutePath::new("/clash.wx"),
					"pub func file_only() {}".to_string(),
				),
			]),
		);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::DuplicateDefinition]);
		let file_id =
			case.decls.namespaces.file_id(case.root_namespace().into());
		case.diagnostics().assert_error_with(
			DiagnosticCode::DuplicateDefinition,
			|diagnostic| {
				let first = source.find("clash").unwrap();
				let second = source.rfind("clash").unwrap();
				assert_eq!(diagnostic.labels[0].file_id, file_id);
				assert_eq!(diagnostic.labels[0].range, second..second + 5);
				assert_eq!(diagnostic.labels[1].file_id, file_id);
				assert_eq!(diagnostic.labels[1].range, first..first + 5);
			},
		);
		assert!(matches!(
			case.resolve("clash::file_only").expect_success(),
			DeclKind::Function(_)
		));
		assert!(matches!(
			case.resolve("after").expect_success(),
			DeclKind::Function(_)
		));
	}

	#[test]
	fn duplicate_enum_variant_keeps_the_original_binding_and_later_variants() {
		let source = "enum E { Same, Same, After }";
		let mut case = TestCase::new(source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::DuplicateDefinition]);
		let result = case.resolve("E::Same");
		let DeclKind::EnumVariant(same) = result.expect_success() else {
			panic!("`E::Same` is an enum variant");
		};
		let key = result.target().loc().unwrap();
		let first = source.find("Same").unwrap();
		assert_eq!(
			std::ops::Range::from(key.source_span(&case.decls.namespaces).span),
			first..first + 4
		);
		let DeclKind::EnumVariant(after) =
			case.resolve("E::After").expect_success()
		else {
			panic!("`E::After` is an enum variant");
		};
		// The duplicate keeps its slot, so the enum's run of constants
		// matches the written list.
		let DeclKind::Enum(enum_index) = case.resolve("E").expect_success()
		else {
			panic!("`E` is an enum");
		};
		let run = &case.decls.enums[usize::from(enum_index)].variants;
		assert_eq!(
			(u32::from(run.start), u32::from(run.end)),
			(u32::from(same), u32::from(same) + 3)
		);
		assert_eq!(u32::from(after), u32::from(same) + 2);
		let names: Vec<_> = (u32::from(run.start)..u32::from(run.end))
			.map(|index| {
				let name = case.decls.name(ConstIdx::new(index)).inner;
				case.strings.resolve(name).unwrap()
			})
			.collect();
		assert_eq!(names, ["Same", "Same", "After"]);
	}

	#[test]
	fn duplicate_members_keep_the_original_binding_and_later_members() {
		for source in [
			"trait T { func f(original: i32); func f(replacement: i32); func after(); }",
			"struct S(); impl S { func f(original: i32) {} func f(replacement: i32) {} func after() {} }",
			"trait T {} struct S(); impl S: T { func f(original: i32) {} func f(replacement: i32) {} func after() {} }",
		] {
			let case = TestCase::new_core(source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::DuplicateDefinition]);
			let f = case.strings.get("f").unwrap();
			let after = case.strings.get("after").unwrap();
			let (original, later) =
				if let Some(owner) = case.decls.inherent_impls.first() {
					(
						owner.members[usize::from(owner.bindings[&f])].kind,
						owner.members[usize::from(owner.bindings[&after])].kind,
					)
				} else if let Some(owner) = case
					.decls
					.trait_impls
					.iter()
					.find(|owner| owner.bindings.contains_key(&after))
				{
					(
						owner.members[usize::from(owner.bindings[&f])].kind,
						owner.members[usize::from(owner.bindings[&after])].kind,
					)
				} else {
					let owner = &case.decls.traits[0];
					(
						owner.members[usize::from(owner.bindings[&f])].kind,
						owner.members[usize::from(owner.bindings[&after])].kind,
					)
				};
			let MemberKind::Function(index) = original else {
				panic!("expected an associated function");
			};
			assert_eq!(
				case.strings.resolve(
					case.decls
						.params
						.name(
							case.decls.functions[usize::from(index)].params,
							0
						)
						.unwrap()
				),
				Some("original")
			);
			let MemberKind::Function(index) = later else {
				panic!("expected a later associated function");
			};
			assert_eq!(
				case.strings.resolve(case.decls.name(index).inner),
				Some("after")
			);
		}
	}

	#[test]
	fn a_struct_is_bound_once_as_visible_as_it_is_declared() {
		let mut case = TestCase::new(indoc! {"
			pub struct Point(pub a: i32, b: i32);
		"});
		case.diagnostics().assert_none();

		let point_symbol = case.strings.get_or_intern("Point");
		let root_namespace = case.root_namespace();
		// Its constructor is private, as the field `b` is; a construction
		// checks the fields, so the binding is the struct's.
		let binding = case
			.decls
			.namespaces
			.direct_lookup(root_namespace.into(), point_symbol)
			.expect("`Point` should be bound");
		assert!(matches!(binding.target, BindingTarget::Accessible(_)));
		assert_eq!(binding.visibility, Visibility::Public);
	}

	#[test]
	fn duplicate_record_field_is_reported_but_keeps_its_own_slot() {
		let mut case = TestCase::new(indoc! {"
			struct Point( x: i32, x: i32 );
		"});

		assert_eq!(case.diagnostics.len(), 1, "{:?}", case.diagnostics);
		assert_eq!(
			case.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::DuplicateStructField.code())
		);

		// `Point` isn't necessarily `decls.structs[0]` — the real core
		// (loaded by `TestCase::new`) declares its own structs (`Layout`,
		// `RawPtr`), so look it up by name rather than assuming an index.
		let DeclKind::Struct(point_struct_index) =
			case.resolve("Point").expect_success()
		else {
			panic!("expected `Point` to be a struct")
		};
		let struct_decl = &case.decls.structs[usize::from(point_struct_index)];

		let names = case.decls.fields.names(struct_decl.fields);
		// Both occurrences keep a real field slot — duplicate name isn't
		// dropped, only unreachable by name — so a later field's index
		// still matches its declaration position.
		assert_eq!(names.len(), 2);
		let name = names[0].unwrap();
		assert_eq!(names[1].unwrap(), name);
		// `lookup` only ever points at the first occurrence.
		assert_eq!(
			case.decls.fields.lookup(struct_decl.fields, name),
			Some(FieldIdx::new(0))
		);
	}

	#[test]
	fn duplicate_function_parameter_is_reported_but_keeps_its_own_slot() {
		for (source, path) in [
			("func f(x: i32, x: i32) {}", "f"),
			("func f(x: i32, x: i32);", "f"),
			(
				r#"import "env" as host { func f(x: i32, x: i32); }"#,
				"host::f",
			),
		] {
			let mut case = TestCase::new(source);
			case.diagnostics()
				.assert_error(DiagnosticCode::DuplicateParameter);

			// Duplicate names still keep their positional slots.
			let DeclKind::Function(index) = case.resolve(path).expect_success()
			else {
				panic!("expected `{path}` to be a function");
			};
			let range = case.decls.functions[usize::from(index)].params;
			let params = case.decls.params.names(range);
			assert_eq!(params.len(), 2);
			assert_eq!(params[0].unwrap(), params[1].unwrap());
			let span = |at| case.decls.params.name_span(range, at);
			let labels = &case.diagnostics[0].labels;
			assert_eq!(labels[0].range, std::ops::Range::from(span(1)));
			assert_eq!(labels[1].range, std::ops::Range::from(span(0)));
		}
	}

	#[test]
	fn self_in_a_free_function_is_rejected() {
		for source in [
			"func f(self: Self) {}",
			"func f(self: Self);",
			r#"import "env" as host { func f(self: Self); }"#,
			r#"import "env" as host { func f(x: i32, self: Self); }"#,
		] {
			let case = TestCase::new(source);
			case.diagnostics()
				.assert_error(DiagnosticCode::SelfParamPosition);
		}
	}

	#[test]
	fn a_field_cannot_be_named_self() {
		let case = TestCase::new("struct S(self: i32);");
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ReservedIdentifier]);
	}

	#[test]
	fn duplicate_associated_function_parameters_keep_their_slots() {
		for source in [
			"trait T { func f(x: i32, x: i32, tail: i32); }",
			"struct S(); impl S { func f(x: i32, x: i32, tail: i32) {} }",
			"trait T {} struct S(); impl S: T { func f(x: i32, x: i32, tail: i32) {} }",
		] {
			let case = TestCase::new_core(source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::DuplicateParameter]);
			let function = &case.decls.functions[0];
			let names: Vec<_> = case
				.decls
				.params
				.names(function.params)
				.iter()
				.map(|param| case.strings.resolve(param.unwrap()).unwrap())
				.collect();
			assert_eq!(names, ["x", "x", "tail"]);
			case.diagnostics().assert_error_with(
				DiagnosticCode::DuplicateParameter,
				|diagnostic| {
					let first = source.find("x:").unwrap();
					let second = source.rfind("x:").unwrap();
					assert_eq!(diagnostic.labels[0].range, second..second + 1);
					assert_eq!(diagnostic.labels[1].range, first..first + 1);
				},
			);
		}
	}

	#[test]
	fn self_not_first_in_an_associated_function_is_rejected() {
		for source in [
			"trait T { func f(x: i32, self: Self); }",
			"struct S(); impl S { func f(x: i32, self: Self) {} }",
			"trait T {} struct S(); impl S: T { func f(x: i32, self: Self) {} }",
		] {
			let case = TestCase::new_core(source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::SelfParamPosition]);
			case.diagnostics().assert_error_with(
				DiagnosticCode::SelfParamPosition,
				|diagnostic| {
					let start = source.find("self").unwrap();
					assert_eq!(diagnostic.labels[0].range, start..start + 4);
				},
			);
		}
	}

	#[test]
	fn repeated_self_reports_both_duplicate_name_and_invalid_position() {
		let source = "trait T { func f(self: Self, self: Self); }";
		let case = TestCase::new_core(source);
		case.diagnostics().assert_codes(&[
			DiagnosticCode::DuplicateParameter,
			DiagnosticCode::SelfParamPosition,
		]);
		let params = &case.decls.functions[0].params;
		assert_eq!(params.len(), 2);
		let first = source.find("self").unwrap();
		let second = source.rfind("self").unwrap();
		case.diagnostics().assert_error_with(
			DiagnosticCode::DuplicateParameter,
			|diagnostic| {
				assert_eq!(diagnostic.labels[0].range, second..second + 4);
				assert_eq!(diagnostic.labels[1].range, first..first + 4);
			},
		);
		case.diagnostics().assert_error_with(
			DiagnosticCode::SelfParamPosition,
			|diagnostic| {
				assert_eq!(diagnostic.labels[0].range, second..second + 4);
			},
		);
	}

	#[test]
	fn receiver_presence_classifies_trait_and_impl_functions() {
		let case = TestCase::new_core(indoc! {"
			trait T {
				func method(self: Self, x: i32);
				func associated(x: i32);
			}
			struct S();
			impl S {
				func method(self: Self, x: i32) {}
				func associated(x: i32) {}
			}
			impl S: T {
				func method(self: Self, x: i32) {}
				func associated(x: i32) {}
			}
		"});
		case.diagnostics().assert_none();
		let members = case.decls.traits[0]
			.members
			.iter()
			.map(|member| member.kind)
			.chain(
				case.decls.inherent_impls[0]
					.members
					.iter()
					.map(|member| member.kind),
			)
			.chain(
				written_trait_impl(&case, "method")
					.members
					.iter()
					.map(|member| member.kind),
			);
		for kind in members {
			let (index, expected_name) = match kind {
				MemberKind::Method(index) => (index, "method"),
				MemberKind::Function(index) => (index, "associated"),
				_ => panic!("expected a function member"),
			};
			assert_eq!(
				case.strings.resolve(case.decls.name(index).inner),
				Some(expected_name)
			);
		}
	}

	#[test]
	fn module_declared_in_another_file_gets_a_namespace() {
		let mut case = TestCase::new_workspace(
			vfs::AbsolutePath::new("/main.wx"),
			HashMap::from([
				(vfs::AbsolutePath::new("/main.wx"), "mod math;".to_string()),
				(
					vfs::AbsolutePath::new("/math.wx"),
					"pub func add() -> i32 { 1 }".to_string(),
				),
			]),
		);
		case.diagnostics().assert_none();

		assert!(matches!(
			case.resolve("math::add").expect_success(),
			DeclKind::Function(_)
		));
	}

	#[test]
	fn direct_lookup_never_falls_back_to_a_glob() {
		// `direct_lookup` is a plain `HashMap` read with no notion of globs
		// at all — `lookup`'s indirect half is what chases those. Checking
		// this directly, rather than only through the bindings a `use`
		// installs, pins down that boundary explicitly.
		let mut case = TestCase::new(indoc! {"
			mod a {
				pub func helper() -> i32 { 1 }
			}
			use a::*;
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let helper = case.strings.get_or_intern("helper");

		assert!(matches!(
			case.decls.namespaces.lookup(
				&case.decls.use_items,
				root,
				root.into(),
				helper,
			),
			BindingLookup::Found { .. }
		));
		assert!(
			case.decls
				.namespaces
				.direct_lookup(root.into(), helper)
				.is_none(),
			"a glob installs no binding of its own, so `direct_lookup` \
			 must not find `helper` even though `lookup` does"
		);
	}

	#[test]
	fn indirect_lookup_ignores_private_globs_from_outside_the_declaring_namespace()
	 {
		// `b`'s glob is private, and `root` is neither `b` itself nor a
		// descendant of it — so from `root`'s perspective this is exactly
		// like any other private item: not visible. (A descendant of `b`
		// asking the same question gets a different answer — see
		// `indirect_lookup_reaches_a_private_glob_from_a_descendant_namespace`.)
		let mut case = TestCase::new(indoc! {"
			mod a {
				pub func helper() -> i32 { 1 }
			}
			mod b {
				use package::a::*;
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let b = case.scope("b");
		let helper = case.strings.get_or_intern("helper");

		assert!(matches!(
			case.decls.namespaces.lookup(
				&case.decls.use_items,
				root,
				b.into(),
				helper,
			),
			BindingLookup::NotFound { .. }
		));
	}

	/// A glob brings in what the scope it is written in can see in the
	/// namespace it names: not that namespace's private items, its private
	/// imports, or its `super`, which is a private binding like any other.
	#[test]
	fn a_glob_brings_in_only_what_its_scope_can_see() {
		let source = indoc! {"
			mod helpers {
				pub func shared() {}
				func private() {}
				use package::other::named;
			}
			mod other {
				pub func named() {}
			}
			use helpers::*;
			mod outer {
				mod inner {
					func hidden() {}
				}
				pub use inner::*;
			}
			mod deep {
				pub use deeper::*;
				mod deeper {
					func buried() {}
				}
			}
			use deep::*;
		"};
		let mut case = TestCase::new(source);
		case.diagnostics().assert_none();
		assert!(matches!(
			case.resolve("shared").expect_success(),
			DeclKind::Function(_),
		));
		// What a glob skipped is named on it, from a first segment and from a
		// later one.
		let glob = |text: &str| {
			let start = source.find(text).unwrap();
			start..start + text.len()
		};
		for (path, label, at) in [
			("private", "function `private`", "helpers::*"),
			("named", "function `named`", "helpers::*"),
			("super", "package `super`", "helpers::*"),
			("outer::hidden", "function `hidden`", "inner::*"),
			// Skipped behind a glob another glob leads through: named on
			// the one that skipped it.
			("buried", "function `buried`", "deeper::*"),
		] {
			let result = case.resolve(path);
			result
				.diagnostics()
				.assert_codes(&[DiagnosticCode::UndeclaredIdentifier]);
			let labels = &result.diagnostics[0].labels;
			assert!(
				labels.iter().any(|l| l.range == glob(at)
					&& l.message.starts_with(label)
					&& l.message.ends_with("so it is not brought in")),
				"`{path}`: {labels:?}"
			);
		}
		// A name no glob skipped is reported plainly.
		let result = case.resolve("nowhere");
		assert_eq!(result.diagnostics[0].labels.len(), 1);
	}

	#[test]
	fn indirect_lookup_reaches_a_private_glob_from_a_descendant_namespace() {
		// Same private glob as the test above, but queried from `m::inner`
		// — a genuine descendant of the declaring namespace `m`, which
		// (same as any other private item) must see it. A blanket "only
		// `pub` globs are ever visible" rule would get this wrong: `pub`
		// only governs visibility to namespaces *outside* `m`'s own
		// subtree, not to `m` and its descendants, which already have
		// access to everything `m` privately imports.
		let mut case = TestCase::new(indoc! {"
			mod a {
				pub func helper() -> i32 { 1 }
			}
			mod m {
				use package::a::*;
				mod inner {}
			}
		"});
		case.diagnostics().assert_none();

		let m = case.scope("m");
		let inner = case.resolve_from(m, "inner").expect_namespace();
		let inner = case.decls.namespaces.as_scope(inner).unwrap();
		let helper = case.strings.get_or_intern("helper");

		match case.decls.namespaces.lookup(
			&case.decls.use_items,
			inner,
			m.into(),
			helper,
		) {
			BindingLookup::Found {
				target: BindingTarget::Accessible(_),
				import: Some(_),
				..
			} => {}
			other => panic!(
				"a descendant of `m` should see `m`'s own private glob, \
				 got {other:?}"
			),
		}
	}

	#[test]
	fn indirect_lookup_finds_a_single_pub_glob_candidate() {
		let mut case = TestCase::new(indoc! {"
			mod a {
				pub func helper() -> i32 { 1 }
			}
			mod hub {
				pub use package::a::*;
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let a = case.scope("a");
		let hub = case.scope("hub");
		let helper = case.strings.get_or_intern("helper");

		let Some(Binding {
			target: BindingTarget::Accessible(original),
			..
		}) = case.decls.namespaces.direct_lookup(a.into(), helper)
		else {
			panic!("`a::helper` should resolve directly");
		};

		match case.decls.namespaces.lookup(
			&case.decls.use_items,
			root,
			hub.into(),
			helper,
		) {
			BindingLookup::Found {
				target: BindingTarget::Accessible(found),
				visibility,
				reachable,
				import: Some(_),
				..
			} => {
				assert_eq!(found, *original);
				assert_eq!(visibility, Visibility::Public);
				assert!(reachable);
			}
			other => panic!("expected a single found candidate, got {other:?}"),
		}
	}

	/// A candidate is reachable or not where its binding is, not where its
	/// item is declared: `pick` reaches `s` through `use super::*` as `n`'s
	/// private alias, which `s` may name, so it competes with `f::pick`.
	#[test]
	fn a_glob_candidate_is_judged_where_it_is_bound() {
		let mut case = TestCase::new(indoc! {"
			mod n {
				use package::e::pick;
				pub mod s {
					use super::*;
					use package::f::*;
				}
			}
			mod e {
				pub func pick() -> i32 { 1 }
			}
			mod f {
				pub func pick() -> i32 { 2 }
			}
		"});
		case.diagnostics().assert_none();
		let s = case.scope("n::s");
		case.resolve_from(s, "pick")
			.diagnostics()
			.assert_error(DiagnosticCode::AmbiguousIdentifier);
	}

	#[test]
	fn indirect_lookup_reports_ambiguous_for_two_disagreeing_pub_globs() {
		// Same shape the end-to-end `imports.rs` ambiguity tests use, but
		// nothing here ever consults `hub::pick` through a `use` item — the
		// raw primitive can still see (and report) the disagreement on
		// demand; the pipeline just never happens to ask.
		let mut case = TestCase::new(indoc! {"
			mod a {
				pub func pick() -> i32 { 1 }
			}
			mod b {
				pub func pick() -> i32 { 2 }
			}
			mod hub {
				pub use package::a::*;
				pub use package::b::*;
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let hub = case.scope("hub");
		let pick = case.strings.get_or_intern("pick");

		match case.decls.namespaces.lookup(
			&case.decls.use_items,
			root,
			hub.into(),
			pick,
		) {
			BindingLookup::Ambiguous(candidates) => {
				assert_eq!(candidates.len(), 2);
			}
			other => {
				panic!("expected two disagreeing candidates, got {other:?}")
			}
		}
	}

	#[test]
	fn lookup_prefers_a_direct_binding_over_a_colliding_pub_glob() {
		// `hub` has both its own (private) `pick` and a `pub use a::*;`
		// that would also supply a *different* `pick` through the glob.
		// `lookup`'s direct-then-indirect composition must return the
		// direct one without ever consulting the indirect half.
		let mut case = TestCase::new(indoc! {"
			mod a {
				pub func pick() -> i32 { 1 }
			}
			mod hub {
				pub use package::a::*;
				func pick() -> i32 { 2 }
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let hub = case.scope("hub");
		let pick = case.strings.get_or_intern("pick");

		let Some(Binding {
			target: BindingTarget::Accessible(direct),
			..
		}) = case.decls.namespaces.direct_lookup(hub.into(), pick)
		else {
			panic!("`hub::pick` should be bound directly");
		};

		match case.decls.namespaces.lookup(
			&case.decls.use_items,
			root,
			hub.into(),
			pick,
		) {
			BindingLookup::Found {
				target: BindingTarget::Accessible(found),
				import: None,
				..
			} => {
				assert_eq!(
					found, *direct,
					"lookup should return hub's own `pick`, not a::pick \
					 through the glob"
				);
			}
			other => {
				panic!("expected the direct binding to win, got {other:?}")
			}
		}
	}

	#[test]
	fn import_external_names_are_decoded_during_prescan() {
		let case = TestCase::new(indoc! {"
            import \"slash\\\\n\" as host {
                func f();
            }
        "});
		case.diagnostics().assert_none();
		let import = &case.decls.imports[0];
		assert_eq!(
			case.strings.resolve(import.external_name.inner).unwrap(),
			"slash\\n"
		);
		let source = &case
			.graph
			.files
			.get(
				case.decls
					.namespaces
					.file_id(case.decls.scope(import.loc).into()),
			)
			.unwrap()
			.source;
		assert_eq!(
			import.external_name.span.extract_str(source),
			r#""slash\\n""#
		);
	}

	#[test]
	fn exports_merge_items_by_decoded_external_name() {
		let case = TestCase::new(indoc! {"
            export {
                f as \"run\",
            }

            export f as \"start\";

            func f() {
            }

            func g() {
            }

            export g
        "});
		case.diagnostics().assert_none();
		assert_eq!(case.decls.exports.len(), 3);
		let f = case.strings.get("f").unwrap();
		for name in ["run", "start"] {
			let export = &case.decls.exports[&case.strings.get(name).unwrap()];
			assert_eq!(export.name.inner, f);
			assert_eq!(
				export.external_span.span.extract_str(
					&case
						.graph
						.files
						.get(export.external_span.file_id)
						.unwrap()
						.source
				),
				format!("\"{name}\"")
			);
		}
		assert!(
			!case
				.decls
				.exports
				.contains_key(&case.strings.get("f").unwrap())
		);
	}

	#[test]
	fn duplicate_exports_keep_the_first_target_across_forms() {
		let case = TestCase::new(indoc! {"
            func first() {}
            func second() {}

            export {
                first as \"run\",
            }

            export second as \"run\"
        "});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::DuplicateExport]);
		assert_eq!(case.decls.exports.len(), 1);
		let export = &case.decls.exports[&case.strings.get("run").unwrap()];
		assert_eq!(export.name.inner, case.strings.get("first").unwrap());
	}

	#[test]
	fn duplicate_exports_share_one_map_across_namespaces() {
		let case = TestCase::new(indoc! {"
            func first() {}

            export {
                first as \"run\",
            }

            mod nested {
                func run() {}

                export run
            }
        "});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::DuplicateExport]);
		assert_eq!(case.decls.exports.len(), 1);
		let export = &case.decls.exports[&case.strings.get("run").unwrap()];
		assert_eq!(export.name.inner, case.strings.get("first").unwrap());
		assert_eq!(
			export.namespace,
			case.decls.namespaces.package_scope(case.decls.root_package)
		);
		let diagnostic = &case.diagnostics[0];
		assert_eq!(diagnostic.labels.len(), 2);
	}

	#[test]
	fn export_aliases_are_decoded_once_and_retain_literal_spans() {
		let source = indoc! {"
            func f() {}

            export {
                f as \"line\\n\",
                f as \"slash\\\\n\",
                f as \"quote\\\"\",
                f as \"\",
            }
        "};
		let case = TestCase::new(source);
		case.diagnostics().assert_none();
		assert_eq!(case.decls.exports.len(), 4);
		for expected in ["line\n", "slash\\n", "quote\"", ""] {
			let symbol = case.strings.get(expected).unwrap();
			let export = &case.decls.exports[&symbol];
			let file =
				case.graph.files.get(export.external_span.file_id).unwrap();
			let written = export.external_span.span.extract_str(&file.source);
			assert!(written.starts_with('"') && written.ends_with('"'));
		}
		assert!(case.strings.get(r#""line\n""#).is_none());
	}

	#[test]
	fn unknown_escapes_in_import_and_export_names_are_semantic_errors() {
		for source in [
			indoc! {"
            import \"\\o\" as host {
                func f();
            }

            func after() {}
        "},
			indoc! {"
            func f() {}

            export {
                f as \"\\o\",
                f as \"valid\",
            }
        "},
			indoc! {"
            func f() {
            }

            export f as \"\\o\"
            export f as \"valid\"
        "},
		] {
			let case = TestCase::new(source);
			assert_eq!(case.diagnostics.len(), 1, "{:?}", case.diagnostics);
			let diagnostic = &case.diagnostics[0];
			assert_eq!(
				diagnostic.code.as_deref(),
				Some(DiagnosticCode::UnknownCharacterEscape.code())
			);
			assert_eq!(diagnostic.message, "unknown character escape: `o`");
			assert_eq!(diagnostic.labels.len(), 1);
			let offset = source.find(r"\o").unwrap() + 1;
			assert_eq!(diagnostic.labels[0].range, offset..offset + 1);
			assert_eq!(
				diagnostic.labels[0].message,
				"unknown character escape"
			);
			assert!(case.strings.get(r#""\o""#).is_none());
			assert!(case.strings.get(r"\o").is_none());
			if source.starts_with("import") {
				assert_eq!(
					case.decls.imports[0].external_name.inner,
					Keyword::Error.symbol()
				);
				assert!(case.strings.get("after").is_some());
			} else {
				assert_eq!(case.decls.exports.len(), 1);
				assert!(
					case.decls
						.exports
						.contains_key(&case.strings.get("valid").unwrap())
				);
			}
		}
	}

	#[test]
	fn unknown_escape_labels_use_utf8_byte_offsets() {
		let source = indoc! {"
            import \"λ\\💥\" as host {
                func f();
            }
        "};
		let case = TestCase::new(source);
		assert_eq!(case.diagnostics.len(), 1);
		let diagnostic = &case.diagnostics[0];
		assert_eq!(
			diagnostic.code.as_deref(),
			Some(DiagnosticCode::UnknownCharacterEscape.code())
		);
		assert_eq!(diagnostic.message, "unknown character escape: `💥`");
		assert_eq!(&source[diagnostic.labels[0].range.clone()], "💥");
	}

	#[test]
	fn discarded_attributes_do_not_produce_literal_diagnostics() {
		let mut strings = Keyword::create_interner();
		let mut builder = vfs::CompilationUnitBuilder::new(&mut strings);
		builder.load_core();
		let root_id = builder
			.load_package(
				vfs::AbsolutePath::new("/main.wx"),
				&vfs::VirtualFileSource::from_relative(HashMap::from([(
					"main.wx".to_string(),
					indoc! {"
            #[other{ value = \"\\o\" }
        "}
					.to_string(),
				)])),
			)
			.unwrap();
		let graph = builder.build(root_id);
		let parser_diagnostics = graph.collect_parser_diagnostics();
		assert_eq!(parser_diagnostics.len(), 1, "{parser_diagnostics:?}");
		assert_eq!(
			parser_diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::UnclosedDelimiter.code())
		);
		let mut diagnostics = Vec::new();
		let mut resolutions = NameResolutions::default();
		let _ = Declarations::build(
			&graph.packages,
			&graph.asts,
			&graph.files,
			&mut strings,
			&mut diagnostics,
			&mut resolutions,
			graph.core_package,
			graph.root_package,
		);
		assert!(diagnostics.is_empty(), "{diagnostics:?}");
	}

	// ── package instances (`use package("key") as alias;`) ─────────────────────────

	/// A real project on virtual files: `/app` is the root, and every
	/// `wx.json` is read, so a package instance looks its key up in an actual
	/// manifest.
	fn manifest_case(files: &[(&str, &str)]) -> TestCase {
		let mut strings = Keyword::create_interner();
		let workspace = vfs::VirtualFileSource::new(
			files
				.iter()
				.map(|(path, source)| {
					(vfs::AbsolutePath::new(*path), source.to_string())
				})
				.collect(),
		);
		let graph = vfs::open_manifest(
			vfs::AbsolutePath::new("/app"),
			&workspace,
			&mut strings,
		)
		.unwrap();
		TestCase::from_graph(graph, strings)
	}

	const APP_WITH_MATH: &str = r#"{
		"entry": "main.wx",
		"dependencies": { "math": { "type": "local", "path": "../math" } }
	}"#;
	const MATH_MANIFEST: &str = r#"{ "entry": "main.wx" }"#;
	const MATH_SOURCE: &str = "pub func add() {}";

	#[test]
	fn a_package_instance_binds_its_alias_to_the_declared_package() {
		let mut case = manifest_case(&[
			("/app/wx.json", APP_WITH_MATH),
			("/app/main.wx", r#"use package("math") as m;"#),
			("/math/wx.json", MATH_MANIFEST),
			("/math/main.wx", MATH_SOURCE),
		]);
		case.diagnostics().assert_none();

		let sites: Vec<_> = case.decls.namespaces.package_sites().collect();
		assert_eq!(sites.len(), 1);
		let item = sites[0];
		assert_eq!(
			item.key()
				.map(|name| case.strings.resolve(name.inner).unwrap()),
			Some("math")
		);
		let loc = case
			.decls
			.namespaces
			.instances_of(item.package().unwrap())
			.next()
			.unwrap();
		assert_eq!(
			case.strings.resolve(case.decls.item(loc).name.inner),
			Some("m")
		);
		// The key names the package, by its row.
		let package = item.package().unwrap();
		let key = SourceSpan::new(
			case.decls.namespaces.file_id(item.scope.into()),
			item.key().unwrap().span,
		);
		assert!(
			case.resolutions.get(Site::Label(key))
				== Some(Reference::Item {
					item: ItemLoc::new(
						case.decls.namespaces.package_scope(package).into(),
						DeclIdx::SELF
					),
					route: Route::Direct,
				})
		);

		assert!(matches!(
			case.resolve("m::add").expect_success(),
			DeclKind::Function(_)
		));
	}

	#[test]
	fn package_instances_accept_dependency_keys_that_are_not_identifiers() {
		for key in [
			"SomeLib",
			"my-lib",
			"loop",
			"@org/math",
			"with spaces",
			"数学",
			"",
		] {
			let quoted = serde_json::to_string(key).unwrap();
			let manifest = APP_WITH_MATH.replace("\"math\"", &quoted);
			let source = format!("use package({quoted}) as math;");
			let mut case = manifest_case(&[
				("/app/wx.json", &manifest),
				("/app/main.wx", &source),
				("/math/wx.json", MATH_MANIFEST),
				("/math/main.wx", MATH_SOURCE),
			]);
			case.diagnostics().assert_none();
			let item = case.decls.namespaces.package_sites().next().unwrap();
			assert_eq!(
				item.key().and_then(|name| case.strings.resolve(name.inner)),
				Some(key)
			);
			assert!(matches!(
				case.resolve("math::add").expect_success(),
				DeclKind::Function(_)
			));
		}
	}

	/// The point of the item over the old implicit binding: one package can
	/// be instantiated several times, each under an alias of its own.
	#[test]
	fn one_package_can_be_instantiated_under_several_aliases() {
		let mut case = manifest_case(&[
			("/app/wx.json", APP_WITH_MATH),
			(
				"/app/main.wx",
				r#"use package("math") as math; pub use package("math") as math2;"#,
			),
			("/math/wx.json", MATH_MANIFEST),
			("/math/main.wx", MATH_SOURCE),
		]);
		case.diagnostics().assert_none();

		let items: Vec<_> = case.decls.namespaces.package_sites().collect();
		assert_eq!(items.len(), 2);
		assert_eq!(items[0].package(), items[1].package());
		for path in ["math::add", "math2::add"] {
			assert!(matches!(
				case.resolve(path).expect_success(),
				DeclKind::Function(_)
			));
		}
	}

	/// A manifest key only makes a package available. Without a `crate`
	/// item nothing names it, which is what the implicit binding used to
	/// do on every key.
	#[test]
	fn a_declared_dependency_is_not_nameable_without_a_package_instance() {
		let mut case = manifest_case(&[
			("/app/wx.json", APP_WITH_MATH),
			("/app/main.wx", "func main() {}"),
			("/math/wx.json", MATH_MANIFEST),
			("/math/main.wx", MATH_SOURCE),
		]);
		case.diagnostics().assert_none();

		let result = case.resolve("math::add");
		assert!(matches!(result.target(), PathTarget::Error));
		result
			.diagnostics()
			.assert_error(DiagnosticCode::UndeclaredIdentifier);
	}

	#[test]
	fn a_package_instance_may_be_declared_in_a_nested_module() {
		let mut case = manifest_case(&[
			("/app/wx.json", APP_WITH_MATH),
			(
				"/app/main.wx",
				r#"mod outer { pub mod inner { pub use package("math") as m; } }"#,
			),
			("/math/wx.json", MATH_MANIFEST),
			("/math/main.wx", MATH_SOURCE),
		]);
		case.diagnostics().assert_none();

		assert!(matches!(
			case.resolve("outer::inner::m::add").expect_success(),
			DeclKind::Function(_)
		));
		// Bound in `inner`, not at the root.
		let result = case.resolve("m::add");
		assert!(matches!(result.target(), PathTarget::Error));
	}

	#[test]
	fn a_private_package_instance_is_not_visible_outside_its_module() {
		let mut case = manifest_case(&[
			("/app/wx.json", APP_WITH_MATH),
			(
				"/app/main.wx",
				r#"pub mod inner { use package("math") as m; }"#,
			),
			("/math/wx.json", MATH_MANIFEST),
			("/math/main.wx", MATH_SOURCE),
		]);
		case.diagnostics().assert_none();

		case.resolve("inner::m::add")
			.diagnostics()
			.assert_error(DiagnosticCode::PrivateItem);
	}

	/// Every instance of a package is found from the package, wherever it
	/// is written; an instance of an undeclared key instantiates nothing.
	#[test]
	fn a_package_lists_the_instances_of_it() {
		let case = manifest_case(&[
			("/app/wx.json", APP_WITH_MATH),
			(
				"/app/main.wx",
				r#"use package("math") as m;
mod inner {
    use package("math") as n;
    use package("missing") as x;
}"#,
			),
			("/math/wx.json", MATH_MANIFEST),
			("/math/main.wx", MATH_SOURCE),
		]);
		case.diagnostics()
			.assert_error(DiagnosticCode::UnknownPackage);
		let math = case
			.decls
			.namespaces
			.package_sites()
			.next()
			.unwrap()
			.package()
			.unwrap();
		let aliases: Vec<_> = (case.decls.namespaces.instances_of(math))
			.map(|loc| case.strings.resolve(case.decls.item(loc).name.inner))
			.collect();
		assert_eq!(aliases, [Some("m"), Some("n")]);
	}

	/// `pub crate` hands the dependency on: whoever depends on this package
	/// can name it through the alias. Without `pub` they cannot.
	#[test]
	fn a_pub_package_instance_exposes_the_dependency_to_consumers() {
		let app = r#"{
			"entry": "main.wx",
			"dependencies": { "mid": { "type": "local", "path": "../mid" } }
		}"#;
		let mid = r#"{
			"entry": "main.wx",
			"dependencies": { "math": { "type": "local", "path": "../math" } }
		}"#;
		let files = |mid_source: &'static str| {
			vec![
				("/app/wx.json", app),
				("/app/main.wx", r#"use package("mid") as mid;"#),
				("/mid/wx.json", mid),
				("/mid/main.wx", mid_source),
				("/math/wx.json", MATH_MANIFEST),
				("/math/main.wx", MATH_SOURCE),
			]
		};

		let mut public =
			manifest_case(&files(r#"pub use package("math") as math;"#));
		public.diagnostics().assert_none();
		assert!(matches!(
			public.resolve("mid::math::add").expect_success(),
			DeclKind::Function(_)
		));

		let mut private =
			manifest_case(&files(r#"use package("math") as math;"#));
		private.diagnostics().assert_none();
		private
			.resolve("mid::math::add")
			.diagnostics()
			.assert_error(DiagnosticCode::PrivateItem);
	}

	#[test]
	fn a_package_instance_naming_an_undeclared_dependency_is_an_error() {
		let mut case = manifest_case(&[
			("/app/wx.json", APP_WITH_MATH),
			("/app/main.wx", r#"use package("nope") as nope;"#),
			("/math/wx.json", MATH_MANIFEST),
			("/math/main.wx", MATH_SOURCE),
		]);

		case.diagnostics()
			.assert_error(DiagnosticCode::UnknownPackage);
		let item = case.decls.namespaces.package_sites().next().unwrap();
		assert!(item.package().is_none());
		// Nor does the key name anything.
		let key = SourceSpan::new(
			case.decls.namespaces.file_id(item.scope.into()),
			item.key().unwrap().span,
		);
		assert!(case.resolutions.get(Site::Label(key)).is_none());

		// The alias is still bound, to a poisoned binding: a path through it
		// ends in `Error` without a second diagnostic, since the one at the
		// item already says what is wrong.
		let result = case.resolve("nope::add");
		assert!(matches!(result.target(), PathTarget::Error));
		result.diagnostics().assert_none();
	}

	#[test]
	fn a_package_alias_colliding_with_another_name_is_a_duplicate() {
		// Whichever is written first, the diagnostic points at both sites.
		for source in [
			r#"use package("math") as m; struct m();"#,
			r#"struct m(); use package("math") as m;"#,
		] {
			let case = manifest_case(&[
				("/app/wx.json", APP_WITH_MATH),
				("/app/main.wx", source),
				("/math/wx.json", MATH_MANIFEST),
				("/math/main.wx", MATH_SOURCE),
			]);

			case.diagnostics()
				.assert_error(DiagnosticCode::DuplicateDefinition);
			let site = case.decls.namespaces.package_sites().next().unwrap();
			let loc = case
				.decls
				.namespaces
				.instances_of(site.package().unwrap())
				.next()
				.unwrap();
			let alias = case.decls.item(loc).name.span;
			let ranges: Vec<_> = case.diagnostics[0]
				.labels
				.iter()
				.map(|label| label.range.clone())
				.collect();
			assert!(
				ranges.contains(
					&(usize::from(alias.start)..usize::from(alias.end))
				),
				"{source}: no label on the crate alias, got {ranges:?}"
			);
		}
	}

	/// The alias is a definition of its own, so it has the declaration span
	/// of every other definition, and a `use` can lead through it.
	#[test]
	fn a_package_alias_is_a_definition_a_use_can_lead_through() {
		let mut case = manifest_case(&[
			("/app/wx.json", APP_WITH_MATH),
			("/app/main.wx", r#"use package("math") as m; use m::add;"#),
			("/math/wx.json", MATH_MANIFEST),
			("/math/main.wx", MATH_SOURCE),
		]);
		case.diagnostics().assert_none();

		let DeclKind::PackageInstance(index) =
			case.resolve("m").expect_success()
		else {
			panic!("expected a package instance");
		};
		let declared = DeclKind::PackageInstance(index)
			.declared_at(&case.decls)
			.unwrap();
		assert_eq!(
			declared
				.span
				.extract_str(r#"use package("math") as m; use m::add;"#),
			"\"math\""
		);

		assert!(matches!(
			case.resolve("add").expect_success(),
			DeclKind::Function(_)
		));
	}

	/// The core stays implicit: `core` needs no package instance.
	#[test]
	fn core_is_bound_without_a_package_instance() {
		let mut case = manifest_case(&[
			("/app/wx.json", r#"{ "entry": "main.wx" }"#),
			("/app/main.wx", "func main() {}"),
		]);
		case.diagnostics().assert_none();

		assert!(matches!(
			case.resolve("core::Memory").expect_success(),
			DeclKind::Trait(_)
		));
	}

	#[test]
	fn globs_from_distinct_package_instances_are_ambiguous_while_diamonds_merge()
	 {
		let mut ambiguous = manifest_case(&[
			("/app/wx.json", APP_WITH_MATH),
			(
				"/app/main.wx",
				r#"
				use package("math") as a;
				use package("math") as b;
				use a::*;
				use b::*;
				"#,
			),
			("/math/wx.json", MATH_MANIFEST),
			("/math/main.wx", MATH_SOURCE),
		]);
		ambiguous.diagnostics().assert_none();
		ambiguous
			.resolve("add")
			.diagnostics()
			.assert_error(DiagnosticCode::AmbiguousIdentifier);

		let mut diamond = manifest_case(&[
			("/app/wx.json", APP_WITH_MATH),
			(
				"/app/main.wx",
				r#"
				use package("math") as a;
				mod left { pub use package::a::*; }
				mod right { pub use package::a::*; }
				mod user {
					pub use package::left::*;
					pub use package::right::*;
				}
				"#,
			),
			("/math/wx.json", MATH_MANIFEST),
			("/math/main.wx", MATH_SOURCE),
		]);
		diamond.diagnostics().assert_none();
		assert!(matches!(
			diamond.resolve("user::add").expect_success(),
			DeclKind::Function(_)
		));
	}

	#[test]
	fn nested_package_glob_chains_preserve_order_and_distinguish_sites() {
		let mut case = manifest_case(&[
			(
				"/app/wx.json",
				r#"{ "entry": "main.wx", "dependencies": { "mid": { "type": "local", "path": "../mid" } } }"#,
			),
			(
				"/app/main.wx",
				r#"
				use package("mid") as mid;
				use mid::*;
				mod split {
					use package::mid::sub1::*;
					use package::mid::sub2::*;
				}
				"#,
			),
			(
				"/mid/wx.json",
				r#"{ "entry": "main.wx", "dependencies": { "math": { "type": "local", "path": "../math" } } }"#,
			),
			(
				"/mid/main.wx",
				r#"
				pub use package("math") as m1;
				pub use package("math") as m2;
				pub mod sub1 { pub use package::m1::*; }
				pub mod sub2 { pub use package::m2::*; }
				pub use sub1::*;
				"#,
			),
			("/math/wx.json", MATH_MANIFEST),
			("/math/main.wx", MATH_SOURCE),
		]);
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let add = case.strings.get("add").unwrap();
		let BindingLookup::Found { chain, .. } = case
			.decls
			.namespaces
			.lookup_unqualified(&case.decls.use_items, root, add)
		else {
			panic!(
				"expected `add` to resolve through `mid::*` -> `sub1::*` -> `m1::*`"
			);
		};
		let loc_of = |target: PackageInstanceIdx| {
			case.decls
				.namespaces
				.keys()
				.find(|&loc| {
					case.decls.namespaces.kind(loc)
						== DeclKind::PackageInstance(target)
				})
				.unwrap()
		};
		let chain_names: Vec<_> = case
			.decls
			.namespaces
			.package_chain(chain)
			.iter()
			.map(|&idx| {
				case.strings
					.resolve(case.decls.item(loc_of(idx)).name.inner)
					.unwrap()
			})
			.collect();
		assert_eq!(chain_names, ["mid", "m1"]);

		let split = case.scope("split");
		case.resolve_from(split, "add")
			.diagnostics()
			.assert_error(DiagnosticCode::AmbiguousIdentifier);
	}

	/// The attributes prescan recorded on the function named `name`.
	fn function_attributes(case: &TestCase, name: &str) -> Attributes {
		let symbol = case.strings.get(name).unwrap();
		let mut found = case.decls.functions.iter().filter(|function| {
			case.decls.item(function.loc).name.inner == symbol
		});
		let function = found.next().expect("the function is declared");
		assert!(found.next().is_none(), "`{name}` names one function");
		function.attributes
	}

	#[test]
	fn inline_is_recorded_on_every_kind_of_function_with_a_body() {
		let case = TestCase::new(indoc! {"
			struct S();
			trait T {
				#[inline]
				func defaulted(self: Self) {}
				func required(self: Self);
			}
			impl S {
				#[inline]
				func inherent(self: Self) {}
			}
			impl S: T {
				#[inline]
				func required(self: Self) {}
			}
			#[inline]
			func free() {}
			func plain() {}
		"});
		case.diagnostics().assert_none();
		for name in ["defaulted", "inherent", "free"] {
			assert!(
				function_attributes(&case, name).contains(Attributes::INLINE),
				"`{name}` is inline"
			);
		}
		assert_eq!(function_attributes(&case, "plain"), Attributes::empty());
		// The trait's declaration and the impl's function are two functions
		// with the attribute only on the impl's.
		let required = case.strings.get("required").unwrap();
		let inline: Vec<bool> = case
			.decls
			.functions
			.iter()
			.filter(|function| {
				case.decls.item(function.loc).name.inner == required
			})
			.map(|function| function.attributes.contains(Attributes::INLINE))
			.collect();
		assert_eq!(inline, [false, true]);
	}

	/// What `name`'s `#[memory_limits]` records, as `(min, max)`.
	fn memory_limits(
		case: &TestCase,
		name: &str,
	) -> (Option<u64>, Option<u64>) {
		let symbol = case.strings.get(name).unwrap();
		let memory = case
			.decls
			.memories
			.iter()
			.find(|memory| case.decls.item(memory.loc).name.inner == symbol)
			.expect("the memory is declared");
		(
			memory.limits.min_pages.map(|pages| pages.inner),
			memory.limits.max_pages.map(|pages| pages.inner),
		)
	}

	#[test]
	fn memory_limits_are_recorded_as_written() {
		let case = TestCase::new(indoc! {"
			#[memory_limits{ min_pages = 2, max_pages = 9 }]
			memory both: u32;
			#[memory_limits{ max_pages = 4 }]
			memory capped: u32;
			memory free: u32;
			// Too many for a 32-bit memory: that is the checker's to say.
			#[memory_limits{ min_pages = 70000 }]
			memory big: u32;
			import \"env\" as env { memory host: u32; }
		"});
		case.diagnostics().assert_none();
		assert_eq!(memory_limits(&case, "both"), (Some(2), Some(9)));
		assert_eq!(memory_limits(&case, "capped"), (None, Some(4)));
		assert_eq!(memory_limits(&case, "free"), (None, None));
		assert_eq!(memory_limits(&case, "big"), (Some(70000), None));
		assert_eq!(memory_limits(&case, "host"), (None, None));
	}

	#[test]
	fn a_memory_limits_argument_that_says_nothing_is_reported_and_left_out() {
		for (source, message, recorded) in [
			(
				"#[memory_limits{ pages = 1 }] memory heap: u32;",
				"`#[memory_limits]` has no argument `pages`",
				(None, None),
			),
			(
				"#[memory_limits{ min_pages = 1, min_pages = 2 }] memory heap: u32;",
				"`min_pages` is written twice",
				(Some(1), None),
			),
			(
				"#[memory_limits{ max_pages = \"4\" }] memory heap: u32;",
				"`max_pages` must be a number of pages",
				(None, None),
			),
		] {
			let case = TestCase::new(source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::InvalidMemoryLimits]);
			case.diagnostics().assert_error_saying(message);
			assert_eq!(memory_limits(&case, "heap"), recorded, "{source}");
		}
	}

	#[test]
	fn an_unknown_attribute_is_ignored_with_a_warning() {
		let case = TestCase::new(indoc! {"
			#[inlin]
			func f() {}
			#[packed]
			struct S();
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UnknownAttribute,
			DiagnosticCode::UnknownAttribute,
		]);
		case.diagnostics().assert_no_errors();
		assert_eq!(function_attributes(&case, "f"), Attributes::empty());
	}

	#[test]
	fn a_known_attribute_on_the_wrong_item_is_an_error() {
		let case = TestCase::new(indoc! {"
			#[inline]
			struct S();
			#[fixed_order]
			func f() {}
			trait T {
				#[inline]
				func required(self: Self);
			}
			#[inline]
			const C: u32 = 0;
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::MisplacedAttribute,
			DiagnosticCode::MisplacedAttribute,
			DiagnosticCode::MisplacedAttribute,
			DiagnosticCode::MisplacedAttribute,
		]);
		case.diagnostics().assert_error_saying(
			"`#[inline]` cannot be written on a trait's required function",
		);
		case.diagnostics()
			.assert_error_saying("`#[fixed_order]` applies only to a struct");
		assert_eq!(function_attributes(&case, "f"), Attributes::empty());
		assert_eq!(function_attributes(&case, "required"), Attributes::empty());
	}

	#[test]
	fn intrinsic_is_rejected_outside_a_core_package() {
		let case = TestCase::new(indoc! {"
			#[intrinsic]
			pub func add_words(a: i32, b: i32) -> i32;
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::IntrinsicOutsideCore]);
		assert_eq!(
			function_attributes(&case, "add_words"),
			Attributes::empty()
		);
	}

	#[test]
	fn intrinsic_applies_only_to_a_function_without_a_body() {
		let case = TestCase::new(indoc! {"
			#[intrinsic]
			func defined() {}
			trait T {
				#[intrinsic]
				func required(self: Self);
			}
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::MisplacedAttribute,
			DiagnosticCode::MisplacedAttribute,
		]);
		case.diagnostics().assert_error_saying(
			"`#[intrinsic]` cannot be written on a function with a body",
		);
		case.diagnostics().assert_error_saying(
			"`#[intrinsic]` cannot be written on a trait's required function",
		);
	}

	#[test]
	fn a_known_attribute_in_the_wrong_form_is_an_error() {
		let case = TestCase::new(indoc! {"
			#[inline{ always = 1 }]
			func f() {}
			#[memory_limits]
			memory heap: u32;
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::MalformedAttribute,
			DiagnosticCode::MalformedAttribute,
		]);
		case.diagnostics()
			.assert_error_saying("`#[inline]` takes no arguments");
		case.diagnostics()
			.assert_error_saying("`#[memory_limits]` takes arguments");
		assert_eq!(function_attributes(&case, "f"), Attributes::empty());
	}

	#[test]
	fn a_repeated_attribute_is_a_warning_and_still_applies() {
		let case = TestCase::new(indoc! {"
			#[inline]
			#[inline]
			func f() {}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::DuplicateAttribute]);
		case.diagnostics().assert_no_errors();
		assert_eq!(function_attributes(&case, "f"), Attributes::INLINE);
	}
}
