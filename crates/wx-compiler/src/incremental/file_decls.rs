//! Per-file declaration extraction (`file_decls`) and AST side-map (`AstIdMap`).
//!
//! This is the incremental replacement for the per-file half of Phase 1
//! prescanning (`tir::decls`): given a single parsed file, it extracts the
//! span-free, canonically sorted declaration and scope facts that name
//! resolution, module discovery, and impl indexing need—and nothing else.
//!
//! Because [`FileDecls`] excludes spans, bodies, type signatures, and source
//! ordering, its [`Fingerprint`] acts as an early-cutoff firewall:
//! - Editing comments, whitespace, function/const/global bodies, or type
//!   annotations produces an identical `FileDecls` fingerprint.
//! - Reordering sibling declarations or rewriting `use a::{b, c}` as
//!   `use a::b; use a::c;` produces an identical `FileDecls` fingerprint.
//! - Exact AST locations live in [`AstIdMap`], which is never hashed.

use rustc_hash::FxHashMap;
use string_interner::symbol::SymbolU32;

use crate::ast::{
	self, AST, EnumVariantId, ImplItem, ImplItemId, ImportDeclaration,
	ImportEntry, ImportEntryId, Item, ItemId, Keyword, Path, TraitItem,
	TraitItemId, UseTree, UseTreeId,
};
use crate::diagnostics::TextSpan;
use crate::symbols::StringInterner;
use crate::tir::unescape_string_literal;

use super::fingerprint::{StableHash, StableHasher, StableHashingContext};
use super::ids::{
	DefId, DefInterner, DefKey, DefKind, DefNameKey, DefParent, PackageInterner,
};

/// A single named or unnamed declaration's identity and visibility.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct DeclEntry {
	pub id: DefId,
	pub is_pub: bool,
}

impl StableHash for DeclEntry {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.id.stable_hash(ctx, hasher);
		self.is_pub.stable_hash(ctx, hasher);
	}
}

/// An out-of-line `mod foo;` declaration that points to a child source file.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct ExternalModDecl {
	pub id: DefId,
	pub parent: DefId,
	pub name: SymbolU32,
}

impl StableHash for ExternalModDecl {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.id.stable_hash(ctx, hasher);
		self.parent.stable_hash(ctx, hasher);
		self.name.stable_hash(ctx, hasher);
	}
}

/// A `package "key" as alias` site with its decoded manifest key.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct PackageInstanceDecl {
	pub id: DefId,
	/// Decoded manifest dependency key; `None` if the string literal was
	/// malformed (reported when checking the item).
	pub package_key: Option<SymbolU32>,
}

impl StableHash for PackageInstanceDecl {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.id.stable_hash(ctx, hasher);
		self.package_key.stable_hash(ctx, hasher);
	}
}

/// The leaf target of a flattened `use` declaration.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum UseTarget {
	Glob,
	Name { alias: Option<SymbolU32> },
}

impl StableHash for UseTarget {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		match self {
			Self::Glob => hasher.write_discriminant(0),
			Self::Name { alias } => {
				hasher.write_discriminant(1);
				alias.stable_hash(ctx, hasher);
			}
		}
	}
}

/// A single flattened `use` edge inside a scope (module or import block).
#[derive(Clone, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct UseDecl {
	pub scope: DefId,
	pub is_pub: bool,
	pub path: Box<[SymbolU32]>,
	pub target: UseTarget,
}

impl StableHash for UseDecl {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.scope.stable_hash(ctx, hasher);
		self.is_pub.stable_hash(ctx, hasher);
		self.path.stable_hash(ctx, hasher);
		self.target.stable_hash(ctx, hasher);
	}
}

/// Unresolved header of an inherent or trait `impl` block.
#[derive(Clone, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct ImplHeader {
	pub id: DefId,
	pub scope: DefId,
	/// `Some` for `impl Trait for Target`, `None` for `impl Target`.
	pub trait_path: Option<Box<[SymbolU32]>>,
	pub target_path: Box<[SymbolU32]>,
}

impl StableHash for ImplHeader {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.id.stable_hash(ctx, hasher);
		self.scope.stable_hash(ctx, hasher);
		self.trait_path.stable_hash(ctx, hasher);
		self.target_path.stable_hash(ctx, hasher);
	}
}

/// An `export name` or `export name as "alias"` entry.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct ExportDecl {
	pub scope: DefId,
	pub name: SymbolU32,
	pub external_name: Option<SymbolU32>,
}

impl StableHash for ExportDecl {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.scope.stable_hash(ctx, hasher);
		self.name.stable_hash(ctx, hasher);
		self.external_name.stable_hash(ctx, hasher);
	}
}

/// Decoded external host name attached to an `import` block or one of its
/// host-imported declarations.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct ImportExternalName {
	pub id: DefId,
	pub external_name: Option<SymbolU32>,
}

impl StableHash for ImportExternalName {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.id.stable_hash(ctx, hasher);
		self.external_name.stable_hash(ctx, hasher);
	}
}

/// Span-free, canonically sorted declaration and scope summary of one file.
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct FileDecls {
	pub decls: Box<[DeclEntry]>,
	pub external_mods: Box<[ExternalModDecl]>,
	pub package_instances: Box<[PackageInstanceDecl]>,
	pub uses: Box<[UseDecl]>,
	pub impls: Box<[ImplHeader]>,
	pub exports: Box<[ExportDecl]>,
	pub import_names: Box<[ImportExternalName]>,
}

impl StableHash for FileDecls {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.decls.stable_hash(ctx, hasher);
		self.external_mods.stable_hash(ctx, hasher);
		self.package_instances.stable_hash(ctx, hasher);
		self.uses.stable_hash(ctx, hasher);
		self.impls.stable_hash(ctx, hasher);
		self.exports.stable_hash(ctx, hasher);
		self.import_names.stable_hash(ctx, hasher);
	}
}

/// Where a [`DefId`] lives inside its file's current [`AST`].
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum AstDefLoc {
	Item(ItemId),
	ImplItem(ImplItemId),
	TraitItem(TraitItemId),
	StructField { owner: ItemId, index: u32 },
	EnumVariant(EnumVariantId),
	ImportEntry(ImportEntryId),
}

/// Non-hashed side table mapping each [`DefId`] declared in a file to its
/// current [`AstDefLoc`] in `parse(FileId)`.
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct AstIdMap {
	map: FxHashMap<DefId, AstDefLoc>,
}

impl AstIdMap {
	#[inline]
	pub fn get(&self, id: DefId) -> Option<AstDefLoc> {
		self.map.get(&id).copied()
	}

	#[inline]
	pub fn len(&self) -> usize {
		self.map.len()
	}

	#[inline]
	pub fn is_empty(&self) -> bool {
		self.map.is_empty()
	}
}

/// Extracts [`FileDecls`] and its companion [`AstIdMap`] from a single parsed
/// file.
///
/// `file_root` is the [`DefId`] of the module this file represents (either a
/// package's root module or an out-of-line `mod foo;` module).
pub fn extract_file_decls(
	file_root: DefId,
	ast: &AST,
	source: &str,
	packages: &PackageInterner,
	strings: &mut StringInterner,
	defs: &mut DefInterner,
) -> (FileDecls, AstIdMap) {
	let mut extractor = Extractor {
		ast,
		source,
		packages,
		strings,
		defs,
		disambiguators: FxHashMap::default(),
		decls: Vec::new(),
		external_mods: Vec::new(),
		package_instances: Vec::new(),
		uses: Vec::new(),
		impls: Vec::new(),
		exports: Vec::new(),
		import_names: Vec::new(),
		ast_map: FxHashMap::default(),
	};

	extractor.walk_items(file_root, ast.root);
	extractor.finish()
}

struct Extractor<'a> {
	ast: &'a AST,
	source: &'a str,
	packages: &'a PackageInterner,
	strings: &'a mut StringInterner,
	defs: &'a mut DefInterner,
	disambiguators: FxHashMap<(DefParent, DefKind, DefNameKey), u32>,

	decls: Vec<DeclEntry>,
	external_mods: Vec<ExternalModDecl>,
	package_instances: Vec<PackageInstanceDecl>,
	uses: Vec<UseDecl>,
	impls: Vec<ImplHeader>,
	exports: Vec<ExportDecl>,
	import_names: Vec<ImportExternalName>,
	ast_map: FxHashMap<DefId, AstDefLoc>,
}

impl<'a> Extractor<'a> {
	fn intern_def(
		&mut self,
		parent: DefId,
		kind: DefKind,
		name: DefNameKey,
		loc: AstDefLoc,
	) -> DefId {
		let parent = DefParent::Def(parent);
		let counter =
			self.disambiguators.entry((parent, kind, name)).or_insert(0);
		let disambiguator = *counter;
		*counter += 1;

		let id = self.defs.intern(
			DefKey {
				parent,
				kind,
				name,
				disambiguator,
			},
			self.packages,
			self.strings,
		);
		self.ast_map.insert(id, loc);
		id
	}

	fn intern_named(
		&mut self,
		parent: DefId,
		kind: DefKind,
		name: SymbolU32,
		is_pub: bool,
		loc: AstDefLoc,
	) -> DefId {
		let id = self.intern_def(parent, kind, DefNameKey::Named(name), loc);
		self.decls.push(DeclEntry { id, is_pub });
		id
	}

	fn decode_string_span(&mut self, span: TextSpan) -> Option<SymbolU32> {
		let raw = &self.source[usize::from(span.start)..usize::from(span.end)];
		let decoded = unescape_string_literal(raw).ok()?;
		Some(self.strings.get_or_intern(decoded.as_ref()))
	}

	fn path_segments(&self, path: Path) -> Box<[SymbolU32]> {
		self.ast
			.list(path.segments)
			.iter()
			.map(|seg| seg.ident.inner)
			.collect()
	}

	fn path_leaf(&self, path: Path) -> SymbolU32 {
		self.ast
			.list(path.segments)
			.last()
			.map_or_else(|| Keyword::Error.symbol(), |seg| seg.ident.inner)
	}

	fn walk_items(&mut self, scope: DefId, list: ast::List<Item>) {
		for item_id in self.ast.ids(list) {
			let loc = AstDefLoc::Item(item_id);
			match self.ast.item(item_id) {
				Item::Function {
					pub_at, signature, ..
				}
				| Item::FunctionDeclaration {
					pub_at, signature, ..
				} => {
					let name = self.ast.signature(signature).name.inner;
					self.intern_named(
						scope,
						DefKind::Function,
						name,
						pub_at.is_some(),
						loc,
					);
				}
				Item::PackageConst { pub_at, name, .. } => {
					self.intern_named(
						scope,
						DefKind::PackageConst,
						name.inner,
						pub_at.is_some(),
						loc,
					);
				}
				Item::PackageType { pub_at, name, .. } => {
					self.intern_named(
						scope,
						DefKind::PackageType,
						name.inner,
						pub_at.is_some(),
						loc,
					);
				}
				Item::Global { pub_at, name, .. } => {
					self.intern_named(
						scope,
						DefKind::Global,
						name.inner,
						pub_at.is_some(),
						loc,
					);
				}
				Item::Const { pub_at, name, .. } => {
					self.intern_named(
						scope,
						DefKind::Const,
						name.inner,
						pub_at.is_some(),
						loc,
					);
				}
				Item::Memory { pub_at, name, .. } => {
					self.intern_named(
						scope,
						DefKind::Memory,
						name.inner,
						pub_at.is_some(),
						loc,
					);
				}
				Item::TypeAlias { pub_at, name, .. } => {
					self.intern_named(
						scope,
						DefKind::TypeAlias,
						name.inner,
						pub_at.is_some(),
						loc,
					);
				}
				Item::TypeSet { pub_at, name, .. } => {
					self.intern_named(
						scope,
						DefKind::TypeSet,
						name.inner,
						pub_at.is_some(),
						loc,
					);
				}
				Item::Struct {
					pub_at,
					name,
					fields,
					..
				} => {
					let struct_id = self.intern_named(
						scope,
						DefKind::Struct,
						name.inner,
						pub_at.is_some(),
						loc,
					);
					for (index, field) in
						self.ast.list(fields).iter().enumerate()
					{
						let field_loc = AstDefLoc::StructField {
							owner: item_id,
							index: u32::try_from(index)
								.expect("struct field index exceeds u32"),
						};
						let field_name = if field.binding.is_missing() {
							DefNameKey::Unnamed
						} else {
							DefNameKey::Named(field.binding.name.inner)
						};
						let field_id = self.intern_def(
							struct_id,
							DefKind::Field,
							field_name,
							field_loc,
						);
						self.decls.push(DeclEntry {
							id: field_id,
							is_pub: field.pub_at.is_some(),
						});
					}
				}
				Item::Enum {
					pub_at,
					name,
					variants,
					..
				} => {
					let enum_id = self.intern_named(
						scope,
						DefKind::Enum,
						name.inner,
						pub_at.is_some(),
						loc,
					);
					for variant_id in self.ast.ids(variants) {
						let variant = self.ast.enum_variant(variant_id);
						self.intern_named(
							enum_id,
							DefKind::Variant,
							variant.name.inner,
							true,
							AstDefLoc::EnumVariant(variant_id),
						);
					}
				}
				Item::Trait {
					pub_at,
					name,
					items,
					..
				} => {
					let trait_id = self.intern_named(
						scope,
						DefKind::Trait,
						name.inner,
						pub_at.is_some(),
						loc,
					);
					self.walk_trait_items(trait_id, items);
				}
				Item::InherentImpl { target, items, .. } => {
					let target_leaf = self.path_leaf(target);
					let target_path = self.path_segments(target);
					let impl_id = self.intern_def(
						scope,
						DefKind::InherentImpl,
						DefNameKey::InherentImpl { target_leaf },
						loc,
					);
					self.impls.push(ImplHeader {
						id: impl_id,
						scope,
						trait_path: None,
						target_path,
					});
					self.walk_impl_items(impl_id, items);
				}
				Item::TraitImpl {
					trait_name,
					target,
					items,
					..
				} => {
					let trait_leaf = self.path_leaf(trait_name);
					let target_leaf = self.path_leaf(target);
					let trait_path = self.path_segments(trait_name);
					let target_path = self.path_segments(target);
					let impl_id = self.intern_def(
						scope,
						DefKind::TraitImpl,
						DefNameKey::TraitImpl {
							trait_leaf,
							target_leaf,
						},
						loc,
					);
					self.impls.push(ImplHeader {
						id: impl_id,
						scope,
						trait_path: Some(trait_path),
						target_path,
					});
					self.walk_impl_items(impl_id, items);
				}
				Item::Module {
					pub_at,
					name,
					items,
					..
				} => {
					let mod_id = self.intern_named(
						scope,
						DefKind::Module,
						name.inner,
						pub_at.is_some(),
						loc,
					);
					self.walk_items(mod_id, items);
				}
				Item::ModuleDeclaration { pub_at, name } => {
					let mod_id = self.intern_named(
						scope,
						DefKind::Module,
						name.inner,
						pub_at.is_some(),
						loc,
					);
					self.external_mods.push(ExternalModDecl {
						id: mod_id,
						parent: scope,
						name: name.inner,
					});
				}
				Item::PackageInstance {
					pub_at,
					package,
					alias,
					..
				} => {
					let id = self.intern_named(
						scope,
						DefKind::PackageInstance,
						alias.inner,
						pub_at.is_some(),
						loc,
					);
					let package_key = self.decode_string_span(package);
					self.package_instances
						.push(PackageInstanceDecl { id, package_key });
				}
				Item::Import {
					external_name,
					internal_name,
					entries,
					..
				} => {
					let block_id = self.intern_named(
						scope,
						DefKind::ImportBlock,
						internal_name.inner,
						false,
						loc,
					);
					let decoded = self.decode_string_span(external_name);
					self.import_names.push(ImportExternalName {
						id: block_id,
						external_name: decoded,
					});
					self.walk_import_entries(block_id, entries);
				}
				Item::Use { pub_at, tree } => {
					let mut prefix = Vec::new();
					self.flatten_use_tree(
						scope,
						pub_at.is_some(),
						tree,
						&mut prefix,
					);
				}
				Item::Export { entry } => {
					let external_name = entry
						.alias
						.and_then(|span| self.decode_string_span(span));
					self.exports.push(ExportDecl {
						scope,
						name: entry.name.inner,
						external_name,
					});
				}
				Item::ExportBlock { entries, .. } => {
					for entry in self.ast.list(entries) {
						let external_name = entry
							.alias
							.and_then(|span| self.decode_string_span(span));
						self.exports.push(ExportDecl {
							scope,
							name: entry.name.inner,
							external_name,
						});
					}
				}
			}
		}
	}

	fn walk_trait_items(
		&mut self,
		trait_id: DefId,
		list: ast::List<TraitItem>,
	) {
		for item_id in self.ast.ids(list) {
			let loc = AstDefLoc::TraitItem(item_id);
			match self.ast.trait_item(item_id) {
				TraitItem::Function { signature, .. } => {
					let name = self.ast.signature(signature).name.inner;
					self.intern_named(
						trait_id,
						DefKind::Function,
						name,
						true,
						loc,
					);
				}
				TraitItem::Const { name, .. } => {
					self.intern_named(
						trait_id,
						DefKind::Const,
						name.inner,
						true,
						loc,
					);
				}
				TraitItem::AssociatedType { name, .. } => {
					self.intern_named(
						trait_id,
						DefKind::TypeAlias,
						name.inner,
						true,
						loc,
					);
				}
			}
		}
	}

	fn walk_impl_items(&mut self, impl_id: DefId, list: ast::List<ImplItem>) {
		for item_id in self.ast.ids(list) {
			let loc = AstDefLoc::ImplItem(item_id);
			match self.ast.impl_item(item_id) {
				ImplItem::Function {
					pub_at, signature, ..
				} => {
					let name = self.ast.signature(signature).name.inner;
					self.intern_named(
						impl_id,
						DefKind::Function,
						name,
						pub_at.is_some(),
						loc,
					);
				}
				ImplItem::Constant { pub_at, name, .. } => {
					self.intern_named(
						impl_id,
						DefKind::Const,
						name.inner,
						pub_at.is_some(),
						loc,
					);
				}
				ImplItem::AssocType { pub_at, name, .. } => {
					self.intern_named(
						impl_id,
						DefKind::TypeAlias,
						name.inner,
						pub_at.is_some(),
						loc,
					);
				}
			}
		}
	}

	fn walk_import_entries(
		&mut self,
		block_id: DefId,
		list: ast::List<ImportEntry>,
	) {
		for entry_id in self.ast.ids(list) {
			let loc = AstDefLoc::ImportEntry(entry_id);
			match self.ast.import_entry(entry_id) {
				ImportEntry::Declaration {
					external_name,
					declaration,
				} => {
					let (kind, name) = match declaration {
						ImportDeclaration::Function { signature } => (
							DefKind::Function,
							self.ast.signature(signature).name.inner,
						),
						ImportDeclaration::Global { name, .. } => {
							(DefKind::Global, name.inner)
						}
						ImportDeclaration::Memory { name, .. } => {
							(DefKind::Memory, name.inner)
						}
					};
					let id = self.intern_named(block_id, kind, name, true, loc);
					if let Some(span) = external_name {
						let decoded = self.decode_string_span(span);
						self.import_names.push(ImportExternalName {
							id,
							external_name: decoded,
						});
					}
				}
				ImportEntry::Use { pub_at, tree } => {
					let mut prefix = Vec::new();
					self.flatten_use_tree(
						block_id,
						pub_at.is_some(),
						tree,
						&mut prefix,
					);
				}
			}
		}
	}

	fn flatten_use_tree(
		&mut self,
		scope: DefId,
		is_pub: bool,
		tree_id: UseTreeId,
		prefix: &mut Vec<SymbolU32>,
	) {
		match self.ast.use_tree(tree_id) {
			UseTree::Glob { segment } => {
				prefix.push(segment.inner);
				self.uses.push(UseDecl {
					scope,
					is_pub,
					path: prefix.as_slice().into(),
					target: UseTarget::Glob,
				});
				prefix.pop();
			}
			UseTree::Name { segment, alias } => {
				prefix.push(segment.inner);
				self.uses.push(UseDecl {
					scope,
					is_pub,
					path: prefix.as_slice().into(),
					target: UseTarget::Name {
						alias: alias.map(|a| a.inner),
					},
				});
				prefix.pop();
			}
			UseTree::Path { segment, rest } => {
				prefix.push(segment.inner);
				self.flatten_use_tree(scope, is_pub, rest, prefix);
				prefix.pop();
			}
			UseTree::Group {
				segment, branches, ..
			} => {
				prefix.push(segment.inner);
				for branch_id in self.ast.ids(branches) {
					self.flatten_use_tree(scope, is_pub, branch_id, prefix);
				}
				prefix.pop();
			}
		}
	}

	fn finish(mut self) -> (FileDecls, AstIdMap) {
		let defs = &*self.defs;
		let strings = &*self.strings;

		// Sort every table by canonical fingerprint/spelling so `FileDecls`
		// is completely independent of source order and interner slot order.
		self.decls
			.sort_unstable_by_key(|d| (defs.fingerprint(d.id), d.is_pub));
		self.external_mods
			.sort_unstable_by_key(|m| defs.fingerprint(m.id));
		self.package_instances
			.sort_unstable_by_key(|p| defs.fingerprint(p.id));
		self.impls.sort_unstable_by_key(|i| defs.fingerprint(i.id));
		self.import_names
			.sort_unstable_by_key(|i| defs.fingerprint(i.id));

		self.uses.sort_unstable_by(|a, b| {
			defs.fingerprint(a.scope)
				.cmp(&defs.fingerprint(b.scope))
				.then_with(|| a.is_pub.cmp(&b.is_pub))
				.then_with(|| {
					a.path
						.iter()
						.map(|&s| resolve_sym(strings, s))
						.cmp(b.path.iter().map(|&s| resolve_sym(strings, s)))
				})
				.then_with(|| cmp_use_target(a.target, b.target, strings))
		});

		self.exports.sort_unstable_by(|a, b| {
			defs.fingerprint(a.scope)
				.cmp(&defs.fingerprint(b.scope))
				.then_with(|| {
					resolve_sym(strings, a.name)
						.cmp(resolve_sym(strings, b.name))
				})
				.then_with(|| {
					a.external_name
						.map(|s| resolve_sym(strings, s))
						.cmp(&b.external_name.map(|s| resolve_sym(strings, s)))
				})
		});

		let file_decls = FileDecls {
			decls: self.decls.into_boxed_slice(),
			external_mods: self.external_mods.into_boxed_slice(),
			package_instances: self.package_instances.into_boxed_slice(),
			uses: self.uses.into_boxed_slice(),
			impls: self.impls.into_boxed_slice(),
			exports: self.exports.into_boxed_slice(),
			import_names: self.import_names.into_boxed_slice(),
		};
		let ast_map = AstIdMap { map: self.ast_map };
		(file_decls, ast_map)
	}
}

#[inline]
fn resolve_sym(strings: &StringInterner, sym: SymbolU32) -> &str {
	strings
		.resolve(sym)
		.expect("SymbolU32 must belong to the active StringInterner")
}

fn cmp_use_target(
	a: UseTarget,
	b: UseTarget,
	strings: &StringInterner,
) -> std::cmp::Ordering {
	match (a, b) {
		(UseTarget::Glob, UseTarget::Glob) => std::cmp::Ordering::Equal,
		(UseTarget::Glob, UseTarget::Name { .. }) => std::cmp::Ordering::Less,
		(UseTarget::Name { .. }, UseTarget::Glob) => {
			std::cmp::Ordering::Greater
		}
		(UseTarget::Name { alias: a }, UseTarget::Name { alias: b }) => a
			.map(|s| resolve_sym(strings, s))
			.cmp(&b.map(|s| resolve_sym(strings, s))),
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::ast::Parser;
	use crate::incremental::{
		FileInterner, Fingerprint, PackageKey, fingerprint_of,
	};
	use crate::vfs::AbsolutePath;

	fn extract_fp(source: &str) -> (Fingerprint, FileDecls, AstIdMap) {
		let mut strings = Keyword::create_interner();
		let mut packages = PackageInterner::new();
		let files = FileInterner::new();
		let mut defs = DefInterner::new();

		let pkg =
			packages.intern(PackageKey::Local(AbsolutePath::new("/work/app")));
		let root = defs.intern_package_root(pkg, &packages, &strings);

		let parsed = Parser::parse_source(source, &mut strings);
		assert!(
			parsed.diagnostics.is_empty(),
			"unexpected parse errors: {:?}",
			parsed.diagnostics
		);

		let (file_decls, ast_map) = extract_file_decls(
			root,
			&parsed.ast,
			source,
			&packages,
			&mut strings,
			&mut defs,
		);
		let types = crate::incremental::TypeInterner::new();
		let ctx = StableHashingContext::new(
			&strings, &packages, &files, &defs, &types,
		);
		let fp = fingerprint_of(&file_decls, &ctx);
		(fp, file_decls, ast_map)
	}

	#[test]
	fn body_comment_whitespace_and_type_edits_keep_same_fingerprint() {
		let v1 = r#"
			pub struct Point(pub x: i32, y: i32);
			pub global count: i32 = 1;
			pub func add(a: i32, b: i32) -> i32 {
				a + b
			}
		"#;

		let v2 = r#"
			/// Added doc comment and blank lines.

			pub struct Point(pub x: i64, y: f64);

			// Changed global mutability, type, and initializer:
			pub global mut count: i64 = 42 + 100;

			// Changed parameter types, return type, and body completely:
			pub func add(a: f64, b: f64) -> f64 {
				local tmp = a * b;
				tmp + 1.0
			}
		"#;

		let (fp1, decls1, map1) = extract_fp(v1);
		let (fp2, decls2, map2) = extract_fp(v2);

		assert_eq!(fp1, fp2);
		assert_eq!(decls1.decls.len(), decls2.decls.len());
		assert_eq!(map1.len(), map2.len());
	}

	#[test]
	fn reordering_items_and_regrouping_uses_keep_same_fingerprint() {
		let v1 = r#"
			use math::add;
			use math::sub as minus;
			use math::ops::*;

			func first() {}
			pub struct Point(x: i32, y: i32);
			export first as "run";
		"#;

		let v2 = r#"
			export first as "run";
			pub struct Point(y: i32, x: i32);
			func first() {}

			use math::{ops::*, sub as minus, add};
		"#;

		let (fp1, _, _) = extract_fp(v1);
		let (fp2, _, _) = extract_fp(v2);

		assert_eq!(fp1, fp2);
	}

	#[test]
	fn declaration_changes_invalidate_fingerprint() {
		let base = r#"
			use math::add;
			pub struct Point(pub x: i32, y: i32);
			pub func run() {}
			export run as "main";
		"#;
		let (fp_base, _, _) = extract_fp(base);

		// Toggling visibility:
		let (fp_vis, _, _) = extract_fp(
			r#"
			use math::add;
			pub struct Point(pub x: i32, y: i32);
			func run() {}
			export run as "main";
		"#,
		);
		assert_ne!(fp_base, fp_vis);

		// Renaming an item:
		let (fp_rename, _, _) = extract_fp(
			r#"
			use math::add;
			pub struct Point(pub x: i32, y: i32);
			pub func run2() {}
			export run as "main";
		"#,
		);
		assert_ne!(fp_base, fp_rename);

		// Changing export alias:
		let (fp_export, _, _) = extract_fp(
			r#"
			use math::add;
			pub struct Point(pub x: i32, y: i32);
			pub func run() {}
			export run as "start";
		"#,
		);
		assert_ne!(fp_base, fp_export);

		// Changing use import:
		let (fp_use, _, _) = extract_fp(
			r#"
			use math::sub;
			pub struct Point(pub x: i32, y: i32);
			pub func run() {}
			export run as "main";
		"#,
		);
		assert_ne!(fp_base, fp_use);
	}

	#[test]
	fn handles_modules_impls_imports_and_package_instances() {
		let src = r#"
			mod child;
			package "alloc" as alloc;
			import "env" as env {
				"log": func log(x: i32);
			}
			pub struct Foo(i32, i32);
			pub trait Show {
				func show(self) -> i32;
			}
			impl Show for Foo {
				func show(self) -> i32 { 0 }
			}
			impl Foo {
				pub func make() -> Foo { Foo(0, 0) }
			}
			pub mod inner {
				pub enum Color { Red, Blue }
			}
		"#;

		let (_, decls, ast_map) = extract_fp(src);
		assert_eq!(decls.external_mods.len(), 1);
		assert_eq!(decls.package_instances.len(), 1);
		assert_eq!(decls.impls.len(), 2);
		assert_eq!(decls.import_names.len(), 2); // "env" block + "log" entry
		// Every declared item + both impls are present in AstIdMap:
		assert_eq!(ast_map.len(), decls.decls.len() + decls.impls.len());
	}
}
