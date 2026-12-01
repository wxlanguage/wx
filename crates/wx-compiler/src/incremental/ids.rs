//! Stable, compact interned identities for incremental compilation.
//!
//! Every cross-query entity (`PackageId`, `FileId`, `DefId`) is a 4-byte
//! `Copy` index backed by an append-only interner that maps a canonical key
//! to its `u32` slot and precomputes a deterministic 128-bit [`Fingerprint`]
//! on insertion.
//!
//! Because fingerprints are precomputed from canonical keys (never from raw
//! arena indices), hashing a `DefId` is an `O(1)` array lookup and produces
//! the exact same 128-bit value across processes regardless of insertion
//! order.

use rustc_hash::FxHashMap;
use string_interner::symbol::SymbolU32;

use crate::index::index_newtype;
use crate::symbols::StringInterner;
use crate::vfs::AbsolutePath;

use super::fingerprint::{
	Fingerprint, StableHash, StableHasher, StableHashingContext,
};

index_newtype!(PackageId);
index_newtype!(FileId);
index_newtype!(DefId);

/// Canonical identity of a package.
#[derive(Clone, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum PackageKey {
	/// The embedded standard core library.
	Core,
	/// A package rooted at a normalized manifest/entry path.
	Local(AbsolutePath),
}

/// Append-only interner for [`PackageId`] with precomputed fingerprints.
pub struct PackageInterner {
	keys: Vec<PackageKey>,
	fingerprints: Vec<Fingerprint>,
	map: FxHashMap<PackageKey, PackageId>,
}

impl PackageInterner {
	pub fn new() -> Self {
		Self {
			keys: Vec::new(),
			fingerprints: Vec::new(),
			map: FxHashMap::default(),
		}
	}

	pub fn intern(&mut self, key: PackageKey) -> PackageId {
		if let Some(&id) = self.map.get(&key) {
			return id;
		}
		let fp = hash_package_key(&key);
		let id = PackageId::new(
			u32::try_from(self.keys.len()).expect("package count exceeds u32"),
		);
		self.keys.push(key.clone());
		self.fingerprints.push(fp);
		self.map.insert(key, id);
		id
	}

	#[inline]
	pub fn get(&self, key: &PackageKey) -> Option<PackageId> {
		self.map.get(key).copied()
	}

	#[inline]
	pub fn key(&self, id: PackageId) -> &PackageKey {
		&self.keys[usize::from(id)]
	}

	#[inline]
	pub fn fingerprint(&self, id: PackageId) -> Fingerprint {
		self.fingerprints[usize::from(id)]
	}

	#[inline]
	pub fn len(&self) -> usize {
		self.keys.len()
	}

	#[inline]
	pub fn is_empty(&self) -> bool {
		self.keys.is_empty()
	}

	pub(super) fn keys(&self) -> &[PackageKey] {
		&self.keys
	}
}

fn hash_package_key(key: &PackageKey) -> Fingerprint {
	let mut hasher = StableHasher::new();
	match key {
		PackageKey::Core => hasher.write_discriminant(0),
		PackageKey::Local(path) => {
			hasher.write_discriminant(1);
			hasher.write_str(path.as_str());
		}
	}
	hasher.finish()
}

/// Canonical identity of a source file.
///
/// Tagged `Core` vs. `Local` so an embedded core file (`/main.wx`) can never
/// collide with a virtual or on-disk user file at `/main.wx`.
#[derive(Clone, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum FileKey {
	Core(AbsolutePath),
	Local(AbsolutePath),
}

impl FileKey {
	#[inline]
	pub fn path(&self) -> &AbsolutePath {
		match self {
			Self::Core(p) | Self::Local(p) => p,
		}
	}
}

/// Append-only interner for [`FileId`] (keyed by [`FileKey`]) with
/// precomputed fingerprints.
pub struct FileInterner {
	keys: Vec<FileKey>,
	fingerprints: Vec<Fingerprint>,
	map: FxHashMap<FileKey, FileId>,
}

impl FileInterner {
	pub fn new() -> Self {
		Self {
			keys: Vec::new(),
			fingerprints: Vec::new(),
			map: FxHashMap::default(),
		}
	}

	pub fn intern(&mut self, key: FileKey) -> FileId {
		if let Some(&id) = self.map.get(&key) {
			return id;
		}
		let fp = hash_file_key(&key);
		let id = FileId::new(
			u32::try_from(self.keys.len()).expect("file count exceeds u32"),
		);
		self.keys.push(key.clone());
		self.fingerprints.push(fp);
		self.map.insert(key, id);
		id
	}

	#[inline]
	pub fn get(&self, key: &FileKey) -> Option<FileId> {
		self.map.get(key).copied()
	}

	#[inline]
	pub fn key(&self, id: FileId) -> &FileKey {
		&self.keys[usize::from(id)]
	}

	#[inline]
	pub fn path(&self, id: FileId) -> &AbsolutePath {
		self.keys[usize::from(id)].path()
	}

	#[inline]
	pub fn fingerprint(&self, id: FileId) -> Fingerprint {
		self.fingerprints[usize::from(id)]
	}

	#[inline]
	pub fn len(&self) -> usize {
		self.keys.len()
	}

	#[inline]
	pub fn is_empty(&self) -> bool {
		self.keys.is_empty()
	}

	pub(super) fn keys(&self) -> &[FileKey] {
		&self.keys
	}
}

fn hash_file_key(key: &FileKey) -> Fingerprint {
	let mut hasher = StableHasher::new();
	match key {
		FileKey::Core(path) => {
			hasher.write_discriminant(0);
			hasher.write_str(path.as_str());
		}
		FileKey::Local(path) => {
			hasher.write_discriminant(1);
			hasher.write_str(path.as_str());
		}
	}
	hasher.finish()
}

/// The enclosing owner of a [`DefId`].
///
/// A package's root module has parent `DefParent::Package(pkg)`; every other
/// declaration (submodules, top-level items, struct fields, enum variants,
/// trait/impl/import-block members) has parent `DefParent::Def(owner)`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum DefParent {
	Package(PackageId),
	Def(DefId),
}

/// The declaration kind of a [`DefId`].
///
/// Kinds are intentionally shared across containers: a function inside a
/// module, a trait, an impl, or an import block is `DefKind::Function` — its
/// [`DefParent`] already identifies the enclosing container.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
#[repr(u8)]
pub enum DefKind {
	Module = 0,
	Struct = 1,
	Enum = 2,
	Trait = 3,
	TypeSet = 4,
	TypeAlias = 5,
	Function = 6,
	Const = 7,
	Global = 8,
	Memory = 9,
	PackageType = 10,
	PackageConst = 11,
	PackageInstance = 12,
	ImportBlock = 13,
	TraitImpl = 14,
	InherentImpl = 15,
	Field = 16,
	Variant = 17,
}

/// The local naming component of a [`DefKey`] within its [`DefParent`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum DefNameKey {
	/// The root module of a package.
	PackageRoot,
	/// Any named declaration (`func foo`, `struct Bar`, named field `x`,
	/// enum variant `Red`, `import "..." as env`, ...).
	Named(SymbolU32),
	/// `impl Trait for Target` keyed by the leaf path segments so adding an
	/// unrelated impl in the same module does not shift this impl's `DefId`.
	TraitImpl {
		trait_leaf: SymbolU32,
		target_leaf: SymbolU32,
	},
	/// `impl Target` keyed by the target's leaf path segment.
	InherentImpl { target_leaf: SymbolU32 },
	/// Unnamed declarations such as positional tuple-struct fields,
	/// distinguished by `DefKey::disambiguator`.
	Unnamed,
}

/// Canonical, position-independent key for a declaration.
///
/// `disambiguator` starts at `0` for the first occurrence of `(parent, kind,
/// name)` and increments (`1, 2, ...`) for duplicates or multiple unnamed
/// siblings (e.g. positional fields or multiple impls with the same leaf
/// names).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct DefKey {
	pub parent: DefParent,
	pub kind: DefKind,
	pub name: DefNameKey,
	pub disambiguator: u32,
}

/// Append-only interner for [`DefId`] with precomputed 128-bit fingerprints.
pub struct DefInterner {
	keys: Vec<DefKey>,
	fingerprints: Vec<Fingerprint>,
	map: FxHashMap<DefKey, DefId>,
}

impl DefInterner {
	pub fn new() -> Self {
		Self {
			keys: Vec::new(),
			fingerprints: Vec::new(),
			map: FxHashMap::default(),
		}
	}

	/// Interns `key` (or returns its existing [`DefId`]), computing and
	/// caching its deterministic [`Fingerprint`] on first insertion.
	pub fn intern(
		&mut self,
		key: DefKey,
		packages: &PackageInterner,
		strings: &StringInterner,
	) -> DefId {
		if let Some(&id) = self.map.get(&key) {
			return id;
		}
		let fp = self.hash_def_key(key, packages, strings);
		let id = DefId::new(
			u32::try_from(self.keys.len()).expect("def count exceeds u32"),
		);
		self.keys.push(key);
		self.fingerprints.push(fp);
		self.map.insert(key, id);
		id
	}

	/// Convenience helper to intern a package's root module [`DefId`].
	pub fn intern_package_root(
		&mut self,
		package: PackageId,
		packages: &PackageInterner,
		strings: &StringInterner,
	) -> DefId {
		self.intern(
			DefKey {
				parent: DefParent::Package(package),
				kind: DefKind::Module,
				name: DefNameKey::PackageRoot,
				disambiguator: 0,
			},
			packages,
			strings,
		)
	}

	#[inline]
	pub fn get(&self, key: DefKey) -> Option<DefId> {
		self.map.get(&key).copied()
	}

	#[inline]
	pub fn key(&self, id: DefId) -> DefKey {
		self.keys[usize::from(id)]
	}

	#[inline]
	pub fn fingerprint(&self, id: DefId) -> Fingerprint {
		self.fingerprints[usize::from(id)]
	}

	#[inline]
	pub fn len(&self) -> usize {
		self.keys.len()
	}

	#[inline]
	pub fn is_empty(&self) -> bool {
		self.keys.is_empty()
	}

	pub(super) fn keys(&self) -> &[DefKey] {
		&self.keys
	}

	fn hash_def_key(
		&self,
		key: DefKey,
		packages: &PackageInterner,
		strings: &StringInterner,
	) -> Fingerprint {
		let mut hasher = StableHasher::new();

		match key.parent {
			DefParent::Package(pkg) => {
				hasher.write_discriminant(0);
				let fp = packages.fingerprint(pkg);
				hasher.write_u64(fp.0);
				hasher.write_u64(fp.1);
			}
			DefParent::Def(parent_def) => {
				hasher.write_discriminant(1);
				let fp = self.fingerprint(parent_def);
				hasher.write_u64(fp.0);
				hasher.write_u64(fp.1);
			}
		}

		hasher.write_discriminant(key.kind as u8);

		match key.name {
			DefNameKey::PackageRoot => hasher.write_discriminant(0),
			DefNameKey::Named(sym) => {
				hasher.write_discriminant(1);
				hasher.write_str(resolve_symbol(strings, sym));
			}
			DefNameKey::TraitImpl {
				trait_leaf,
				target_leaf,
			} => {
				hasher.write_discriminant(2);
				hasher.write_str(resolve_symbol(strings, trait_leaf));
				hasher.write_str(resolve_symbol(strings, target_leaf));
			}
			DefNameKey::InherentImpl { target_leaf } => {
				hasher.write_discriminant(3);
				hasher.write_str(resolve_symbol(strings, target_leaf));
			}
			DefNameKey::Unnamed => hasher.write_discriminant(4),
		}

		hasher.write_u32(key.disambiguator);
		hasher.finish()
	}
}

#[inline]
fn resolve_symbol(strings: &StringInterner, sym: SymbolU32) -> &str {
	strings
		.resolve(sym)
		.expect("SymbolU32 must belong to the active StringInterner")
}

impl StableHash for PackageId {
	#[inline]
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		ctx.packages.fingerprint(*self).stable_hash(ctx, hasher);
	}
}

impl StableHash for FileId {
	#[inline]
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		ctx.files.fingerprint(*self).stable_hash(ctx, hasher);
	}
}

impl StableHash for DefId {
	#[inline]
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		ctx.defs.fingerprint(*self).stable_hash(ctx, hasher);
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::incremental::fingerprint_of;
	use crate::symbols::Keyword;

	#[test]
	fn package_and_file_interners_dedup_and_stay_order_independent() {
		let mut pkgs_a = PackageInterner::new();
		let core_a = pkgs_a.intern(PackageKey::Core);
		let app_a =
			pkgs_a.intern(PackageKey::Local(AbsolutePath::new("/work/app")));
		assert_eq!(pkgs_a.intern(PackageKey::Core), core_a);

		let mut pkgs_b = PackageInterner::new();
		let _other =
			pkgs_b.intern(PackageKey::Local(AbsolutePath::new("/work/other")));
		let core_b = pkgs_b.intern(PackageKey::Core);
		let app_b =
			pkgs_b.intern(PackageKey::Local(AbsolutePath::new("/work/app")));

		assert_ne!(core_a, core_b);
		assert_ne!(app_a, app_b);
		assert_eq!(pkgs_a.fingerprint(core_a), pkgs_b.fingerprint(core_b));
		assert_eq!(pkgs_a.fingerprint(app_a), pkgs_b.fingerprint(app_b));
		assert_ne!(pkgs_a.fingerprint(core_a), pkgs_a.fingerprint(app_a));

		let mut files_a = FileInterner::new();
		let main_a = files_a
			.intern(FileKey::Local(AbsolutePath::new("/work/app/main.wx")));

		let mut files_b = FileInterner::new();
		let _ = files_b
			.intern(FileKey::Local(AbsolutePath::new("/work/app/util.wx")));
		let main_b = files_b
			.intern(FileKey::Local(AbsolutePath::new("/work/app/main.wx")));

		assert_ne!(main_a, main_b);
		assert_eq!(files_a.fingerprint(main_a), files_b.fingerprint(main_b));

		// Core vs Local at the same path stay distinct:
		let core_main =
			files_a.intern(FileKey::Core(AbsolutePath::new("/main.wx")));
		let local_main =
			files_a.intern(FileKey::Local(AbsolutePath::new("/main.wx")));
		assert_ne!(core_main, local_main);
		assert_ne!(
			files_a.fingerprint(core_main),
			files_a.fingerprint(local_main)
		);
	}

	#[test]
	fn def_ids_keep_identical_fingerprints_across_insertion_orders() {
		// Build the same hierarchy in two independent worlds with different
		// string, package, and def insertion orders:
		//   /work/app (root) -> mod math -> struct Point -> field x
		//                    -> impl Display for Point -> func fmt
		let mut strings_a = Keyword::create_interner();
		let mut pkgs_a = PackageInterner::new();
		let files_a = FileInterner::new();
		let mut defs_a = DefInterner::new();

		let pkg_a =
			pkgs_a.intern(PackageKey::Local(AbsolutePath::new("/work/app")));
		let root_a = defs_a.intern_package_root(pkg_a, &pkgs_a, &strings_a);
		let math_sym_a = strings_a.get_or_intern("math");
		let point_sym_a = strings_a.get_or_intern("Point");
		let x_sym_a = strings_a.get_or_intern("x");
		let display_sym_a = strings_a.get_or_intern("Display");
		let fmt_sym_a = strings_a.get_or_intern("fmt");

		let math_a = defs_a.intern(
			DefKey {
				parent: DefParent::Def(root_a),
				kind: DefKind::Module,
				name: DefNameKey::Named(math_sym_a),
				disambiguator: 0,
			},
			&pkgs_a,
			&strings_a,
		);
		let point_a = defs_a.intern(
			DefKey {
				parent: DefParent::Def(math_a),
				kind: DefKind::Struct,
				name: DefNameKey::Named(point_sym_a),
				disambiguator: 0,
			},
			&pkgs_a,
			&strings_a,
		);
		let field_x_a = defs_a.intern(
			DefKey {
				parent: DefParent::Def(point_a),
				kind: DefKind::Field,
				name: DefNameKey::Named(x_sym_a),
				disambiguator: 0,
			},
			&pkgs_a,
			&strings_a,
		);
		let impl_a = defs_a.intern(
			DefKey {
				parent: DefParent::Def(root_a),
				kind: DefKind::TraitImpl,
				name: DefNameKey::TraitImpl {
					trait_leaf: display_sym_a,
					target_leaf: point_sym_a,
				},
				disambiguator: 0,
			},
			&pkgs_a,
			&strings_a,
		);
		let fmt_a = defs_a.intern(
			DefKey {
				parent: DefParent::Def(impl_a),
				kind: DefKind::Function,
				name: DefNameKey::Named(fmt_sym_a),
				disambiguator: 0,
			},
			&pkgs_a,
			&strings_a,
		);

		// World B: insert noise items first so every raw u32 index differs.
		let mut strings_b = Keyword::create_interner();
		let _ = strings_b.get_or_intern("noise_1");
		let _ = strings_b.get_or_intern("noise_2");
		let fmt_sym_b = strings_b.get_or_intern("fmt");
		let display_sym_b = strings_b.get_or_intern("Display");
		let x_sym_b = strings_b.get_or_intern("x");
		let point_sym_b = strings_b.get_or_intern("Point");
		let math_sym_b = strings_b.get_or_intern("math");

		let mut pkgs_b = PackageInterner::new();
		let _ = pkgs_b.intern(PackageKey::Core);
		let pkg_b =
			pkgs_b.intern(PackageKey::Local(AbsolutePath::new("/work/app")));
		let files_b = FileInterner::new();
		let mut defs_b = DefInterner::new();

		let root_b = defs_b.intern_package_root(pkg_b, &pkgs_b, &strings_b);
		// Insert an unrelated function before `math` and `impl`:
		let noise_sym = strings_b.get_or_intern("unrelated");
		let _ = defs_b.intern(
			DefKey {
				parent: DefParent::Def(root_b),
				kind: DefKind::Function,
				name: DefNameKey::Named(noise_sym),
				disambiguator: 0,
			},
			&pkgs_b,
			&strings_b,
		);
		let impl_b = defs_b.intern(
			DefKey {
				parent: DefParent::Def(root_b),
				kind: DefKind::TraitImpl,
				name: DefNameKey::TraitImpl {
					trait_leaf: display_sym_b,
					target_leaf: point_sym_b,
				},
				disambiguator: 0,
			},
			&pkgs_b,
			&strings_b,
		);
		let fmt_b = defs_b.intern(
			DefKey {
				parent: DefParent::Def(impl_b),
				kind: DefKind::Function,
				name: DefNameKey::Named(fmt_sym_b),
				disambiguator: 0,
			},
			&pkgs_b,
			&strings_b,
		);
		let math_b = defs_b.intern(
			DefKey {
				parent: DefParent::Def(root_b),
				kind: DefKind::Module,
				name: DefNameKey::Named(math_sym_b),
				disambiguator: 0,
			},
			&pkgs_b,
			&strings_b,
		);
		let point_b = defs_b.intern(
			DefKey {
				parent: DefParent::Def(math_b),
				kind: DefKind::Struct,
				name: DefNameKey::Named(point_sym_b),
				disambiguator: 0,
			},
			&pkgs_b,
			&strings_b,
		);
		let field_x_b = defs_b.intern(
			DefKey {
				parent: DefParent::Def(point_b),
				kind: DefKind::Field,
				name: DefNameKey::Named(x_sym_b),
				disambiguator: 0,
			},
			&pkgs_b,
			&strings_b,
		);

		assert_ne!(field_x_a, field_x_b);
		assert_ne!(fmt_a, fmt_b);

		let types = crate::incremental::TypeInterner::new();
		let ctx_a = StableHashingContext::new(
			&strings_a, &pkgs_a, &files_a, &defs_a, &types,
		);
		let ctx_b = StableHashingContext::new(
			&strings_b, &pkgs_b, &files_b, &defs_b, &types,
		);

		assert_eq!(
			fingerprint_of(&field_x_a, &ctx_a),
			fingerprint_of(&field_x_b, &ctx_b)
		);
		assert_eq!(
			fingerprint_of(&fmt_a, &ctx_a),
			fingerprint_of(&fmt_b, &ctx_b)
		);
	}

	#[test]
	fn def_kind_and_disambiguator_separate_identities() {
		let mut strings = Keyword::create_interner();
		let mut pkgs = PackageInterner::new();
		let mut defs = DefInterner::new();

		let pkg = pkgs.intern(PackageKey::Core);
		let root = defs.intern_package_root(pkg, &pkgs, &strings);
		let foo = strings.get_or_intern("foo");

		let fn_foo_0 = defs.intern(
			DefKey {
				parent: DefParent::Def(root),
				kind: DefKind::Function,
				name: DefNameKey::Named(foo),
				disambiguator: 0,
			},
			&pkgs,
			&strings,
		);
		let fn_foo_1 = defs.intern(
			DefKey {
				parent: DefParent::Def(root),
				kind: DefKind::Function,
				name: DefNameKey::Named(foo),
				disambiguator: 1,
			},
			&pkgs,
			&strings,
		);
		let struct_foo = defs.intern(
			DefKey {
				parent: DefParent::Def(root),
				kind: DefKind::Struct,
				name: DefNameKey::Named(foo),
				disambiguator: 0,
			},
			&pkgs,
			&strings,
		);

		assert_ne!(fn_foo_0, fn_foo_1);
		assert_ne!(fn_foo_0, struct_foo);
		assert_ne!(defs.fingerprint(fn_foo_0), defs.fingerprint(fn_foo_1));
		assert_ne!(defs.fingerprint(fn_foo_0), defs.fingerprint(struct_foo));
	}
}
