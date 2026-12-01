//! Incremental per-package module tree discovery (`package_module_tree`).
//!
//! Replaces `vfs`'s eager AST-walking module loader with a query over
//! [`FileDecls::external_mods`]. Editing function bodies, comments, types, or
//! non-`mod` items in any file hits early cutoff in `file_decls` and never
//! re-runs `package_module_tree`.
//!
//! Errors are stored span-free by `(DefId, FileId)` so [`PackageModuleTree`]
//! remains deterministically hashable; exact `TextSpan`s are recovered from
//! `AstIdMap` when rendering diagnostics.

use super::fingerprint::{StableHash, StableHasher, StableHashingContext};
use super::ids::{DefId, FileId, PackageId};

/// One file-backed module in a package's resolved module tree.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct FileModule {
	pub module_def: DefId,
	pub file: FileId,
	/// `None` for the package's root module; `Some(parent)` for `mod foo;`.
	pub parent: Option<DefId>,
}

impl StableHash for FileModule {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.module_def.stable_hash(ctx, hasher);
		self.file.stable_hash(ctx, hasher);
		self.parent.stable_hash(ctx, hasher);
	}
}

/// An error discovered while resolving a package's `mod foo;` declarations.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum ModuleTreeError {
	/// `mod foo;` written inside an inline `mod { ... }` block (not permitted
	/// in WX; file-backed modules must be declared at the file's top level).
	NestedModuleDeclaration { decl: DefId, in_file: FileId },
	/// Neither `<dir>/foo.wx` nor `<dir>/foo/mod.wx` exists.
	FileNotFound {
		decl: DefId,
		in_file: FileId,
		expected: FileId,
	},
	/// Both `<dir>/foo.wx` and `<dir>/foo/mod.wx` exist.
	AmbiguousModuleFile {
		decl: DefId,
		in_file: FileId,
		file_candidate: FileId,
		dir_candidate: FileId,
	},
}

impl StableHash for ModuleTreeError {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		match self {
			Self::NestedModuleDeclaration { decl, in_file } => {
				hasher.write_discriminant(0);
				decl.stable_hash(ctx, hasher);
				in_file.stable_hash(ctx, hasher);
			}
			Self::FileNotFound {
				decl,
				in_file,
				expected,
			} => {
				hasher.write_discriminant(1);
				decl.stable_hash(ctx, hasher);
				in_file.stable_hash(ctx, hasher);
				expected.stable_hash(ctx, hasher);
			}
			Self::AmbiguousModuleFile {
				decl,
				in_file,
				file_candidate,
				dir_candidate,
			} => {
				hasher.write_discriminant(2);
				decl.stable_hash(ctx, hasher);
				in_file.stable_hash(ctx, hasher);
				file_candidate.stable_hash(ctx, hasher);
				dir_candidate.stable_hash(ctx, hasher);
			}
		}
	}
}

/// The resolved file-backed module tree of one package.
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct PackageModuleTree {
	pub package: PackageId,
	pub root_module: DefId,
	pub root_file: FileId,
	/// All file-backed modules in this package, sorted by `module_def`
	/// fingerprint.
	pub modules: Box<[FileModule]>,
	/// Resolution errors, sorted canonically.
	pub errors: Box<[ModuleTreeError]>,
}

impl PackageModuleTree {
	/// Looks up the backing [`FileId`] of a file-backed module [`DefId`].
	pub fn file_of(&self, module_def: DefId) -> Option<FileId> {
		self.modules
			.iter()
			.find(|m| m.module_def == module_def)
			.map(|m| m.file)
	}
}

impl StableHash for PackageModuleTree {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.package.stable_hash(ctx, hasher);
		self.root_module.stable_hash(ctx, hasher);
		self.root_file.stable_hash(ctx, hasher);
		self.modules.stable_hash(ctx, hasher);
		self.errors.stable_hash(ctx, hasher);
	}
}
