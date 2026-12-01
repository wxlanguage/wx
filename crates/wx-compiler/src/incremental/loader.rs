//! Bridges `vfs::CORE_FILES` and [`FileSource`] into an incremental
//! [`Database`].
//!
//! `Database` itself performs no I/O: callers feed source text into it via
//! `set_file_text`. This module provides [`load_core`] (for the embedded
//! standard library) and [`load_package`] (for `wx.json` packages backed by
//! any [`FileSource`], such as `NativeFileSource`, `VirtualFileSource`, or an
//! LSP overlay).

use rustc_hash::FxHashSet;

use crate::vfs::{
	AbsolutePath, CORE_FILES, DependencySource, FileSource, PackageManifest,
	PackageManifestKind, RelativePath,
};

use super::db::Database;
use super::ids::{PackageId, PackageKey};
use super::module_tree::ModuleTreeError;

/// Failure while reading or parsing a package's manifest or entry file.
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum LoadError {
	ManifestNotFound(AbsolutePath),
	InvalidManifest { path: AbsolutePath, message: String },
	EntryFileNotFound(AbsolutePath),
}

/// Loads all embedded `core/` files into `db` under [`PackageKey::Core`].
///
/// Idempotent: calling `load_core` again when `core` is already loaded does
/// not advance the database revision or invalidate any cached queries.
pub fn load_core(db: &mut Database) -> PackageId {
	let core_pkg = db.intern_package(PackageKey::Core);
	for &(relative_path, source) in CORE_FILES {
		let file_id = db.intern_core_file(AbsolutePath::new(relative_path));
		db.set_file_text(file_id, source.to_string());
	}
	let entry_file = db.intern_core_file(AbsolutePath::new("/main.wx"));
	db.set_package_entry(core_pkg, entry_file);
	core_pkg
}

/// Loads a `wx.json` package rooted at `package_dir` (along with `core` and
/// all local dependencies) from `source` into `db`.
pub fn load_package(
	db: &mut Database,
	source: &dyn FileSource,
	package_dir: &AbsolutePath,
) -> Result<PackageId, LoadError> {
	let mut visiting = FxHashSet::default();
	load_package_inner(db, source, package_dir, &mut visiting)
}

fn load_package_inner(
	db: &mut Database,
	source: &dyn FileSource,
	package_dir: &AbsolutePath,
	visiting: &mut FxHashSet<AbsolutePath>,
) -> Result<PackageId, LoadError> {
	let manifest_path = package_dir.join(&RelativePath::new("wx.json"));
	let manifest_text = source
		.read_to_string(&manifest_path)
		.map_err(|()| LoadError::ManifestNotFound(manifest_path.clone()))?;
	let manifest = PackageManifest::parse(&manifest_text).map_err(|err| {
		LoadError::InvalidManifest {
			path: manifest_path,
			message: err.to_string(),
		}
	})?;

	let is_core_manifest =
		matches!(manifest.kind, Some(PackageManifestKind::Core));
	let pkg = if is_core_manifest {
		db.intern_package(PackageKey::Core)
	} else {
		db.intern_package(PackageKey::Local(package_dir.clone()))
	};

	if !visiting.insert(package_dir.clone()) {
		return Ok(pkg);
	}

	let entry_path = package_dir.join(&manifest.entry);
	let entry_text = source
		.read_to_string(&entry_path)
		.map_err(|()| LoadError::EntryFileNotFound(entry_path.clone()))?;
	let entry_file = if is_core_manifest {
		db.intern_core_file(entry_path)
	} else {
		db.intern_file(entry_path)
	};
	db.set_file_text(entry_file, entry_text);
	db.set_package_entry(pkg, entry_file);

	// Load dependencies (and embedded `core` for ordinary packages).
	let mut deps = Vec::new();
	if !is_core_manifest {
		let core_pkg = load_core(db);
		let core_sym = db.intern_symbol("core");
		deps.push((core_sym, core_pkg));
	}

	// Sort dependency keys for deterministic loading order.
	let mut dep_entries: Vec<(&String, &DependencySource)> =
		manifest.dependencies.iter().collect();
	dep_entries.sort_by(|a, b| a.0.cmp(b.0));

	for (key_str, dep_source) in dep_entries {
		let DependencySource::Local { path } = dep_source;
		let dep_dir = package_dir.join(path);
		let dep_pkg = load_package_inner(db, source, &dep_dir, visiting)?;
		let key_sym = db.intern_symbol(key_str);
		deps.push((key_sym, dep_pkg));
	}
	db.set_package_deps(pkg, deps);

	// Iteratively load any child module files referenced by `mod foo;`
	// declarations in this package.
	sync_package_modules(db, source, pkg, is_core_manifest);

	Ok(pkg)
}

fn sync_package_modules(
	db: &mut Database,
	source: &dyn FileSource,
	pkg: PackageId,
	is_core_manifest: bool,
) {
	// Refresh any already-known child module files in `pkg` so edits to
	// previously loaded `mod foo;` files are picked up on subsequent syncs.
	let existing_children: Vec<_> = db
		.package_module_tree(pkg)
		.modules
		.iter()
		.filter(|m| m.parent.is_some())
		.map(|m| m.file)
		.collect();
	for file_id in existing_children {
		let path = db.files().path(file_id).clone();
		if let Ok(text) = source.read_to_string(&path) {
			db.set_file_text(file_id, text);
		}
	}

	loop {
		let missing_ids: Vec<_> = db
			.package_module_tree(pkg)
			.errors
			.iter()
			.filter_map(|err| match *err {
				ModuleTreeError::FileNotFound { expected, .. } => {
					Some(expected)
				}
				_ => None,
			})
			.collect();
		let missing: Vec<AbsolutePath> = missing_ids
			.into_iter()
			.map(|id| db.files().path(id).clone())
			.collect();

		let mut loaded_any = false;
		for file_path in missing {
			let dir_path = file_path
				.as_str()
				.strip_suffix(".wx")
				.map(|stem| AbsolutePath::new(format!("{stem}/mod.wx")));

			if let Ok(text) = source.read_to_string(&file_path) {
				let id = if is_core_manifest {
					db.intern_core_file(file_path)
				} else {
					db.intern_file(file_path)
				};
				if db.set_file_text(id, text) {
					loaded_any = true;
				}
			}
			if let Some(dir_path) = dir_path
				&& let Ok(text) = source.read_to_string(&dir_path)
			{
				let id = if is_core_manifest {
					db.intern_core_file(dir_path)
				} else {
					db.intern_file(dir_path)
				};
				if db.set_file_text(id, text) {
					loaded_any = true;
				}
			}
		}

		if !loaded_any {
			break;
		}
	}
}

#[cfg(test)]
mod tests {
	use std::path::PathBuf;

	use super::*;
	use crate::incremental::{ImplBucketKey, NameResolution};
	use crate::vfs::NativeFileSource;

	#[test]
	fn loads_real_embedded_core_and_resolves_primitives_and_impls() {
		let mut db = Database::new();
		let core_pkg = load_core(&mut db);
		let core_root = db.intern_package_root(core_pkg);

		// Calling load_core again is a complete no-op (no revision bump).
		let rev_before = db.revision();
		assert_eq!(load_core(&mut db), core_pkg);
		assert_eq!(db.revision(), rev_before);

		let tree = db.package_module_tree(core_pkg);
		assert!(
			tree.errors.is_empty(),
			"core module tree errors: {:?}",
			tree.errors
		);
		assert!(!tree.modules.is_empty());

		// Every core file parses cleanly.
		let core_files: Vec<_> = tree.modules.iter().map(|m| m.file).collect();
		for file in core_files {
			let path = db.files().path(file).clone();
			let parsed = db.parse(file);
			assert!(
				parsed.diagnostics.is_empty(),
				"parse errors in core file {:?}: {:?}",
				path,
				parsed.diagnostics
			);
		}

		// Core primitives, re-exports, and traits resolve cleanly.
		let i32_sym = db.intern_symbol("i32");
		let bool_sym = db.intern_symbol("Bool");
		let true_sym = db.intern_symbol("True");
		let add_sym = db.intern_symbol("Add");
		let core_sym = db.intern_symbol("core");

		let i32_def = match db.resolve_in_scope(core_root, i32_sym) {
			NameResolution::Found { def, is_pub: true } => def,
			other => panic!("expected core::i32, got {other:?}"),
		};
		let add_def = match db.resolve_in_scope(core_root, add_sym) {
			NameResolution::Found { def, is_pub: true } => def,
			other => panic!("expected core::Add, got {other:?}"),
		};
		assert!(matches!(
			db.resolve_in_scope(core_root, bool_sym),
			NameResolution::Found { is_pub: true, .. }
		));
		assert!(matches!(
			db.resolve_in_scope(core_root, true_sym),
			NameResolution::Found { is_pub: true, .. }
		));
		assert_eq!(
			db.resolve_in_scope(core_root, core_sym),
			NameResolution::Found {
				def: core_root,
				is_pub: true,
			}
		);

		// `impl Add for i32` is indexed in core's impl bucket!
		let add_i32_bucket = ImplBucketKey::Trait {
			trait_def: add_def,
			target: i32_def,
		};
		let add_i32_impls = db.package_impl_bucket(core_pkg, add_i32_bucket);
		assert!(
			!add_i32_impls.is_empty(),
			"expected at least one `impl Add for i32` in core"
		);
	}

	#[test]
	fn loads_example_factorial_with_core_prelude_and_zero_core_rework_on_edit()
	{
		let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
		let factorial_dir = manifest_dir
			.join("../../examples/factorial")
			.canonicalize()
			.expect("examples/factorial should exist");
		let factorial_dir =
			AbsolutePath::new(factorial_dir.to_string_lossy().into_owned());

		let mut db = Database::new();
		let pkg = load_package(&mut db, &NativeFileSource, &factorial_dir)
			.expect("examples/factorial should load");
		let root = db.intern_package_root(pkg);

		let tree = db.package_module_tree(pkg);
		assert!(tree.errors.is_empty());
		assert_eq!(tree.modules.len(), 1);
		let entry_file = tree.root_file;

		// `i32` and `Add` resolve via the implicit `core` prelude.
		let i32_sym = db.intern_symbol("i32");
		let add_sym = db.intern_symbol("Add");
		let i32_def = match db.resolve_in_scope(root, i32_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected i32 from core prelude, got {other:?}"),
		};
		let add_def = match db.resolve_in_scope(root, add_sym) {
			NameResolution::Found { def, .. } => def,
			other => panic!("expected Add from core prelude, got {other:?}"),
		};

		// `reachable_impl_bucket` finds core's `impl Add for i32` from the
		// user package!
		let bucket = ImplBucketKey::Trait {
			trait_def: add_def,
			target: i32_def,
		};
		assert!(!db.reachable_impl_bucket(pkg, bucket).is_empty());

		let parse_runs_before = db.stats().parse_runs;
		let impl_runs_before = db.stats().package_impls_runs;

		// Simulate editing `factorial.wx` in the editor:
		let original = db.file_text(entry_file).to_string();
		db.set_file_text(entry_file, format!("// edited\n{original}"));

		// Re-querying `i32` and `Add` impls does ZERO core parsing or core
		// impl re-indexing!
		assert_eq!(
			db.resolve_in_scope(root, i32_sym),
			NameResolution::Found {
				def: i32_def,
				is_pub: false,
			}
		);
		assert!(!db.reachable_impl_bucket(pkg, bucket).is_empty());
		// Only the 1 edited user file was re-parsed, and 0 packages re-indexed impls:
		assert_eq!(db.stats().parse_runs, parse_runs_before + 1);
		assert_eq!(db.stats().package_impls_runs, impl_runs_before);
	}
}
