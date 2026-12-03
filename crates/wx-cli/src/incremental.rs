use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};

use wx_compiler::incremental::{
	BodyErrorKind, CacheConfig, Database, DefKind, DefNameKey, FileKey,
	ModuleTreeError, SigError, load_package,
};
use wx_compiler::{mir, vfs};

pub fn default_cache_path() -> PathBuf {
	if let Ok(xdg) = std::env::var("XDG_CACHE_HOME")
		&& !xdg.is_empty()
	{
		return PathBuf::from(xdg).join("wx").join("cache.wxic");
	}
	if let Ok(home) = std::env::var("HOME")
		&& !home.is_empty()
	{
		return PathBuf::from(home)
			.join(".cache")
			.join("wx")
			.join("cache.wxic");
	}
	PathBuf::from(".wx-cache")
}

fn resolve_cache_path(explicit: Option<&str>) -> PathBuf {
	match explicit {
		Some(p) => PathBuf::from(p),
		None => default_cache_path(),
	}
}

fn check_package(
	db: &mut Database,
	pkg: wx_compiler::incremental::PackageId,
) -> usize {
	let mut error_count = 0usize;
	let tree = db.package_module_tree(pkg);
	let tree_errors = tree.errors.to_vec();
	let modules = tree.modules.to_vec();

	for err in tree_errors {
		error_count += 1;
		let def_name = |db: &Database, decl| -> String {
			match db.defs().key(decl).name {
				DefNameKey::Named(sym) => {
					db.strings().resolve(sym).unwrap_or("?").to_string()
				}
				_ => "?".to_string(),
			}
		};
		match err {
			ModuleTreeError::FileNotFound { decl, .. } => {
				let name = def_name(db, decl);
				eprintln!("error: module file not found for `mod {name};`");
			}
			ModuleTreeError::AmbiguousModuleFile { decl, .. } => {
				let name = def_name(db, decl);
				eprintln!("error: ambiguous module file for `mod {name};`");
			}
			ModuleTreeError::NestedModuleDeclaration { decl, .. } => {
				let name = def_name(db, decl);
				eprintln!(
					"error: nested external module declaration `mod {name};` is not supported"
				);
			}
		}
	}

	for module in modules {
		let file_label = match db.files().key(module.file) {
			FileKey::Core(p) | FileKey::Local(p) => p.as_str().to_string(),
		};
		let decls: Vec<_> =
			db.file_decls(module.file, module.module_def).decls.to_vec();

		for entry in decls {
			let kind = db.defs().key(entry.id).kind;
			let sig_errors: Vec<SigError> =
				db.signature(entry.id).errors.to_vec();
			for err in sig_errors {
				error_count += 1;
				eprintln!("error: {file_label}: {}", format_sig_error(db, err));
			}

			if matches!(
				kind,
				DefKind::Function | DefKind::Const | DefKind::Global
			) {
				let diags = db.check_body(entry.id).diagnostics.to_vec();
				for diag in diags {
					error_count += 1;
					let span = db.parse(module.file).ast.expr_span(diag.expr);
					let snippet =
						span.extract_str(db.file_text(module.file)).to_string();
					eprintln!(
						"error: {file_label}: {} (at `{snippet}`)",
						format_body_error(db, diag.kind)
					);
				}
			}
		}
	}

	error_count
}

fn format_sig_error(db: &Database, err: SigError) -> String {
	match err {
		SigError::UnresolvedTypeName(sym) => {
			let name = db.strings().resolve(sym).unwrap_or("?");
			format!("unresolved type `{name}`")
		}
		SigError::AmbiguousTypeName(sym) => {
			let name = db.strings().resolve(sym).unwrap_or("?");
			format!("ambiguous type `{name}`")
		}
		SigError::CyclicTypeAlias(_) => "cyclic type alias".to_string(),
		SigError::NotAType(_) => "item is not a type".to_string(),
		SigError::MissingTypeAnnotation => {
			"missing type annotation".to_string()
		}
	}
}

fn format_body_error(db: &Database, kind: BodyErrorKind) -> String {
	match kind {
		BodyErrorKind::UnresolvedName(sym) => {
			let name = db.strings().resolve(sym).unwrap_or("?");
			format!("unresolved name `{name}`")
		}
		BodyErrorKind::AmbiguousName(sym) => {
			let name = db.strings().resolve(sym).unwrap_or("?");
			format!("ambiguous name `{name}`")
		}
		BodyErrorKind::TypeMismatch { .. } => "type mismatch".to_string(),
		BodyErrorKind::NotCallable(_) => {
			"expression is not callable".to_string()
		}
		BodyErrorKind::WrongArgCount { expected, found } => {
			format!("wrong argument count: expected {expected}, found {found}")
		}
		BodyErrorKind::UnknownField { field, .. } => {
			let name = db.strings().resolve(field).unwrap_or("?");
			format!("unknown field `{name}`")
		}
		BodyErrorKind::UnknownMethod { method, .. } => {
			let name = db.strings().resolve(method).unwrap_or("?");
			format!("unknown method `{name}`")
		}
		BodyErrorKind::AmbiguousMethod { method, .. } => {
			let name = db.strings().resolve(method).unwrap_or("?");
			format!("ambiguous method `{name}`")
		}
		BodyErrorKind::UnknownStructField { field, .. } => {
			let name = db.strings().resolve(field).unwrap_or("?");
			format!("unknown struct field `{name}`")
		}
	}
}

fn finish_cache_and_stats(
	db: &mut Database,
	cache_path: &Path,
	loaded_entries: usize,
	show_stats: bool,
) {
	let saved = db.save_cache_file(cache_path, CacheConfig::default());
	if show_stats {
		let s = db.stats();
		match saved {
			Ok(c) => {
				eprintln!(
					"incremental stats: parses={} signatures={} bodies={} lowerings={} cutoffs={} cache_loaded={} cache_saved={} cache_bytes={} cache={}",
					s.parse_runs,
					s.signature_runs,
					s.check_body_runs,
					s.lower_function_runs,
					s.early_cutoffs,
					loaded_entries,
					c.entries_saved,
					c.bytes_written,
					cache_path.display()
				);
			}
			Err(err) => {
				eprintln!(
					"warning: failed to save incremental cache '{}': {err}",
					cache_path.display()
				);
			}
		}
	}
}

pub fn cmd_check_incremental(
	project_dir: &vfs::AbsolutePath,
	cache: Option<&str>,
	show_stats: bool,
) {
	let cache_path = resolve_cache_path(cache);
	let mut db = Database::new();
	let loaded = db.load_cache_file(&cache_path);

	let pkg = match load_package(&mut db, &vfs::NativeFileSource, project_dir) {
		Ok(pkg) => pkg,
		Err(_) => {
			eprintln!(
				"error: '{}' is not a wx project (no readable `wx.json`/`entry`)",
				project_dir.as_str()
			);
			std::process::exit(1);
		}
	};

	let errors = check_package(&mut db, pkg);
	finish_cache_and_stats(&mut db, &cache_path, loaded, show_stats);

	if errors > 0 {
		let noun = if errors == 1 { "error" } else { "errors" };
		eprintln!("error: aborting due to {errors} previous {noun}");
		std::process::exit(1);
	}
	println!("No errors found.");
}

pub fn cmd_build_incremental(
	project_dir: &vfs::AbsolutePath,
	output: Option<&str>,
	default_stem: &str,
	cache: Option<&str>,
	show_stats: bool,
) {
	let cache_path = resolve_cache_path(cache);
	let mut db = Database::new();
	let loaded = db.load_cache_file(&cache_path);

	let pkg = match load_package(&mut db, &vfs::NativeFileSource, project_dir) {
		Ok(pkg) => pkg,
		Err(_) => {
			eprintln!(
				"error: '{}' is not a wx project (no readable `wx.json`/`entry`)",
				project_dir.as_str()
			);
			std::process::exit(1);
		}
	};

	let errors = check_package(&mut db, pkg);
	if errors > 0 {
		finish_cache_and_stats(&mut db, &cache_path, loaded, show_stats);
		let noun = if errors == 1 { "error" } else { "errors" };
		eprintln!("error: aborting due to {errors} previous {noun}");
		std::process::exit(1);
	}

	let Ok(bytecode) = db.emit_wasm(pkg, Some(mir::inline::Policy::DEFAULT))
	else {
		finish_cache_and_stats(&mut db, &cache_path, loaded, show_stats);
		eprintln!("error: WebAssembly code generation failed");
		std::process::exit(1);
	};

	finish_cache_and_stats(&mut db, &cache_path, loaded, show_stats);

	if output == Some("-") {
		std::io::stdout().write_all(&bytecode).unwrap();
		return;
	}

	let out_path = match output {
		Some(path) => path.to_string(),
		None => format!("{default_stem}.wasm"),
	};
	if let Err(error) = fs::write(&out_path, &bytecode) {
		eprintln!("error: could not write '{out_path}': {error}");
		std::process::exit(1);
	}
	eprintln!("Wrote {} bytes to {out_path}", bytecode.len());
}
