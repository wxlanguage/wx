//! In-memory incremental LSP analysis powered by `wx_compiler::incremental::Database`.
//!
//! Keeps one persistent `Database` alive across edits so `core/` and unchanged
//! files are never re-parsed, and editing one function body only re-checks that
//! function while siblings and callers stay Green.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use codespan_reporting::diagnostic::LabelStyle;
use tower_lsp_server::ls_types::{
	Diagnostic as LspDiagnostic, DiagnosticSeverity, Position, Range,
};
use wx_compiler::diagnostics::TextSpan;
use wx_compiler::incremental::{
	BodyErrorKind, Database, DefKind, DefNameKey, FileKey, ModuleTreeError,
	SigError, load_package,
};
use wx_compiler::vfs::AbsolutePath;

use crate::convert::{byte_offset_to_utf16_offset, severity_to_lsp};
use crate::diagnostics::AnalysisResult;
use crate::documents::{OpenDocument, OverlayFileSource};
use crate::trace::Trace;

/// Persistent in-memory incremental workspace owned by `ServerState`.
pub(crate) struct IncrementalWorkspace {
	db: Database,
}

impl IncrementalWorkspace {
	pub(crate) fn new() -> Self {
		Self {
			db: Database::new(),
		}
	}

	#[cfg(test)]
	pub(crate) fn stats(&self) -> wx_compiler::incremental::QueryStats {
		self.db.stats()
	}

	/// Synchronizes `root` against `open_documents` + disk and returns LSP
	/// diagnostics for all local files reached by `root`.
	pub(crate) fn analyze_root(
		&mut self,
		open_documents: &HashMap<PathBuf, OpenDocument>,
		root: &Path,
		trace: &mut Trace,
	) -> Result<AnalysisResult, ()> {
		let root_str = root.to_str().ok_or(())?;
		let abs_root = AbsolutePath::new(root_str);
		let overlay = OverlayFileSource::new(open_documents);

		let pkg = trace
			.step("load", |_| load_package(&mut self.db, &overlay, &abs_root))
			.map_err(|_| ())?;

		let mut diagnostics_by_file: HashMap<PathBuf, Vec<LspDiagnostic>> =
			HashMap::new();
		let mut owned_files: HashSet<PathBuf> = HashSet::new();

		let (modules, tree_errors) = trace.step("module_tree", |_| {
			let tree = self.db.package_module_tree(pkg);
			(tree.modules.to_vec(), tree.errors.to_vec())
		});

		for err in tree_errors {
			let (in_file, message) = match err {
				ModuleTreeError::FileNotFound { decl, in_file, .. } => {
					let name = def_display_name(&self.db, decl);
					(
						in_file,
						format!("module file not found for `mod {name};`"),
					)
				}
				ModuleTreeError::AmbiguousModuleFile {
					decl, in_file, ..
				} => {
					let name = def_display_name(&self.db, decl);
					(
						in_file,
						format!("ambiguous module file for `mod {name};`"),
					)
				}
				ModuleTreeError::NestedModuleDeclaration { decl, in_file } => {
					let name = def_display_name(&self.db, decl);
					(
						in_file,
						format!(
							"nested external module declaration `mod {name};` is not supported"
						),
					)
				}
			};
			if let FileKey::Local(path) = self.db.files().key(in_file) {
				diagnostics_by_file
					.entry(PathBuf::from(path.as_str()))
					.or_default()
					.push(lsp_error(Range::default(), message));
			}
		}

		trace.step("check", |_| {
			for module in modules {
				let FileKey::Local(file_path) =
					self.db.files().key(module.file)
				else {
					continue;
				};
				let path_buf = PathBuf::from(file_path.as_str());
				owned_files.insert(path_buf.clone());

				let file_diags =
					diagnostics_by_file.entry(path_buf).or_default();

				// 1. Parse diagnostics (only re-parses if this file changed).
				let parse_diags =
					self.db.parse(module.file).diagnostics.clone();
				if !parse_diags.is_empty() {
					let source = self.db.file_text(module.file).to_string();
					for d in parse_diags {
						let range = d
							.labels
							.iter()
							.find(|l| l.style == LabelStyle::Primary)
							.or_else(|| d.labels.first())
							.map(|l| {
								byte_range_to_lsp_range(
									&source,
									l.range.start,
									l.range.end,
								)
							})
							.unwrap_or_default();
						let severity = severity_to_lsp(d.severity);
						file_diags.push(LspDiagnostic {
							range,
							severity: Some(severity),
							code: d.code.map(
								tower_lsp_server::ls_types::NumberOrString::String,
							),
							source: Some("wx".to_string()),
							message: d.message,
							..Default::default()
						});
					}
				}

				// 2. Per-item signatures and body checks.
				let decls = self
					.db
					.file_decls(module.file, module.module_def)
					.decls
					.to_vec();

				let mut cached_source: Option<String> = None;
				for entry in decls {
					let kind = self.db.defs().key(entry.id).kind;
					let sig_errors =
						self.db.signature(entry.id).errors.to_vec();
					for err in sig_errors {
						file_diags.push(lsp_error(
							Range::default(),
							format_sig_error(&self.db, err),
						));
					}

					if matches!(
						kind,
						DefKind::Function | DefKind::Const | DefKind::Global
					) {
						let diags =
							self.db.check_body(entry.id).diagnostics.to_vec();
						if !diags.is_empty() {
							let source =
								cached_source.get_or_insert_with(|| {
									self.db.file_text(module.file).to_string()
								});
							for diag in diags {
								let span: TextSpan = self
									.db
									.parse(module.file)
									.ast
									.expr_span(diag.expr);
								let range = byte_range_to_lsp_range(
									source,
									usize::from(span.start),
									usize::from(span.end),
								);
								file_diags.push(lsp_error(
									range,
									format_body_error(&self.db, diag.kind),
								));
							}
						}
					}
				}
			}
		});

		Ok(AnalysisResult {
			diagnostics_by_file,
			owned_files,
		})
	}
}

fn lsp_error(range: Range, message: String) -> LspDiagnostic {
	LspDiagnostic {
		range,
		severity: Some(DiagnosticSeverity::ERROR),
		source: Some("wx".to_string()),
		message,
		..Default::default()
	}
}

fn def_display_name(
	db: &Database,
	def: wx_compiler::incremental::DefId,
) -> String {
	match db.defs().key(def).name {
		DefNameKey::Named(sym) => {
			db.strings().resolve(sym).unwrap_or("?").to_string()
		}
		_ => "?".to_string(),
	}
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

fn byte_offset_to_position(source: &str, offset: usize) -> Position {
	let clamped = offset.min(source.len());
	let prefix = &source[..clamped];
	let line = prefix.bytes().filter(|&b| b == b'\n').count() as u32;
	let line_start = prefix.rfind('\n').map_or(0, |i| i + 1);
	let character =
		byte_offset_to_utf16_offset(&source[line_start..clamped]) as u32;
	Position { line, character }
}

fn byte_range_to_lsp_range(source: &str, start: usize, end: usize) -> Range {
	Range {
		start: byte_offset_to_position(source, start),
		end: byte_offset_to_position(source, end),
	}
}

#[cfg(test)]
mod tests {
	use std::time::Instant;

	use super::*;
	use crate::state::{AnalysisEngine, ServerState, compute_refresh};
	use wx_compiler::incremental::QueryStats;

	fn incremental_state() -> ServerState {
		ServerState {
			engine: AnalysisEngine::Incremental(Box::new(
				IncrementalWorkspace::new(),
			)),
			..Default::default()
		}
	}

	fn stats_of(state: &ServerState) -> QueryStats {
		match &state.engine {
			AnalysisEngine::Incremental(ws) => ws.stats(),
			AnalysisEngine::Legacy => unreachable!(),
		}
	}

	#[test]
	fn incremental_lsp_refresh_publishes_diagnostics_and_skips_unchanged_items_on_keystrokes()
	 {
		let dir = std::env::temp_dir()
			.join(format!("wx-lsp-inc-test-{}", std::process::id()));
		let _ = std::fs::remove_dir_all(&dir);
		std::fs::create_dir_all(&dir).unwrap();
		std::fs::write(dir.join("wx.json"), r#"{ "entry": "main.wx" }"#)
			.unwrap();
		let main_path = dir.join("main.wx");
		let helper_path = dir.join("helper.wx");
		std::fs::write(
			&main_path,
			"mod helper;\npub func caller() -> i32 { helper::work(1) }\n",
		)
		.unwrap();
		std::fs::write(
			&helper_path,
			"pub func work(x: i32) -> i32 { x + 1 }\npub func sibling() -> i32 { 42 }\n",
		)
		.unwrap();

		let mut state = incremental_state();
		state.open_documents.insert(
			helper_path.clone(),
			OpenDocument {
				text: "pub func work(x: i32) -> i32 { x + 1 }\npub func sibling() -> i32 { 42 }\n"
					.to_string(),
				version: 1,
			},
		);

		let mut trace = Trace::new("didOpen", None);
		let pubs = compute_refresh(&mut state, &helper_path, &mut trace);
		for (_, diags) in &pubs {
			assert!(
				diags.is_empty(),
				"expected clean initial check: {diags:?}"
			);
		}
		let after_open = stats_of(&state);

		// Keystroke edit: introduce a type mismatch inside `work` only.
		let broken = "pub func work(x: i32) -> i32 {\n\tlocal bad: i64 = x;\n\tx + 1\n}\npub func sibling() -> i32 { 42 }\n";
		state.open_documents.insert(
			helper_path.clone(),
			OpenDocument {
				text: broken.to_string(),
				version: 2,
			},
		);
		let mut trace = Trace::new("didChange", None);
		let pubs = compute_refresh(&mut state, &helper_path, &mut trace);
		let helper_diags = pubs
			.iter()
			.find(|(p, _)| p == &helper_path)
			.map(|(_, d)| d.as_slice())
			.unwrap_or(&[]);
		assert_eq!(helper_diags.len(), 1);
		assert_eq!(helper_diags[0].message, "type mismatch");
		assert_eq!(helper_diags[0].range.start.line, 1);

		// ONLY `helper.wx` re-parsed (+1), ONLY `work` re-checked (+1)!
		// `core/`, `main.wx`, `caller`, and `sibling` all stayed Green.
		let after_edit = stats_of(&state);
		assert_eq!(after_edit.parse_runs, after_open.parse_runs + 1);
		assert_eq!(after_edit.signature_runs, after_open.signature_runs);
		assert_eq!(after_edit.check_body_runs, after_open.check_body_runs + 1);

		// Keystroke fix: error clears cleanly.
		let fixed = "pub func work(x: i32) -> i32 {\n\tlocal ok: i32 = x;\n\tok + 1\n}\npub func sibling() -> i32 { 42 }\n";
		state.open_documents.insert(
			helper_path.clone(),
			OpenDocument {
				text: fixed.to_string(),
				version: 3,
			},
		);
		let mut trace = Trace::new("didChange", None);
		let pubs = compute_refresh(&mut state, &helper_path, &mut trace);
		let helper_diags = pubs
			.iter()
			.find(|(p, _)| p == &helper_path)
			.map(|(_, d)| d.as_slice())
			.unwrap_or(&[]);
		assert!(helper_diags.is_empty());

		let _ = std::fs::remove_dir_all(&dir);
	}

	#[test]
	#[ignore = "manual timing benchmark; run in release mode"]
	fn profile_incremental_vs_legacy_lsp_keystroke_refresh() {
		let dir = std::env::temp_dir()
			.join(format!("wx-lsp-bench-{}", std::process::id()));
		let _ = std::fs::remove_dir_all(&dir);
		std::fs::create_dir_all(&dir).unwrap();
		std::fs::write(dir.join("wx.json"), r#"{ "entry": "main.wx" }"#)
			.unwrap();

		let num_mods = 20;
		let fns_per_mod = 15;
		for m in 0..num_mods {
			let mut src = String::new();
			for i in 0..fns_per_mod {
				src.push_str(&format!(
					"pub func f{i}(x: i32) -> i32 {{ local a: i32 = x + {i}; local b: i32 = a * 3; b - {m} }}\n"
				));
			}
			std::fs::write(dir.join(format!("m{m}.wx")), src).unwrap();
		}
		let mut main_src = String::new();
		for m in 0..num_mods {
			main_src.push_str(&format!("mod m{m};\n"));
		}
		let calls: Vec<String> = (0..num_mods)
			.flat_map(|m| {
				(0..fns_per_mod).map(move |i| format!("m{m}::f{i}(x)"))
			})
			.collect();
		main_src.push_str(&format!(
			"pub func run(x: i32) -> i32 {{ {} }}\n",
			calls.join(" + ")
		));
		std::fs::write(dir.join("main.wx"), main_src).unwrap();

		let m0_path = dir.join("m0.wx");
		let make_m0 = |k: usize| {
			let mut src = format!(
				"pub func f0(x: i32) -> i32 {{ local a: i32 = x + {k}; local b: i32 = a * 3; b }}\n"
			);
			for i in 1..fns_per_mod {
				src.push_str(&format!(
					"pub func f{i}(x: i32) -> i32 {{ local a: i32 = x + {i}; local b: i32 = a * 3; b - 0 }}\n"
				));
			}
			src
		};

		let mut leg_state = ServerState::default();
		let mut inc_state = incremental_state();
		// Warm up both states once.
		for st in [&mut leg_state, &mut inc_state] {
			st.open_documents.insert(
				m0_path.clone(),
				OpenDocument {
					text: make_m0(0),
					version: 1,
				},
			);
			let mut trace = Trace::new("didOpen", None);
			let _ = compute_refresh(st, &m0_path, &mut trace);
		}

		let mut leg_samples = Vec::new();
		let mut inc_samples = Vec::new();
		for k in 1..=30 {
			let text = make_m0(k);
			leg_state.open_documents.insert(
				m0_path.clone(),
				OpenDocument {
					text: text.clone(),
					version: k as i32 + 1,
				},
			);
			let t0 = Instant::now();
			let mut trace = Trace::new("didChange", None);
			let _ = compute_refresh(&mut leg_state, &m0_path, &mut trace);
			leg_samples.push(t0.elapsed().as_secs_f64() * 1e6);

			inc_state.open_documents.insert(
				m0_path.clone(),
				OpenDocument {
					text,
					version: k as i32 + 1,
				},
			);
			let t0 = Instant::now();
			let mut trace = Trace::new("didChange", None);
			let _ = compute_refresh(&mut inc_state, &m0_path, &mut trace);
			inc_samples.push(t0.elapsed().as_secs_f64() * 1e6);
		}
		leg_samples.sort_by(|a, b| a.total_cmp(b));
		inc_samples.sort_by(|a, b| a.total_cmp(b));
		let leg_med = leg_samples[leg_samples.len() / 2];
		let inc_med = inc_samples[inc_samples.len() / 2];
		println!(
			"20-module / 301-fn LSP keystroke refresh: legacy={leg_med:.1} us, incremental={inc_med:.1} us, speedup={:.1}x",
			leg_med / inc_med
		);

		let _ = std::fs::remove_dir_all(&dir);
	}
}
