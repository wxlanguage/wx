//! Manual request benchmarks over an already checked snapshot. Run alone:
//! `CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS=true cargo test -p wx-lsp --release profile_signature_help -- --ignored --nocapture`
use std::hint::black_box;
use std::time::Instant;

use super::*;

/// Run with the same optimized-test command as `profile_signature_help`,
/// substituting `profile_local_completion` for the filter.
#[test]
#[ignore = "manual timing benchmark; run in release mode"]
fn profile_local_completion() {
	for count in [16, 128, 512, 2048] {
		for shadowed in [false, true] {
			let mut source = String::from("func caller() -> u32 {\n");
			for index in 0..count {
				let index = if shadowed { 0 } else { index };
				source.push_str(&format!("local v{index}: u32 = 1;\n"));
			}
			source.push_str("v0\n}\n");
			let root = PathBuf::from("/profile/main.wx");
			let (mut state, dir) = analyzed(&root, &source);
			let snapshot = &state.cached[&dir];
			assert!(!snapshot.compilation.has_errors());
			assert!(!snapshot.sema.diagnostics().has_errors());
			let file = file_id_for(snapshot, &root);
			let offset = source.rfind("v0").unwrap() + 1;
			let params = tower_lsp_server::ls_types::CompletionParams {
				text_document_position: TextDocumentPositionParams {
					text_document: TextDocumentIdentifier {
						uri: Uri::from_file_path(root).unwrap(),
					},
					position: byte_to_position(
						&snapshot.compilation.files,
						file,
						offset,
					)
					.unwrap(),
				},
				work_done_progress_params: Default::default(),
				partial_result_params: Default::default(),
				context: None,
			};
			let Some(tower_lsp_server::ls_types::CompletionResponse::Array(
				items,
			)) = crate::completion::completion(&mut state, &params)
			else {
				panic!("completion should list locals")
			};
			assert_eq!(
				items
					.iter()
					.filter(|item| item.label.starts_with('v'))
					.count(),
				if shadowed { 1 } else { count },
			);
			let mut samples = Vec::new();
			for iteration in 0..80 {
				let start = Instant::now();
				black_box(crate::completion::completion(
					black_box(&mut state),
					black_box(&params),
				));
				if iteration >= 20 {
					samples.push(start.elapsed());
				}
			}
			samples.sort();
			println!(
				"{count} locals, shadowed={shadowed}: median {:.2} us; min {:.2} us",
				samples[samples.len() / 2].as_secs_f64() * 1e6,
				samples[0].as_secs_f64() * 1e6,
			);
		}
	}
}

#[test]
#[ignore = "manual timing benchmark; run in release mode"]
fn profile_signature_help() {
	for count in [128, 512, 2048] {
		for comments in [false, true] {
			let mut source = String::from(SIGNATURE_FUNCTIONS);
			source.push_str("func caller() -> u32 {\n");
			for _ in 0..count {
				if comments {
					source.push_str(
						"// An unrelated call with its own comment.\n",
					);
				}
				source.push_str("local _ = pair(1, 2);\n");
			}
			source.push_str("pair(3, 4)\n}\n");
			let root = PathBuf::from("/profile/main.wx");
			let (mut state, dir) = analyzed(&root, &source);
			assert!(!state.cached[&dir].compilation.has_errors());
			assert!(!state.cached[&dir].sema.diagnostics().has_errors());
			let params = tower_lsp_server::ls_types::SignatureHelpParams {
				text_document_position_params: TextDocumentPositionParams {
					text_document: TextDocumentIdentifier {
						uri: Uri::from_file_path(root).unwrap(),
					},
					position: position_of(&source, "4)", 0),
				},
				work_done_progress_params: Default::default(),
				context: None,
			};
			let help =
				crate::signature_help::signature_help(&mut state, &params)
					.unwrap();
			assert_eq!(help.active_parameter, Some(1));
			assert_eq!(
				help.signatures[0].label,
				"func pair(first: u32, second: u32) -> u32",
			);
			let mut samples = Vec::new();
			for iteration in 0..80 {
				let start = Instant::now();
				let help = crate::signature_help::signature_help(
					black_box(&mut state),
					black_box(&params),
				);
				black_box(help);
				if iteration >= 20 {
					samples.push(start.elapsed());
				}
			}
			samples.sort();
			println!(
				"{count} preceding calls, comments={comments}: median {:.2} us; min {:.2} us",
				samples[samples.len() / 2].as_secs_f64() * 1e6,
				samples[0].as_secs_f64() * 1e6,
			);
		}
	}
	for example in ["ipv4", "wasi_wc"] {
		let root = Path::new(env!("CARGO_MANIFEST_DIR"))
			.join("../../examples")
			.join(example)
			.join("main.wx")
			.canonicalize()
			.unwrap();
		let source = std::fs::read_to_string(&root).unwrap();
		let (mut state, dir) = analyzed(&root, &source);
		let snapshot = &state.cached[&dir];
		let file = file_id_for(snapshot, &root);
		let ast = snapshot.compilation.ast(file);
		let positions: Vec<_> = (0..ast.exprs.kinds.len())
			.rev()
			.filter_map(|index| {
				let wx_compiler::ast::Expression::Call { arguments, .. } =
					ast.expr(wx_compiler::ast::ExprId::new(index as u32))
				else {
					return None;
				};
				byte_to_position(
					&snapshot.compilation.files,
					file,
					usize::from(ast.arguments_span(arguments).start) + 1,
				)
			})
			.collect();
		let params = positions
			.into_iter()
			.map(|position| tower_lsp_server::ls_types::SignatureHelpParams {
				text_document_position_params: TextDocumentPositionParams {
					text_document: TextDocumentIdentifier {
						uri: Uri::from_file_path(&root).unwrap(),
					},
					position,
				},
				work_done_progress_params: Default::default(),
				context: None,
			})
			.find(|params| {
				crate::signature_help::signature_help(&mut state, params)
					.is_some()
			})
			.expect("example has a callable with signature help");
		let mut samples = Vec::new();
		for iteration in 0..80 {
			let start = Instant::now();
			black_box(crate::signature_help::signature_help(
				black_box(&mut state),
				black_box(&params),
			));
			if iteration >= 20 {
				samples.push(start.elapsed());
			}
		}
		samples.sort();
		println!(
			"{example}: median {:.2} us; min {:.2} us",
			samples[samples.len() / 2].as_secs_f64() * 1e6,
			samples[0].as_secs_f64() * 1e6,
		);
	}
}
