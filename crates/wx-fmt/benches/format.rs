//! Format pre-parsed repository sources, excluding parsing and file I/O.
//! Run with `cargo bench -p wx-fmt --bench format`.
use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::time::{Duration, Instant};

use wx_compiler::ast::{Keyword, Parser};
use wx_compiler::vfs::{FileOrigin, Files};
use wx_fmt::{RendererConfig, format};

struct Counting;
static COUNTING: AtomicBool = AtomicBool::new(false);
static CALLS: AtomicUsize = AtomicUsize::new(0);
static BYTES: AtomicUsize = AtomicUsize::new(0);

unsafe impl GlobalAlloc for Counting {
	unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
		if COUNTING.load(Relaxed) {
			CALLS.fetch_add(1, Relaxed);
			BYTES.fetch_add(layout.size(), Relaxed);
		}
		unsafe { System.alloc(layout) }
	}

	unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
		unsafe { System.dealloc(pointer, layout) }
	}

	unsafe fn realloc(
		&self,
		pointer: *mut u8,
		layout: Layout,
		size: usize,
	) -> *mut u8 {
		if COUNTING.load(Relaxed) {
			CALLS.fetch_add(1, Relaxed);
			BYTES.fetch_add(size, Relaxed);
		}
		unsafe { System.realloc(pointer, layout, size) }
	}
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

fn main() {
	let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
	let mut directories: Vec<_> =
		["crates/wx-compiler/core", "examples", "doom"]
			.iter()
			.map(|directory| root.join(directory))
			.collect();
	let mut sources = Vec::new();
	while let Some(directory) = directories.pop() {
		let Ok(entries) = std::fs::read_dir(directory) else {
			continue;
		};
		for entry in entries {
			let path = entry.unwrap().path();
			if path.is_dir() {
				directories.push(path);
			} else if path.extension().is_some_and(|ext| ext == "wx") {
				let source = std::fs::read_to_string(&path).unwrap();
				sources.push((path, source));
			}
		}
	}
	sources.sort();
	let mut files = Files::new();
	let mut strings = Keyword::create_interner();
	let inputs: Vec<_> = sources
		.iter()
		.filter_map(|(path, source)| {
			let id = files
				.add(
					path.display().to_string(),
					source.clone(),
					FileOrigin::Local,
				)
				.unwrap();
			let parsed = Parser::parse(id, &files, &mut strings);
			if !parsed.diagnostics.is_empty() {
				eprintln!(
					"skipping source with parse diagnostics: {}",
					path.display()
				);
				return None;
			}
			Some((source, parsed))
		})
		.collect();
	let run = || {
		let mut hash = 0xcbf29ce484222325u64;
		let mut bytes = 0;
		for (source, parsed) in &inputs {
			let output = format(
				black_box(&parsed.ast),
				&parsed.comments,
				&strings,
				source,
				RendererConfig::default(),
			);
			bytes += output.len();
			black_box(&output);
			// Outside the timed path; verifies exact before/after output.
			for byte in output.bytes() {
				hash = (hash ^ u64::from(byte)).wrapping_mul(0x100000001b3);
			}
		}
		(bytes, hash)
	};
	COUNTING.store(true, Relaxed);
	let (bytes, hash) = run();
	COUNTING.store(false, Relaxed);
	println!(
		"{} files; {bytes} output bytes; hash {hash:016x}; {} allocation/reallocation calls; {} requested bytes",
		inputs.len(),
		CALLS.load(Relaxed),
		BYTES.load(Relaxed),
	);
	let mut samples = Vec::new();
	for iteration in 0..120 {
		let start = Instant::now();
		for (source, parsed) in &inputs {
			black_box(format(
				black_box(&parsed.ast),
				&parsed.comments,
				&strings,
				source,
				RendererConfig::default(),
			));
		}
		if iteration >= 20 {
			samples.push(start.elapsed());
		}
	}
	samples.sort();
	let ms = |duration: Duration| duration.as_secs_f64() * 1e3;
	println!(
		"format only: median {:.3} ms; min {:.3} ms",
		ms(samples[samples.len() / 2]),
		ms(samples[0]),
	);
}
