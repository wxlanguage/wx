//! Isolate Wasm binary encoding from loading, checking, optimization and emission.
//! Run with `cargo bench -p wx-compiler --bench encode`.

use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::time::{Duration, Instant};

use wx_compiler::codegen::WasmModule;
use wx_compiler::diagnostics::Diagnostics as _;
use wx_compiler::{backend, mir, symbols, tir, vfs};

struct Counting;
static COUNTING: AtomicBool = AtomicBool::new(false);
static ALLOCATIONS: AtomicUsize = AtomicUsize::new(0);
static REQUESTED: AtomicUsize = AtomicUsize::new(0);

unsafe impl GlobalAlloc for Counting {
	unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
		if COUNTING.load(Relaxed) {
			ALLOCATIONS.fetch_add(1, Relaxed);
			REQUESTED.fetch_add(layout.size(), Relaxed);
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
			ALLOCATIONS.fetch_add(1, Relaxed);
			REQUESTED.fetch_add(size, Relaxed);
		}
		unsafe { System.realloc(pointer, layout, size) }
	}
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

fn compile(
	path: vfs::AbsolutePath,
	files: &impl vfs::FileSource,
) -> WasmModule {
	let mut strings = symbols::Keyword::create_interner();
	let unit = vfs::open_manifest(path, files, &mut strings).unwrap();
	assert!(!unit.collect_diagnostics().has_errors());
	let mut sema = tir::check(&unit, &mut strings);
	assert!(!sema.diagnostics().has_errors());
	let mut mir = tir::lower(&mut sema, &strings).unwrap();
	backend::emit(&mut mir, &strings, Some(mir::inline::Policy::DEFAULT))
		.unwrap()
}

fn synthetic(functions: usize) -> WasmModule {
	let mut source = String::new();
	for n in 0..functions {
		source.push_str(&format!(
			"func f{n}(x: u32) -> u32 {{ (x + {n}) * (x + 3) }}\n\
			 export f{n};\n"
		));
	}
	let files = vfs::VirtualFileSource::new(std::collections::HashMap::from([
		(
			vfs::AbsolutePath::new("/wx.json"),
			r#"{ "entry": "main.wx" }"#.into(),
		),
		(vfs::AbsolutePath::new("/main.wx"), source),
	]));
	compile(vfs::AbsolutePath::new("/"), &files)
}

fn measure(name: &str, module: &WasmModule) {
	let reference = module.encode();
	let mut hash = 0xcbf29ce484222325u64;
	for &byte in &reference {
		hash = (hash ^ u64::from(byte)).wrapping_mul(0x100000001b3);
	}
	ALLOCATIONS.store(0, Relaxed);
	REQUESTED.store(0, Relaxed);
	COUNTING.store(true, Relaxed);
	let bytes = module.encode();
	COUNTING.store(false, Relaxed);
	assert_eq!(bytes, reference);
	let allocations = ALLOCATIONS.load(Relaxed);
	let requested = REQUESTED.load(Relaxed);

	let budget = Instant::now();
	let mut best = Duration::MAX;
	let mut runs = 0;
	while runs < 100 || budget.elapsed() < Duration::from_millis(300) {
		let start = Instant::now();
		let bytes = black_box(module.encode());
		best = best.min(start.elapsed());
		drop(bytes);
		runs += 1;
	}
	println!(
		"{name:<16} {:>10.2} {allocations:>10} {requested:>12} {:>10} {hash:016x}",
		best.as_secs_f64() * 1e6,
		reference.len(),
	);
}

fn main() {
	println!(
		"{:<16} {:>10} {:>10} {:>12} {:>10} hash",
		"module", "encode µs", "allocs", "requested B", "wasm B",
	);
	for count in [1, 512] {
		measure(&format!("functions/{count}"), &synthetic(count));
	}
	for name in ["ipv4", "wasi_wc"] {
		let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
			.join("../../examples")
			.join(name)
			.canonicalize()
			.unwrap();
		measure(
			name,
			&compile(
				vfs::AbsolutePath::new(path.to_string_lossy().into_owned()),
				&vfs::NativeFileSource,
			),
		);
	}
}
