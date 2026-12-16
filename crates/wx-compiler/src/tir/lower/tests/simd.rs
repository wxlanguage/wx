//! Wasm SIMD through core's `simd` module: vector types over `v128`, their
//! construction and lanes, operators, and loads and stores in any memory.

use super::*;

/// The dot product `examples/simd_dot` exports, over a memory that is not
/// the module's first, against a scalar sum on the host. Lengths that leave
/// no tail, a tail, and no vector at all.
#[test]
fn a_vectorized_dot_product_reads_any_memory() {
	let source = include_str!("../../../../../../examples/simd_dot/main.wx");
	for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
		let (mut store, instance) = instantiate_with_policy(source, policy);
		let memory = instance.get_memory(&mut store, "data").unwrap();
		let dot = instance
			.get_typed_func::<(u32, u32, u32), f32>(&mut store, "dot")
			.unwrap();
		let a: Vec<f32> = (0..11).map(|i| i as f32 * 0.5 - 1.0).collect();
		let b: Vec<f32> = (0..11).map(|i| 3.0 - i as f32).collect();
		let bytes = |values: &[f32]| -> Vec<u8> {
			values
				.iter()
				.flat_map(|value| value.to_le_bytes())
				.collect()
		};
		// `b` starts at an address no multiple of 16: lanes are aligned as
		// their lane, and a misaligned `v128.load` still reads.
		memory.write(&mut store, 64, &bytes(&a)).unwrap();
		memory.write(&mut store, 132, &bytes(&b)).unwrap();
		for len in [0, 3, 4, 8, 11] {
			let expected: f32 = a[..len]
				.chunks(4)
				.zip(b[..len].chunks(4))
				.map(|(a, b)| a.iter().zip(b).map(|(a, b)| a * b).sum::<f32>())
				.sum();
			let got = dot.call(&mut store, (64, 132, len as u32)).unwrap();
			assert!(
				(got - expected).abs() < 1e-4,
				"len {len}: {got} != {expected}"
			);
		}
		assert!(dot.call(&mut store, (64, 132, 12)).is_ok());
	}
}

/// `new` puts argument `i` in lane `i` and `lanes` reads them back, for
/// constant lanes (one `v128.const`), runtime lanes (a splat and replaced
/// lanes) and both mixed; a narrow lane reads back with its own sign.
#[test]
fn new_and_lanes_round_trip_every_shape() {
	let source = r#"
		func constant() -> (i32, i32, i32, i32) {
			local v = i32x4::new(1, -2, 3, -4);
			v.extract_lanes()
		}
		func runtime(a: f32, b: f32) -> (f32, f32, f32, f32) {
			f32x4::new(a, b, b, a).extract_lanes()
		}
		func mixed(x: u16) -> (u16, u16, u16) {
			local (a, b, .., c) =
				u16x8::new(x, 2, 3, 4, 5, 6, 7, x).extract_lanes();
			(a, b, c)
		}
		func narrow(x: u8) -> (u8, i8) {
			local (a, ..) =
				u8x16::splat(x).extract_lanes();
			local s: i8x16 = intrinsics::transmute(u8x16::splat(x));
			local (b, ..) = s.extract_lanes();
			(a, b)
		}
		func wide(x: i64) -> (i64, i64) {
			i64x2::new(x, -x).extract_lanes()
		}
		export {
			constant as "constant",
			runtime as "runtime",
			mixed as "mixed",
			narrow as "narrow",
			wide as "wide",
		}
	"#;
	for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
		let (mut store, instance) = instantiate_with_policy(source, policy);
		let constant = instance
			.get_typed_func::<(), (i32, i32, i32, i32)>(&mut store, "constant")
			.unwrap();
		assert_eq!(constant.call(&mut store, ()).unwrap(), (1, -2, 3, -4));
		let runtime = instance
			.get_typed_func::<(f32, f32), (f32, f32, f32, f32)>(
				&mut store, "runtime",
			)
			.unwrap();
		assert_eq!(
			runtime.call(&mut store, (1.5, -2.0)).unwrap(),
			(1.5, -2.0, -2.0, 1.5)
		);
		let mixed = instance
			.get_typed_func::<u32, (u32, u32, u32)>(&mut store, "mixed")
			.unwrap();
		assert_eq!(mixed.call(&mut store, 65535).unwrap(), (65535, 2, 65535));
		let narrow = instance
			.get_typed_func::<u32, (u32, i32)>(&mut store, "narrow")
			.unwrap();
		assert_eq!(narrow.call(&mut store, 255).unwrap(), (255, -1));
		assert_eq!(narrow.call(&mut store, 7).unwrap(), (7, 7));
		let wide = instance
			.get_typed_func::<i64, (i64, i64)>(&mut store, "wide")
			.unwrap();
		assert_eq!(
			wide.call(&mut store, i64::MAX).unwrap(),
			(i64::MAX, -i64::MAX)
		);
	}
}

/// The compiler answers `Vector` and `Lane` from the vector type: a lane's
/// vector, its lane count, and its lanes as a tuple, through a generic
/// lane as well as named directly.
#[test]
fn the_compiler_answers_vector_and_lane() {
	let source = r#"
		func lanes<T: Lane::{ Vector: Vector::{ const LANES: u32 } }>() -> u32 {
			T::Vector::LANES
		}
		func count() -> u32 {
			lanes::<T = u8>() * 1000 + lanes::<T = i16>() * 100
				+ lanes::<T = f32>() * 10 + <u64x2 as Vector>::LANES
		}
		func splat<T: Lane>(x: T) -> T::Vector {
			T::Vector::splat(x)
		}
		func split(lanes: <i16x8 as Vector>::Lanes) -> (i16, i16, i16, i16, i16, i16, i16, i16) {
			lanes
		}
		func round_trip(x: u16) -> u16 {
			local (.., last) = splat(x).extract_lanes();
			last
		}
		func shapes(x: i16) -> i16 {
			local (a, .., b) = split(<i16 as Lane>::Vector::new(1, 2, 3, 4, 5, 6, 7, 8).extract_lanes());
			x + a + b
		}
		export { count as "count", round_trip as "round_trip", shapes as "shapes" }
	"#;
	let (mut store, instance) = instantiate(source);
	let count = instance
		.get_typed_func::<(), u32>(&mut store, "count")
		.unwrap();
	assert_eq!(count.call(&mut store, ()).unwrap(), 16_000 + 800 + 40 + 2);
	let round_trip = instance
		.get_typed_func::<u32, u32>(&mut store, "round_trip")
		.unwrap();
	assert_eq!(round_trip.call(&mut store, 65535).unwrap(), 65535);
	let shapes = instance
		.get_typed_func::<i32, i32>(&mut store, "shapes")
		.unwrap();
	assert_eq!(shapes.call(&mut store, 100).unwrap(), 109);
}

/// Each operator is its shape's instruction: integer lanes wrap, unsigned
/// lanes share the signed instruction, and bitwise operators are `v128`'s.
#[test]
fn operators_are_lane_wise_instructions() {
	let source = r#"
		func ints(a: i32, b: i32) -> (i32, i32, i32, i32) {
			local x = i32x4::new(a, b, a, b);
			local y = i32x4::splat(3);
			local (p, ..) = (x + y).extract_lanes();
			local (_, q, ..) = (x * y).extract_lanes();
			local (_, _, r, ..) = (-x).extract_lanes();
			local (.., s) = (x - y).abs().extract_lanes();
			(p, q, r, s)
		}
		func wrapping(a: u8) -> u8 {
			local (x, ..) =
				(u8x16::splat(a) + u8x16::splat(200)).extract_lanes();
			x
		}
		func unsigned(a: u32) -> u32 {
			local (x, ..) = (u32x4::splat(a) * u32x4::splat(2)).extract_lanes();
			x
		}
		func bits(a: i16) -> (i16, i16, i16, i16) {
			local x = i16x8::splat(a);
			local m = i16x8::splat(0x0F0F);
			local (p, ..) = (x & m).extract_lanes();
			local (q, ..) = (x | m).extract_lanes();
			local (r, ..) = (x ^ m).extract_lanes();
			local (s, ..) = (^x).extract_lanes();
			(p, q, r, s)
		}
		func floats(a: f64, b: f64) -> (f64, f64, f64, f64) {
			local x = f64x2::new(a, b);
			local y = f64x2::new(b, a);
			local (lo, ..) = x.min(y).extract_lanes();
			local (.., hi) = x.max(y).extract_lanes();
			local (q, ..) = (x / y).extract_lanes();
			local (r, ..) = x.abs().sqrt().extract_lanes();
			(lo, hi, q, r)
		}
		export {
			ints as "ints",
			wrapping as "wrapping",
			unsigned as "unsigned",
			bits as "bits",
			floats as "floats",
		}
	"#;
	for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
		let (mut store, instance) = instantiate_with_policy(source, policy);
		let ints = instance
			.get_typed_func::<(i32, i32), (i32, i32, i32, i32)>(
				&mut store, "ints",
			)
			.unwrap();
		assert_eq!(ints.call(&mut store, (5, -7)).unwrap(), (8, -21, -5, 10));
		assert_eq!(
			ints.call(&mut store, (i32::MAX, 0)).unwrap(),
			(i32::MIN + 2, 0, -i32::MAX, 3)
		);
		let wrapping = instance
			.get_typed_func::<u32, u32>(&mut store, "wrapping")
			.unwrap();
		assert_eq!(wrapping.call(&mut store, 100).unwrap(), 44);
		let unsigned = instance
			.get_typed_func::<u32, u32>(&mut store, "unsigned")
			.unwrap();
		assert_eq!(unsigned.call(&mut store, 0x8000_0001).unwrap(), 2);
		let bits = instance
			.get_typed_func::<i32, (i32, i32, i32, i32)>(&mut store, "bits")
			.unwrap();
		let a: i16 = 0x3355;
		assert_eq!(
			bits.call(&mut store, a.into()).unwrap(),
			(
				(a & 0x0F0F).into(),
				(a | 0x0F0F).into(),
				(a ^ 0x0F0F).into(),
				(!a).into()
			)
		);
		let floats = instance
			.get_typed_func::<(f64, f64), (f64, f64, f64, f64)>(
				&mut store, "floats",
			)
			.unwrap();
		assert_eq!(
			floats.call(&mut store, (-16.0, 4.0)).unwrap(),
			(-16.0, 4.0, -4.0, 4.0)
		);
	}
}

/// A vector is loaded and stored as one value, through any memory, at the
/// layout of its lanes' array; `v128` is sized with its own alignment.
#[test]
fn vectors_are_loaded_and_stored_in_place() {
	let source = r#"
		#[memory_limits{ min_pages = 1 }]
		memory heap: u32;
		#[memory_limits{ min_pages = 1 }]
		memory wide: u64;
		struct Pair(tag: u8, bits: v128);
		// Doubles `len` floats at `at` in place, a vector at a time, and the
		// tail one at a time.
		func double(at: u64, len: u64) {
			local values: wide::*[f32] = ptr::slice_from_parts(
				intrinsics::transmute::<From = u64, Into = wide::*f32>(at),
				len,
			);
			// TODO(borrow-bindings 5.3): a `&mut` result instead.
			local (vectors, tail): (wide::*[f32x4], wide::*[f32]) =
				intrinsics::transmute_copy(&values.as_vectors());
			loop (i: u64 = 0) {
				if (i == vectors.len()) { break };
				vectors[i] = vectors[i] * f32x4::splat(2.0);
				i + 1
			};
			loop (i: u64 = 0) {
				if (i == tail.len()) { break };
				tail[i] = tail[i] * 2.0;
				i + 1
			};
		}
		func layout() -> (u32, u32, u32, u32) {
			(
				<f32x4 as Sized>::SIZE,
				<f32x4 as Sized>::ALIGN,
				<v128 as Sized>::ALIGN,
				<Pair as Sized>::SIZE,
			)
		}
		export {
			double as "double",
			layout as "layout",
			heap as "heap",
			wide as "wide",
		}
	"#;
	for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
		let (mut store, instance) = instantiate_with_policy(source, policy);
		let memory = instance.get_memory(&mut store, "wide").unwrap();
		let values: Vec<f32> = (0..7).map(|i| i as f32 + 0.25).collect();
		let bytes: Vec<u8> = values
			.iter()
			.flat_map(|value| value.to_le_bytes())
			.collect();
		memory.write(&mut store, 4, &bytes).unwrap();
		let double = instance
			.get_typed_func::<(u64, u64), ()>(&mut store, "double")
			.unwrap();
		double.call(&mut store, (4, 7)).unwrap();
		let mut read = vec![0; bytes.len()];
		memory.read(&store, 4, &mut read).unwrap();
		let doubled: Vec<f32> = read
			.chunks(4)
			.map(|bytes| f32::from_le_bytes(bytes.try_into().unwrap()))
			.collect();
		let expected: Vec<f32> =
			values.iter().map(|value| value * 2.0).collect();
		assert_eq!(doubled, expected);
		let layout = instance
			.get_typed_func::<(), (u32, u32, u32, u32)>(&mut store, "layout")
			.unwrap();
		assert_eq!(layout.call(&mut store, ()).unwrap(), (16, 4, 16, 32));
	}
}

/// An operation a shape has no instruction for has no impl: `u8x16` has no
/// multiplication, and none is emulated.
#[test]
fn a_missing_instruction_is_a_missing_impl() {
	let source = r#"
		func square(x: u8x16) -> u8x16 { x * x }
	"#;
	let mut strings = crate::symbols::Keyword::create_interner();
	let graph =
		crate::tir::signatures::tests::source_graph(source, &mut strings);
	let sema = crate::tir::check(&graph, &mut strings);
	crate::testing::DiagnosticView::new(
		"check",
		sema.diagnostics(),
		&graph.files,
	)
	.assert_error_saying("u8x16");
}

/// A program with no vector type emits no SIMD instruction and no `v128`.
#[test]
fn a_program_without_vectors_has_no_simd_encoding() {
	let source = r#"
		func add(a: f32, b: f32) -> f32 { a + b }
		export { add as "add" }
	"#;
	let mut strings = crate::symbols::Keyword::create_interner();
	let graph =
		crate::tir::signatures::tests::source_graph(source, &mut strings);
	let mut sema = crate::tir::check(&graph, &mut strings);
	let mut mir = crate::tir::lower(&mut sema, &strings).unwrap();
	let bytes = crate::backend::emit(
		&mut mir,
		&strings,
		Some(opt::inline::Policy::DEFAULT),
	)
	.unwrap()
	.encode();
	let mut config = wasmtime::Config::new();
	config.wasm_relaxed_simd(false).wasm_simd(false);
	let engine = wasmtime::Engine::new(&config).unwrap();
	wasmtime::Module::new(&engine, &bytes)
		.expect("a module without vectors validates without SIMD");
}

/// `as_vectors` splits a slice in place without a bounds check: both parts
/// lie inside it by construction, so the optimized body cannot trap, and
/// the parts have the lengths a split at a multiple of the lanes gives.
#[test]
fn as_vectors_splits_without_a_bounds_check() {
	let source = r#"
		#[memory_limits{ min_pages = 1 }]
		memory heap: u32;
		func split(at: u32, len: u32) -> (u32, u32) {
			local values = ptr::slice_from_parts(
				intrinsics::transmute::<From = u32, Into = heap::*u16>(at),
				len,
			);
			local (&vectors, &tail) = values.as_vectors();
			(vectors.len(), tail.len())
		}
		export { split as "split" }
	"#;
	let mut strings = crate::symbols::Keyword::create_interner();
	let graph =
		crate::tir::signatures::tests::source_graph(source, &mut strings);
	let mut sema = crate::tir::check(&graph, &mut strings);
	let mut mir = crate::tir::lower(&mut sema, &strings).unwrap();
	let bytes = crate::backend::emit(
		&mut mir,
		&strings,
		Some(opt::inline::Policy::DEFAULT),
	)
	.unwrap()
	.encode();
	let export = mir
		.exports
		.iter()
		.find_map(|export| match export.item {
			crate::mir::Item::Function(id) => Some(id),
			_ => None,
		})
		.unwrap();
	let code = mir.functions[usize::from(export)].code().unwrap();
	assert!(
		!code
			.body
			.kinds()
			.iter()
			.any(|kind| matches!(kind, crate::mir::ExprKind::Unreachable)),
		"`as_vectors` checks bounds it cannot break"
	);

	let engine = wasmtime::Engine::default();
	let module = wasmtime::Module::new(&engine, &bytes).unwrap();
	let mut store = wasmtime::Store::new(&engine, ());
	let instance = wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
	let split = instance
		.get_typed_func::<(u32, u32), (u32, u32)>(&mut store, "split")
		.unwrap();
	for (len, parts) in [(0, (0, 0)), (7, (0, 7)), (8, (1, 0)), (19, (2, 3))] {
		assert_eq!(split.call(&mut store, (64, len)).unwrap(), parts);
	}
}

/// `extract_lane` and `replace_lane` infer their constant lane index from a
/// singleton `const L` argument, erase the zero-sized parameter in Wasm, and
/// emit the shape's signed/unsigned lane instructions.
#[test]
fn extract_and_replace_lane_use_singleton_const_arguments() {
	let source = r#"
		const TWO: int = 2;

		func generic_get<V: Vector, const L: int>(v: V, lane: const L) -> V::Lane
			where (const L >= 0, const L < V::LANES)
		{
			v.extract_lane(lane)
		}

		func materialize_lane<const L: int>(lane: const L) -> u32
			where (const L: u32)
		{
			lane
		}

		func floats(a: f32, b: f32, c: f32, d: f32, replacement: f32) -> (f32, f32, f32) {
			local v = f32x4::new(a, b, c, d);
			local v2 = v.replace_lane(1, replacement);
			(v2.extract_lane(1), generic_get(v2, TWO), v2.extract_lane(3))
		}

		func signed_and_unsigned_bytes(b: u8) -> (i8, u8) {
			local u = u8x16::splat(b);
			local s = intrinsics::transmute::<From = u8x16, Into = i8x16>(u);
			(s.extract_lane(15), u.extract_lane(15))
		}

		func erased_param(x: u32, lane: const 3) -> u32 {
			x + materialize_lane(lane)
		}

		export {
			floats as "floats",
			signed_and_unsigned_bytes as "bytes",
			erased_param as "erased_param",
		}
	"#;
	for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
		let (mut store, instance) = instantiate_with_policy(source, policy);
		let floats = instance
			.get_typed_func::<(f32, f32, f32, f32, f32), (f32, f32, f32)>(
				&mut store, "floats",
			)
			.unwrap();
		assert_eq!(
			floats.call(&mut store, (1.0, 2.0, 3.0, 4.0, 99.0)).unwrap(),
			(99.0, 3.0, 4.0)
		);
		let bytes = instance
			.get_typed_func::<u32, (i32, u32)>(&mut store, "bytes")
			.unwrap();
		assert_eq!(bytes.call(&mut store, 0xFE).unwrap(), (-2, 0xFE));
		// `lane: const 3` is zero-sized and erased from the Wasm signature:
		// `erased_param` takes only `(u32) -> u32`.
		let erased = instance
			.get_typed_func::<u32, u32>(&mut store, "erased_param")
			.unwrap();
		assert_eq!(erased.call(&mut store, 10).unwrap(), 13);
	}
}
