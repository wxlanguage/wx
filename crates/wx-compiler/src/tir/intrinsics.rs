//! Compiler implementations of core's `#[intrinsic]` functions.
//!
//! Names are interpreted only when an intrinsic's signature is built.
//! Checked calls retain their ordinary `FunctionIdx`; its implementation then
//! names one of these operations, without further name or package checks.
//! Core is maintained with the compiler: an unknown intrinsic is an invariant
//! failure, not a user-facing signature validation error.
//! Scalar variants identify individual supplied operations, including width
//! and signedness; they are not type-erased arithmetic categories.

use crate::mir;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Intrinsic {
	Trap,
	F32Neg,
	F64Neg,
	I32Eqz,
	F32Sqrt,
	F64Sqrt,
	F32Abs,
	F64Abs,
	F32Floor,
	F64Floor,
	F32Ceil,
	F64Ceil,
	F32Trunc,
	F64Trunc,
	F32Nearest,
	F64Nearest,
	I32Add,
	I64Add,
	F32Add,
	F64Add,
	I32Sub,
	I64Sub,
	F32Sub,
	F64Sub,
	I32Mul,
	I64Mul,
	F32Mul,
	F64Mul,
	I32DivS,
	I32DivU,
	I64DivS,
	I64DivU,
	F32Div,
	F64Div,
	I32RemS,
	I32RemU,
	I64RemS,
	I64RemU,
	I32BitAnd,
	I64BitAnd,
	I32BitOr,
	I64BitOr,
	I32BitXor,
	I64BitXor,
	I32Shl,
	I64Shl,
	I32ShrS,
	I32ShrU,
	I64ShrS,
	I64ShrU,
	I32Eq,
	I64Eq,
	F32Eq,
	F64Eq,
	I32Ne,
	I64Ne,
	F32Ne,
	F64Ne,
	I32LtS,
	I32LtU,
	I64LtS,
	I64LtU,
	F32Lt,
	F64Lt,
	I32LeS,
	I32LeU,
	I64LeS,
	I64LeU,
	F32Le,
	F64Le,
	I32GtS,
	I32GtU,
	I64GtS,
	I64GtU,
	F32Gt,
	F64Gt,
	I32GeS,
	I32GeU,
	I64GeS,
	I64GeU,
	F32Ge,
	F64Ge,
	F32Min,
	F64Min,
	F32Max,
	F64Max,
	F32Copysign,
	F64Copysign,
	I64ExtendI32S,
	I64ExtendI32U,
	I32WrapI64,
	F32ConvertI32,
	F32ConvertU32,
	F32ConvertI64,
	F32ConvertU64,
	F64ConvertI32,
	F64ConvertU32,
	F64ConvertI64,
	F64ConvertU64,
	I32TruncF32,
	U32TruncF32,
	I32TruncF64,
	U32TruncF64,
	I64TruncF32,
	U64TruncF32,
	I64TruncF64,
	U64TruncF64,
	F64PromoteF32,
	F32DemoteF64,
	I32ReinterpretF32,
	F32ReinterpretI32,
	I64ReinterpretF64,
	F64ReinterpretI64,
	MemoryGrow,
	MemorySize,
	MemoryFill,
	MemoryCopy,
	GlobalGet,
	GlobalSet,
	Transmute,
	/// A SIMD instruction, named in core after it (`f32x4_add`); its
	/// signedness, where it has one, is the name's.
	SimdUnary(mir::SimdUnaryOp),
	SimdBinary(mir::SimdBinaryOp),
	/// `vector_new<V>(lanes)`, `vector_extract_lanes<V>(vector)` and
	/// `vector_splat<V>(lane)`: their shape is `V`'s lanes.
	VectorNew,
	VectorExtractLanes,
	VectorSplat,
}

impl Intrinsic {
	/// Only for a core function marked `#[intrinsic]`; never to classify
	/// an ordinary declaration by its name.
	pub(super) fn from_core_name(name: &str) -> Option<Self> {
		Some(match name {
			"trap" => Self::Trap,
			"f32_neg" => Self::F32Neg,
			"f64_neg" => Self::F64Neg,
			"i32_eqz" => Self::I32Eqz,
			"f32_sqrt" => Self::F32Sqrt,
			"f64_sqrt" => Self::F64Sqrt,
			"f32_abs" => Self::F32Abs,
			"f64_abs" => Self::F64Abs,
			"f32_floor" => Self::F32Floor,
			"f64_floor" => Self::F64Floor,
			"f32_ceil" => Self::F32Ceil,
			"f64_ceil" => Self::F64Ceil,
			"f32_trunc" => Self::F32Trunc,
			"f64_trunc" => Self::F64Trunc,
			"f32_nearest" => Self::F32Nearest,
			"f64_nearest" => Self::F64Nearest,
			"i32_add" => Self::I32Add,
			"i64_add" => Self::I64Add,
			"f32_add" => Self::F32Add,
			"f64_add" => Self::F64Add,
			"i32_sub" => Self::I32Sub,
			"i64_sub" => Self::I64Sub,
			"f32_sub" => Self::F32Sub,
			"f64_sub" => Self::F64Sub,
			"i32_mul" => Self::I32Mul,
			"i64_mul" => Self::I64Mul,
			"f32_mul" => Self::F32Mul,
			"f64_mul" => Self::F64Mul,
			"i32_div" => Self::I32DivS,
			"u32_div" => Self::I32DivU,
			"i64_div" => Self::I64DivS,
			"u64_div" => Self::I64DivU,
			"f32_div" => Self::F32Div,
			"f64_div" => Self::F64Div,
			"i32_rem" => Self::I32RemS,
			"u32_rem" => Self::I32RemU,
			"i64_rem" => Self::I64RemS,
			"u64_rem" => Self::I64RemU,
			"i32_bitand" => Self::I32BitAnd,
			"i64_bitand" => Self::I64BitAnd,
			"i32_bitor" => Self::I32BitOr,
			"i64_bitor" => Self::I64BitOr,
			"i32_bitxor" => Self::I32BitXor,
			"i64_bitxor" => Self::I64BitXor,
			"i32_shl" => Self::I32Shl,
			"i64_shl" => Self::I64Shl,
			"i32_shr" => Self::I32ShrS,
			"u32_shr" => Self::I32ShrU,
			"i64_shr" => Self::I64ShrS,
			"u64_shr" => Self::I64ShrU,
			"i32_eq" => Self::I32Eq,
			"i64_eq" => Self::I64Eq,
			"f32_eq" => Self::F32Eq,
			"f64_eq" => Self::F64Eq,
			"i32_ne" => Self::I32Ne,
			"i64_ne" => Self::I64Ne,
			"f32_ne" => Self::F32Ne,
			"f64_ne" => Self::F64Ne,
			"i32_lt" => Self::I32LtS,
			"u32_lt" => Self::I32LtU,
			"i64_lt" => Self::I64LtS,
			"u64_lt" => Self::I64LtU,
			"f32_lt" => Self::F32Lt,
			"f64_lt" => Self::F64Lt,
			"i32_le" => Self::I32LeS,
			"u32_le" => Self::I32LeU,
			"i64_le" => Self::I64LeS,
			"u64_le" => Self::I64LeU,
			"f32_le" => Self::F32Le,
			"f64_le" => Self::F64Le,
			"i32_gt" => Self::I32GtS,
			"u32_gt" => Self::I32GtU,
			"i64_gt" => Self::I64GtS,
			"u64_gt" => Self::I64GtU,
			"f32_gt" => Self::F32Gt,
			"f64_gt" => Self::F64Gt,
			"i32_ge" => Self::I32GeS,
			"u32_ge" => Self::I32GeU,
			"i64_ge" => Self::I64GeS,
			"u64_ge" => Self::I64GeU,
			"f32_ge" => Self::F32Ge,
			"f64_ge" => Self::F64Ge,
			"f32_min" => Self::F32Min,
			"f64_min" => Self::F64Min,
			"f32_max" => Self::F32Max,
			"f64_max" => Self::F64Max,
			"f32_copysign" => Self::F32Copysign,
			"f64_copysign" => Self::F64Copysign,
			"i64_extend_i32" => Self::I64ExtendI32S,
			"u64_extend_u32" => Self::I64ExtendI32U,
			"i32_wrap_i64" => Self::I32WrapI64,
			"f32_convert_i32" => Self::F32ConvertI32,
			"f32_convert_u32" => Self::F32ConvertU32,
			"f32_convert_i64" => Self::F32ConvertI64,
			"f32_convert_u64" => Self::F32ConvertU64,
			"f64_convert_i32" => Self::F64ConvertI32,
			"f64_convert_u32" => Self::F64ConvertU32,
			"f64_convert_i64" => Self::F64ConvertI64,
			"f64_convert_u64" => Self::F64ConvertU64,
			"i32_trunc_f32" => Self::I32TruncF32,
			"u32_trunc_f32" => Self::U32TruncF32,
			"i32_trunc_f64" => Self::I32TruncF64,
			"u32_trunc_f64" => Self::U32TruncF64,
			"i64_trunc_f32" => Self::I64TruncF32,
			"u64_trunc_f32" => Self::U64TruncF32,
			"i64_trunc_f64" => Self::I64TruncF64,
			"u64_trunc_f64" => Self::U64TruncF64,
			"f64_promote_f32" => Self::F64PromoteF32,
			"f32_demote_f64" => Self::F32DemoteF64,
			"i32_reinterpret_f32" => Self::I32ReinterpretF32,
			"f32_reinterpret_i32" => Self::F32ReinterpretI32,
			"i64_reinterpret_f64" => Self::I64ReinterpretF64,
			"f64_reinterpret_i64" => Self::F64ReinterpretI64,
			"memory_grow" => Self::MemoryGrow,
			"memory_size" => Self::MemorySize,
			"memory_fill" => Self::MemoryFill,
			"memory_copy" => Self::MemoryCopy,
			"global_get" => Self::GlobalGet,
			"global_set" => Self::GlobalSet,
			"transmute" => Self::Transmute,
			"vector_new" => Self::VectorNew,
			"vector_extract_lanes" => Self::VectorExtractLanes,
			"vector_splat" => Self::VectorSplat,
			_ => return Self::simd(name),
		})
	}

	/// A SIMD instruction's intrinsic: `v128_` and its bitwise operation,
	/// or a shape (`f32x4_`) and its operation.
	fn simd(name: &str) -> Option<Self> {
		use mir::{Shape, SimdBinaryOp as B, SimdUnaryOp as U};
		let (prefix, operation) = name.split_once('_')?;
		if prefix == "v128" {
			return Some(match operation {
				"not" => Self::SimdUnary(U::Not),
				"and" => Self::SimdBinary(B::And),
				"or" => Self::SimdBinary(B::Or),
				"xor" => Self::SimdBinary(B::Xor),
				_ => return None,
			});
		}
		let shape = match prefix {
			"i8x16" => Shape::I8x16,
			"i16x8" => Shape::I16x8,
			"i32x4" => Shape::I32x4,
			"i64x2" => Shape::I64x2,
			"f32x4" => Shape::F32x4,
			"f64x2" => Shape::F64x2,
			_ => return None,
		};
		let intrinsic = match operation {
			"neg" => Self::SimdUnary(U::Neg(shape)),
			"abs" => Self::SimdUnary(U::Abs(shape)),
			"sqrt" => Self::SimdUnary(U::Sqrt(shape)),
			"add" => Self::SimdBinary(B::Add(shape)),
			"sub" => Self::SimdBinary(B::Sub(shape)),
			"mul" => Self::SimdBinary(B::Mul(shape)),
			"div" => Self::SimdBinary(B::Div(shape)),
			"min" => Self::SimdBinary(B::Min(shape)),
			"max" => Self::SimdBinary(B::Max(shape)),
			_ => return None,
		};
		let exists = match intrinsic {
			Self::SimdUnary(op) => op.is_instruction(),
			Self::SimdBinary(op) => op.is_instruction(),
			_ => unreachable!("a SIMD intrinsic is an operation"),
		};
		exists.then_some(intrinsic)
	}
}

#[cfg(test)]
mod tests {
	use super::Intrinsic;
	use crate::tir::decls::{Declarations, FunctionIdx};
	use crate::tir::resolutions::NameResolutions;

	#[test]
	fn core_intrinsics_have_distinct_operations() {
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph("", &mut strings);
		let mut diagnostics = Vec::new();
		let mut resolutions = NameResolutions::default();
		let (decls, _) = Declarations::build(
			&graph.packages,
			&graph.asts,
			&graph.files,
			&mut strings,
			&mut diagnostics,
			&mut resolutions,
			graph.core_package,
			graph.root_package,
		);
		assert!(diagnostics.is_empty(), "{diagnostics:#?}");
		let mut seen = Vec::new();
		for index in 0..decls.functions.len() {
			let function = FunctionIdx::new(u32::try_from(index).unwrap());
			if !decls.is_intrinsic(function) {
				continue;
			}
			assert_eq!(
				decls.package_id(decls.functions[index].loc),
				graph.core_package
			);
			let name = strings.resolve(decls.name(function).inner).unwrap();
			let intrinsic = Intrinsic::from_core_name(name)
				.unwrap_or_else(|| panic!("unmapped intrinsic `{name}`"));
			assert!(
				!seen.contains(&intrinsic),
				"intrinsic `{name}` shares its operation {intrinsic:?}"
			);
			seen.push(intrinsic);
		}
		assert!(!seen.is_empty(), "core must declare intrinsics");
	}
}
