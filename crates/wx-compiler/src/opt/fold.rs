//! Constant folding and sound algebraic simplification for `opt::Function`.
//!
//! Every fold preserves exact WebAssembly semantics:
//! - `I32` constants stay sign-extended in `NodeKind::Int(i64)`.
//! - `F32` constants keep their 32-bit IEEE 754 pattern zero-extended in
//!   `NodeKind::Float(u64)`.
//! - Integer shifts mask their shift count modulo bit width.
//! - Trapping ops (`DivS`/`DivU`/`RemS`/`RemU`, `TruncS`/`TruncU`) only fold
//!   when guaranteed not to trap; trapping cases stay as `Effect::Trapping`.
//!   A division by a constant that rules out a trap is a pure node, so it
//!   is shared and placed like any other computation.
//! - Floating-point folds respect `-0.0` and Wasm `min`/`max`/`nearest` rules
//!   and avoid fabricating or altering NaN payloads.

use smallvec::SmallVec;

use super::{Function, NodeId, NodeKind};
use crate::mir::{BinaryOp, CompareOp, ConvertOp, LaneRead, Shape, UnaryOp};
use crate::wasm::ScalarType;

impl Function {
	/// Build and simplify a pure unary node.
	pub(super) fn fold_unary(
		&mut self,
		op: UnaryOp,
		value: NodeId,
		ty: ScalarType,
	) -> NodeId {
		let value = self.resolve(value);
		match (op, self.kind(value)) {
			(UnaryOp::Eqz, NodeKind::Int(v)) => {
				return self.node(NodeKind::Int(i64::from(v == 0)), ty);
			}
			(UnaryOp::Eqz, NodeKind::Compare(cmp, lhs, rhs)) => {
				if let Some(inverted) = invert_compare(cmp, self.ty(lhs)) {
					return self.fold_compare(inverted, lhs, rhs);
				}
			}
			(UnaryOp::Eqz, NodeKind::Unary(UnaryOp::Eqz, inner))
				if self.is_bool(inner) =>
			{
				return self.resolve(inner);
			}
			(
				UnaryOp::Clz
				| UnaryOp::Ctz
				| UnaryOp::Popcnt
				| UnaryOp::SignExtend8
				| UnaryOp::SignExtend16
				| UnaryOp::SignExtend32,
				NodeKind::Int(v),
			) => {
				return self.node(NodeKind::Int(eval_int_unary(op, ty, v)), ty);
			}
			(UnaryOp::Neg, NodeKind::Float(bits)) => {
				return self.node(NodeKind::Float(bits ^ sign_bit(ty)), ty);
			}
			(UnaryOp::Neg, NodeKind::Unary(UnaryOp::Neg, inner)) => {
				return self.resolve(inner);
			}
			(UnaryOp::Abs, NodeKind::Float(bits)) => {
				return self.node(NodeKind::Float(bits & !sign_bit(ty)), ty);
			}
			(UnaryOp::Abs, NodeKind::Unary(UnaryOp::Abs, _)) => {
				return value;
			}
			(
				UnaryOp::Sqrt
				| UnaryOp::Floor
				| UnaryOp::Ceil
				| UnaryOp::Trunc
				| UnaryOp::Nearest,
				NodeKind::Float(bits),
			) => {
				if let Some(folded) = eval_float_unary(op, ty, bits) {
					return self.node(NodeKind::Float(folded), ty);
				}
			}
			_ => {}
		}
		self.node(NodeKind::Unary(op, value), ty)
	}

	/// Build and simplify a binary node of an op that cannot trap. A
	/// division becomes pure only through `fold_trapping_binary`.
	pub(super) fn fold_binary(
		&mut self,
		op: BinaryOp,
		lhs: NodeId,
		rhs: NodeId,
		ty: ScalarType,
	) -> NodeId {
		debug_assert!(
			!op.can_trap(),
			"trapping ops go through fold_trapping_binary"
		);
		let lhs = self.resolve(lhs);
		let rhs = self.resolve(rhs);
		match (self.kind(lhs), self.kind(rhs)) {
			(NodeKind::Int(a), NodeKind::Int(b)) => {
				let folded = eval_int_binary(op, ty, a, b);
				return self.node(NodeKind::Int(folded), ty);
			}
			(NodeKind::Float(a), NodeKind::Float(b)) => {
				if let Some(folded) = eval_float_binary(op, ty, a, b) {
					return self.node(NodeKind::Float(folded), ty);
				}
			}
			_ => {}
		}

		if is_integer(ty) {
			if let Some(simplified) = self.simplify_int_binary(op, lhs, rhs, ty)
			{
				return simplified;
			}
		} else if op == BinaryOp::Copysign && lhs == rhs {
			return lhs;
		}

		self.node(NodeKind::Binary(op, lhs, rhs), ty)
	}

	/// Build a trapping integer binary op (`DivS`/`DivU`/`RemS`/`RemU`) as a
	/// pure value when its operands rule out a trap, simplified where
	/// possible. Returns `None` if the trapping effect must be kept.
	///
	/// Only the operands' own values count, never facts of the path that
	/// reaches the op (`if d != 0 { x / d }`): a pure node is interned and
	/// placed freely, so it could be shared with, or moved before, a
	/// division the path does not guard.
	pub(super) fn fold_trapping_binary(
		&mut self,
		op: BinaryOp,
		lhs: NodeId,
		rhs: NodeId,
		ty: ScalarType,
	) -> Option<NodeId> {
		debug_assert!(op.can_trap());
		let lhs = self.resolve(lhs);
		let rhs = self.resolve(rhs);
		match (self.kind(lhs), self.kind(rhs)) {
			(NodeKind::Int(a), NodeKind::Int(b)) => {
				let folded = eval_int_div_rem(op, ty, a, b)?;
				Some(self.node(NodeKind::Int(folded), ty))
			}
			(_, NodeKind::Int(1)) => match op {
				BinaryOp::DivS | BinaryOp::DivU => Some(lhs),
				BinaryOp::RemS | BinaryOp::RemU => {
					Some(self.node(NodeKind::Int(0), ty))
				}
				_ => None,
			},
			// `rem_s` by -1 is 0 for every dividend, `MIN` included: unlike
			// `div_s`, Wasm defines it without a trap.
			(_, NodeKind::Int(-1)) if op == BinaryOp::RemS => {
				Some(self.node(NodeKind::Int(0), ty))
			}
			// Any other constant divisor traps only at 0, and `div_s` also
			// at -1 (`MIN / -1` overflows).
			(_, NodeKind::Int(divisor))
				if divisor != 0 && !(op == BinaryOp::DivS && divisor == -1) =>
			{
				Some(self.node(NodeKind::Binary(op, lhs, rhs), ty))
			}
			_ => None,
		}
	}

	/// Build and simplify a comparison node (always `ScalarType::I32`).
	pub(super) fn fold_compare(
		&mut self,
		op: CompareOp,
		lhs: NodeId,
		rhs: NodeId,
	) -> NodeId {
		let lhs = self.resolve(lhs);
		let rhs = self.resolve(rhs);
		let operand_ty = self.ty(lhs);
		match (self.kind(lhs), self.kind(rhs)) {
			(NodeKind::Int(a), NodeKind::Int(b)) => {
				let result = eval_int_compare(op, operand_ty, a, b);
				return self
					.node(NodeKind::Int(i64::from(result)), ScalarType::I32);
			}
			(NodeKind::Float(a), NodeKind::Float(b)) => {
				let result = eval_float_compare(op, operand_ty, a, b);
				return self
					.node(NodeKind::Int(i64::from(result)), ScalarType::I32);
			}
			_ => {}
		}

		// A constant operand goes on the right, so the rules below see one
		// order: `0 < x` is `x > 0`.
		let (op, lhs, rhs) = match (self.kind(lhs), self.kind(rhs)) {
			(NodeKind::Int(_) | NodeKind::Float(_), _) => {
				(swap_compare(op), rhs, lhs)
			}
			_ => (op, lhs, rhs),
		};

		if is_integer(operand_ty) && lhs == rhs {
			let result = matches!(
				op,
				CompareOp::Eq
					| CompareOp::LeS
					| CompareOp::LeU
					| CompareOp::GeS
					| CompareOp::GeU
			);
			return self
				.node(NodeKind::Int(i64::from(result)), ScalarType::I32);
		}

		// Integer comparisons with a constant that reduce to something
		// cheaper. An `Eqz` node is `i32`; codegen picks `i32.eqz` or
		// `i64.eqz` from the operand.
		if is_integer(operand_ty)
			&& let NodeKind::Int(constant) = self.kind(rhs)
		{
			use CompareOp::*;
			let x_is_bool = self.is_bool(lhs);
			match (op, constant) {
				// No unsigned value is below 0, and every one is at least 0.
				(LtU, 0) | (GeU, 0) => {
					let result = op == GeU;
					return self.node(
						NodeKind::Int(i64::from(result)),
						ScalarType::I32,
					);
				}
				// The only unsigned value at most 0, or below 1, is 0.
				(Eq, 0) | (LeU, 0) | (LtU, 1) => {
					return self.fold_unary(UnaryOp::Eqz, lhs, ScalarType::I32);
				}
				// A boolean is nonzero exactly when it is 1.
				(Ne, 0) | (GtU, 0) | (GeU, 1) | (Eq, 1) if x_is_bool => {
					return lhs;
				}
				(Ne, 1) if x_is_bool => {
					return self.fold_unary(UnaryOp::Eqz, lhs, ScalarType::I32);
				}
				// "Nonzero" in one form, `x != 0`, so later rules (a branch
				// on it, a boolean known through it) see one shape.
				(GtU, 0) | (GeU, 1) => {
					let zero = self.node(NodeKind::Int(0), operand_ty);
					return self.node(
						NodeKind::Compare(Ne, lhs, zero),
						ScalarType::I32,
					);
				}
				_ => {}
			}
		}

		self.node(NodeKind::Compare(op, lhs, rhs), ScalarType::I32)
	}

	/// Build and simplify a non-trapping conversion node.
	pub(super) fn fold_convert(
		&mut self,
		op: ConvertOp,
		value: NodeId,
		ty: ScalarType,
	) -> NodeId {
		debug_assert!(
			!op.can_trap(),
			"trapping conversions go through fold_trapping_convert"
		);
		let value = self.resolve(value);
		let from_ty = self.ty(value);
		if op == ConvertOp::Reinterpret
			&& let NodeKind::Convert(ConvertOp::Reinterpret, inner) =
				self.kind(value)
			&& self.ty(inner) == ty
		{
			return self.resolve(inner);
		}
		if let Some(kind) = eval_convert(op, from_ty, ty, self.kind(value)) {
			return self.node(kind, ty);
		}
		self.node(NodeKind::Convert(op, value), ty)
	}

	/// Try to fold a trapping float-to-int conversion (`TruncS`/`TruncU`)
	/// when the constant operand is strictly within Wasm's non-trapping range.
	pub(super) fn fold_trapping_convert(
		&mut self,
		op: ConvertOp,
		value: NodeId,
		ty: ScalarType,
	) -> Option<NodeId> {
		debug_assert!(op.can_trap());
		let value = self.resolve(value);
		let NodeKind::Float(bits) = self.kind(value) else {
			return None;
		};
		let folded = eval_float_trunc(op, self.ty(value), ty, bits)?;
		Some(self.node(NodeKind::Int(folded), ty))
	}

	/// Build and simplify a lane read. A vector built from lanes
	/// (`VectorNew`, `Splat`) is read without building it, exactly as the
	/// instructions would: a lane keeps its low bits and is extended as the
	/// read says, whatever the value put in (a narrow scalar need not be
	/// canonical: `transmute` does not normalize). Constant lanes are read
	/// as bytes, in any shape; a runtime lane only in its own width.
	pub(super) fn fold_extract_lane(
		&mut self,
		read: LaneRead,
		lane: u8,
		vector: NodeId,
		ty: ScalarType,
	) -> NodeId {
		let vector = self.resolve(vector);
		if let Some((shape, lanes)) = self.built_lanes(vector) {
			if let Some(bytes) = self.constant_bytes(shape, &lanes) {
				return self.node(read_constant(read, lane, &bytes), ty);
			}
			// A read of another width spans parts of several lanes.
			if read.shape().lane_size() == shape.lane_size() {
				let source = lanes[usize::from(lane)];
				return self.reread(shape, source, read, ty);
			}
		}
		self.node(NodeKind::ExtractLane(read, lane, vector), ty)
	}

	/// Build and simplify a vector of `lanes`: the vector they were all read
	/// from, in place and in its shape, is that vector; one value in every
	/// lane is its splat.
	pub(super) fn fold_vector_new(
		&mut self,
		shape: Shape,
		lanes: &[NodeId],
		ty: ScalarType,
	) -> NodeId {
		let lanes: SmallVec<[NodeId; 16]> =
			lanes.iter().map(|&lane| self.resolve(lane)).collect();
		if let NodeKind::ExtractLane(_, 0, source) = self.kind(lanes[0]) {
			let source = self.resolve(source);
			let in_place = lanes.iter().enumerate().all(|(at, &lane)| {
				matches!(
					self.kind(lane),
					NodeKind::ExtractLane(read, index, vector)
						if read.shape() == shape
							&& usize::from(index) == at
							&& self.resolve(vector) == source
				)
			});
			if in_place {
				return source;
			}
		}
		if lanes.iter().all(|&lane| lane == lanes[0]) {
			return self.node(NodeKind::Splat(shape, lanes[0]), ty);
		}
		let run = self.push_operands(&lanes);
		self.node(NodeKind::VectorNew(shape, run), ty)
	}

	/// The shape and the lanes `vector` was built from, if it was.
	fn built_lanes(
		&self,
		vector: NodeId,
	) -> Option<(Shape, SmallVec<[NodeId; 16]>)> {
		match self.kind(vector) {
			NodeKind::VectorNew(shape, lanes) => Some((
				shape,
				self.operands[lanes.range()]
					.iter()
					.map(|&lane| self.resolve(lane))
					.collect(),
			)),
			NodeKind::Splat(shape, value) => Some((
				shape,
				std::iter::repeat_n(
					self.resolve(value),
					usize::from(shape.lanes()),
				)
				.collect(),
			)),
			_ => None,
		}
	}

	/// The 16 bytes of a vector of `shape` built from `lanes`, if every lane
	/// is a constant: each lane's low bytes, lane 0 first.
	fn constant_bytes(
		&self,
		shape: Shape,
		lanes: &[NodeId],
	) -> Option<[u8; 16]> {
		let width = usize::from(shape.lane_size());
		let mut bytes = [0; 16];
		for (at, &lane) in lanes.iter().enumerate() {
			// An `I32` is sign-extended and an `F32` zero-extended into
			// their 64 bits; either way its low bytes are its own.
			let bits = match self.kind(lane) {
				NodeKind::Int(value) => value as u64,
				NodeKind::Float(bits) => bits,
				_ => return None,
			};
			bytes[at * width..][..width]
				.copy_from_slice(&bits.to_le_bytes()[..width]);
		}
		Some(bytes)
	}

	/// `source`, lane value of a vector of `shape`, as `read` reads it back
	/// at the lane's own width: a narrow lane extended as the read says, a
	/// lane of the other type of its width reinterpreted.
	fn reread(
		&mut self,
		shape: Shape,
		source: NodeId,
		read: LaneRead,
		ty: ScalarType,
	) -> NodeId {
		debug_assert_eq!(read.shape().lane_size(), shape.lane_size());
		let i32 = ScalarType::I32;
		let mask = |graph: &mut Self, mask| {
			let mask = graph.node(NodeKind::Int(mask), i32);
			graph.fold_binary(BinaryOp::And, source, mask, i32)
		};
		let sign_extend = |graph: &mut Self, shift| {
			let shift = graph.node(NodeKind::Int(shift), i32);
			let high = graph.fold_binary(BinaryOp::Shl, source, shift, i32);
			graph.fold_binary(BinaryOp::ShrS, high, shift, i32)
		};
		match (shape, read) {
			(Shape::I8x16, LaneRead::I8x16U) => mask(self, 0xFF),
			(Shape::I16x8, LaneRead::I16x8U) => mask(self, 0xFFFF),
			(Shape::I8x16, LaneRead::I8x16S) => sign_extend(self, 24),
			(Shape::I16x8, LaneRead::I16x8S) => sign_extend(self, 16),
			_ if read.shape() == shape => source,
			(Shape::I32x4, LaneRead::F32x4)
			| (Shape::F32x4, LaneRead::I32x4)
			| (Shape::I64x2, LaneRead::F64x2)
			| (Shape::F64x2, LaneRead::I64x2) => {
				self.fold_convert(ConvertOp::Reinterpret, source, ty)
			}
			_ => unreachable!("lanes of one width are one of these pairs"),
		}
	}

	/// Whether `node` is statically guaranteed to produce `0` or `1` (`I32`):
	/// a comparison, an `eqz`, or an `and`/`or` of such.
	pub(super) fn is_bool(&self, node: NodeId) -> bool {
		let node = self.resolve(node);
		match self.kind(node) {
			NodeKind::Compare(..) | NodeKind::Unary(UnaryOp::Eqz, _) => true,
			NodeKind::Binary(BinaryOp::And | BinaryOp::Or, lhs, rhs) => {
				self.ty(node) == ScalarType::I32
					&& self.is_bool(lhs)
					&& self.is_bool(rhs)
			}
			_ => false,
		}
	}

	fn simplify_int_binary(
		&mut self,
		op: BinaryOp,
		lhs: NodeId,
		rhs: NodeId,
		ty: ScalarType,
	) -> Option<NodeId> {
		let lhs_const = match self.kind(lhs) {
			NodeKind::Int(v) => Some(v),
			_ => None,
		};
		let rhs_const = match self.kind(rhs) {
			NodeKind::Int(v) => Some(v),
			_ => None,
		};
		let shift_mask = if ty == ScalarType::I32 { 31 } else { 63 };
		match op {
			BinaryOp::Add => {
				if rhs_const == Some(0) {
					return Some(lhs);
				}
				if lhs_const == Some(0) {
					return Some(rhs);
				}
			}
			BinaryOp::Sub => {
				if rhs_const == Some(0) {
					return Some(lhs);
				}
				if lhs == rhs {
					return Some(self.node(NodeKind::Int(0), ty));
				}
			}
			BinaryOp::Mul => {
				if rhs_const == Some(0) || lhs_const == Some(0) {
					return Some(self.node(NodeKind::Int(0), ty));
				}
				if rhs_const == Some(1) {
					return Some(lhs);
				}
				if lhs_const == Some(1) {
					return Some(rhs);
				}
			}
			BinaryOp::And => {
				if rhs_const == Some(0) || lhs_const == Some(0) {
					return Some(self.node(NodeKind::Int(0), ty));
				}
				if rhs_const == Some(-1) {
					return Some(lhs);
				}
				if lhs_const == Some(-1) {
					return Some(rhs);
				}
				if lhs == rhs {
					return Some(lhs);
				}
			}
			BinaryOp::Or => {
				if rhs_const == Some(0) {
					return Some(lhs);
				}
				if lhs_const == Some(0) {
					return Some(rhs);
				}
				if rhs_const == Some(-1) || lhs_const == Some(-1) {
					return Some(self.node(NodeKind::Int(-1), ty));
				}
				if lhs == rhs {
					return Some(lhs);
				}
			}
			BinaryOp::Xor => {
				if rhs_const == Some(0) {
					return Some(lhs);
				}
				if lhs_const == Some(0) {
					return Some(rhs);
				}
				if lhs == rhs {
					return Some(self.node(NodeKind::Int(0), ty));
				}
			}
			BinaryOp::Shl
			| BinaryOp::ShrS
			| BinaryOp::ShrU
			| BinaryOp::Rotl
			| BinaryOp::Rotr => {
				if let Some(b) = rhs_const
					&& (b as u32 & shift_mask) == 0
				{
					return Some(lhs);
				}
				if lhs_const == Some(0) {
					return Some(self.node(NodeKind::Int(0), ty));
				}
			}
			_ => {}
		}
		None
	}
}

/// Lane `lane` of the vector `bytes`, as `read` reads it: an `I32` lane
/// sign-extended into the node's `i64`, a narrow one extended as the read
/// says, a float lane as its bits.
fn read_constant(read: LaneRead, lane: u8, bytes: &[u8; 16]) -> NodeKind {
	let width = usize::from(read.shape().lane_size());
	let mut raw = [0; 8];
	raw[..width].copy_from_slice(&bytes[usize::from(lane) * width..][..width]);
	let raw = u64::from_le_bytes(raw);
	match read {
		LaneRead::I8x16S => NodeKind::Int(i64::from(raw as u8 as i8)),
		LaneRead::I16x8S => NodeKind::Int(i64::from(raw as u16 as i16)),
		LaneRead::I32x4 => NodeKind::Int(i64::from(raw as u32 as i32)),
		LaneRead::I8x16U | LaneRead::I16x8U | LaneRead::I64x2 => {
			NodeKind::Int(raw as i64)
		}
		LaneRead::F32x4 | LaneRead::F64x2 => NodeKind::Float(raw),
	}
}

fn is_integer(ty: ScalarType) -> bool {
	matches!(ty, ScalarType::I32 | ScalarType::I64)
}

fn sign_bit(ty: ScalarType) -> u64 {
	match ty {
		ScalarType::F32 => 1u64 << 31,
		ScalarType::F64 => 1u64 << 63,
		_ => unreachable!("sign_bit requires float scalar type"),
	}
}

pub(super) fn invert_compare(
	op: CompareOp,
	operand_ty: ScalarType,
) -> Option<CompareOp> {
	match op {
		CompareOp::Eq => Some(CompareOp::Ne),
		CompareOp::Ne => Some(CompareOp::Eq),
		CompareOp::LtS if is_integer(operand_ty) => Some(CompareOp::GeS),
		CompareOp::GeS if is_integer(operand_ty) => Some(CompareOp::LtS),
		CompareOp::LtU if is_integer(operand_ty) => Some(CompareOp::GeU),
		CompareOp::GeU if is_integer(operand_ty) => Some(CompareOp::LtU),
		CompareOp::LeS if is_integer(operand_ty) => Some(CompareOp::GtS),
		CompareOp::GtS if is_integer(operand_ty) => Some(CompareOp::LeS),
		CompareOp::LeU if is_integer(operand_ty) => Some(CompareOp::GtU),
		CompareOp::GtU if is_integer(operand_ty) => Some(CompareOp::LeU),
		// Never invert ordered float comparisons because of NaN.
		_ => None,
	}
}

/// `op` with its operands swapped: `a < b` is `b > a`. Exact for every
/// comparison, floats included.
pub(super) fn swap_compare(op: CompareOp) -> CompareOp {
	match op {
		CompareOp::Eq => CompareOp::Eq,
		CompareOp::Ne => CompareOp::Ne,
		CompareOp::LtS => CompareOp::GtS,
		CompareOp::GtS => CompareOp::LtS,
		CompareOp::LeS => CompareOp::GeS,
		CompareOp::GeS => CompareOp::LeS,
		CompareOp::LtU => CompareOp::GtU,
		CompareOp::GtU => CompareOp::LtU,
		CompareOp::LeU => CompareOp::GeU,
		CompareOp::GeU => CompareOp::LeU,
		CompareOp::Lt => CompareOp::Gt,
		CompareOp::Gt => CompareOp::Lt,
		CompareOp::Le => CompareOp::Ge,
		CompareOp::Ge => CompareOp::Le,
	}
}

fn eval_int_binary(op: BinaryOp, ty: ScalarType, a: i64, b: i64) -> i64 {
	match ty {
		ScalarType::I32 => {
			let (a, b) = (a as i32, b as i32);
			let result = match op {
				BinaryOp::Add => a.wrapping_add(b),
				BinaryOp::Sub => a.wrapping_sub(b),
				BinaryOp::Mul => a.wrapping_mul(b),
				BinaryOp::And => a & b,
				BinaryOp::Or => a | b,
				BinaryOp::Xor => a ^ b,
				BinaryOp::Shl => a.wrapping_shl(b as u32),
				BinaryOp::ShrS => a.wrapping_shr(b as u32),
				BinaryOp::ShrU => (a as u32).wrapping_shr(b as u32) as i32,
				BinaryOp::Rotl => a.rotate_left(b as u32 & 31),
				BinaryOp::Rotr => a.rotate_right(b as u32 & 31),
				_ => unreachable!("non-integer or trapping binary op"),
			};
			i64::from(result)
		}
		ScalarType::I64 => match op {
			BinaryOp::Add => a.wrapping_add(b),
			BinaryOp::Sub => a.wrapping_sub(b),
			BinaryOp::Mul => a.wrapping_mul(b),
			BinaryOp::And => a & b,
			BinaryOp::Or => a | b,
			BinaryOp::Xor => a ^ b,
			BinaryOp::Shl => a.wrapping_shl(b as u32),
			BinaryOp::ShrS => a.wrapping_shr(b as u32),
			BinaryOp::ShrU => (a as u64).wrapping_shr(b as u32) as i64,
			BinaryOp::Rotl => a.rotate_left(b as u32 & 63),
			BinaryOp::Rotr => a.rotate_right(b as u32 & 63),
			_ => unreachable!("non-integer or trapping binary op"),
		},
		_ => unreachable!("integer binary op requires integer scalar type"),
	}
}

/// An integer unary op on a constant: bit counts as the op's type counts
/// them, sign extension of the low bits.
fn eval_int_unary(op: UnaryOp, ty: ScalarType, v: i64) -> i64 {
	match ty {
		ScalarType::I32 => {
			let v = v as i32;
			i64::from(match op {
				UnaryOp::Clz => v.leading_zeros() as i32,
				UnaryOp::Ctz => v.trailing_zeros() as i32,
				UnaryOp::Popcnt => v.count_ones() as i32,
				UnaryOp::SignExtend8 => i32::from(v as i8),
				UnaryOp::SignExtend16 => i32::from(v as i16),
				_ => unreachable!("an integer unary op of `I32`"),
			})
		}
		ScalarType::I64 => match op {
			UnaryOp::Clz => i64::from(v.leading_zeros()),
			UnaryOp::Ctz => i64::from(v.trailing_zeros()),
			UnaryOp::Popcnt => i64::from(v.count_ones()),
			UnaryOp::SignExtend8 => i64::from(v as i8),
			UnaryOp::SignExtend16 => i64::from(v as i16),
			UnaryOp::SignExtend32 => i64::from(v as i32),
			_ => unreachable!("an integer unary op of `I64`"),
		},
		_ => unreachable!("an integer unary op requires an integer type"),
	}
}

fn eval_int_div_rem(
	op: BinaryOp,
	ty: ScalarType,
	a: i64,
	b: i64,
) -> Option<i64> {
	match ty {
		ScalarType::I32 => {
			let (a, b) = (a as i32, b as i32);
			if b == 0 {
				return None;
			}
			let result = match op {
				BinaryOp::DivS => {
					if a == i32::MIN && b == -1 {
						return None;
					}
					a.wrapping_div(b)
				}
				BinaryOp::DivU => ((a as u32) / (b as u32)) as i32,
				// Wasm `i32.rem_s(MIN, -1)` is 0 and does not trap.
				BinaryOp::RemS => a.wrapping_rem(b),
				BinaryOp::RemU => ((a as u32) % (b as u32)) as i32,
				_ => unreachable!("expected div/rem op"),
			};
			Some(i64::from(result))
		}
		ScalarType::I64 => {
			if b == 0 {
				return None;
			}
			let result = match op {
				BinaryOp::DivS => {
					if a == i64::MIN && b == -1 {
						return None;
					}
					a.wrapping_div(b)
				}
				BinaryOp::DivU => ((a as u64) / (b as u64)) as i64,
				// Wasm `i64.rem_s(MIN, -1)` is 0 and does not trap.
				BinaryOp::RemS => a.wrapping_rem(b),
				BinaryOp::RemU => ((a as u64) % (b as u64)) as i64,
				_ => unreachable!("expected div/rem op"),
			};
			Some(result)
		}
		_ => unreachable!("div/rem requires integer scalar type"),
	}
}

fn eval_float_unary(op: UnaryOp, ty: ScalarType, bits: u64) -> Option<u64> {
	match ty {
		ScalarType::F32 => {
			let f = f32::from_bits(bits as u32);
			if f.is_nan() {
				return None;
			}
			let r = match op {
				UnaryOp::Sqrt => f.sqrt(),
				UnaryOp::Floor => f.floor(),
				UnaryOp::Ceil => f.ceil(),
				UnaryOp::Trunc => f.trunc(),
				UnaryOp::Nearest => f.round_ties_even(),
				_ => unreachable!(),
			};
			(!r.is_nan()).then(|| u64::from(r.to_bits()))
		}
		ScalarType::F64 => {
			let f = f64::from_bits(bits);
			if f.is_nan() {
				return None;
			}
			let r = match op {
				UnaryOp::Sqrt => f.sqrt(),
				UnaryOp::Floor => f.floor(),
				UnaryOp::Ceil => f.ceil(),
				UnaryOp::Trunc => f.trunc(),
				UnaryOp::Nearest => f.round_ties_even(),
				_ => unreachable!(),
			};
			(!r.is_nan()).then(|| r.to_bits())
		}
		_ => unreachable!(),
	}
}

fn eval_float_binary(
	op: BinaryOp,
	ty: ScalarType,
	a: u64,
	b: u64,
) -> Option<u64> {
	if op == BinaryOp::Copysign {
		let sign = sign_bit(ty);
		return Some((a & !sign) | (b & sign));
	}
	match ty {
		ScalarType::F32 => {
			let (fa, fb) = (f32::from_bits(a as u32), f32::from_bits(b as u32));
			if fa.is_nan() || fb.is_nan() {
				return None;
			}
			let r = match op {
				BinaryOp::Add => fa + fb,
				BinaryOp::Sub => fa - fb,
				BinaryOp::Mul => fa * fb,
				BinaryOp::Div => fa / fb,
				BinaryOp::Min => {
					if fa == 0.0 && fb == 0.0 {
						if fa.is_sign_negative() || fb.is_sign_negative() {
							-0.0_f32
						} else {
							0.0_f32
						}
					} else if fa < fb {
						fa
					} else {
						fb
					}
				}
				BinaryOp::Max => {
					if fa == 0.0 && fb == 0.0 {
						if fa.is_sign_positive() || fb.is_sign_positive() {
							0.0_f32
						} else {
							-0.0_f32
						}
					} else if fa > fb {
						fa
					} else {
						fb
					}
				}
				_ => unreachable!(),
			};
			(!r.is_nan()).then(|| u64::from(r.to_bits()))
		}
		ScalarType::F64 => {
			let (fa, fb) = (f64::from_bits(a), f64::from_bits(b));
			if fa.is_nan() || fb.is_nan() {
				return None;
			}
			let r = match op {
				BinaryOp::Add => fa + fb,
				BinaryOp::Sub => fa - fb,
				BinaryOp::Mul => fa * fb,
				BinaryOp::Div => fa / fb,
				BinaryOp::Min => {
					if fa == 0.0 && fb == 0.0 {
						if fa.is_sign_negative() || fb.is_sign_negative() {
							-0.0_f64
						} else {
							0.0_f64
						}
					} else if fa < fb {
						fa
					} else {
						fb
					}
				}
				BinaryOp::Max => {
					if fa == 0.0 && fb == 0.0 {
						if fa.is_sign_positive() || fb.is_sign_positive() {
							0.0_f64
						} else {
							-0.0_f64
						}
					} else if fa > fb {
						fa
					} else {
						fb
					}
				}
				_ => unreachable!(),
			};
			(!r.is_nan()).then(|| r.to_bits())
		}
		_ => unreachable!(),
	}
}

fn eval_int_compare(op: CompareOp, ty: ScalarType, a: i64, b: i64) -> bool {
	match ty {
		ScalarType::I32 => {
			let (a, b) = (a as i32, b as i32);
			match op {
				CompareOp::Eq => a == b,
				CompareOp::Ne => a != b,
				CompareOp::LtS => a < b,
				CompareOp::LtU => (a as u32) < (b as u32),
				CompareOp::LeS => a <= b,
				CompareOp::LeU => (a as u32) <= (b as u32),
				CompareOp::GtS => a > b,
				CompareOp::GtU => (a as u32) > (b as u32),
				CompareOp::GeS => a >= b,
				CompareOp::GeU => (a as u32) >= (b as u32),
				_ => unreachable!("float compare on integer"),
			}
		}
		ScalarType::I64 => match op {
			CompareOp::Eq => a == b,
			CompareOp::Ne => a != b,
			CompareOp::LtS => a < b,
			CompareOp::LtU => (a as u64) < (b as u64),
			CompareOp::LeS => a <= b,
			CompareOp::LeU => (a as u64) <= (b as u64),
			CompareOp::GtS => a > b,
			CompareOp::GtU => (a as u64) > (b as u64),
			CompareOp::GeS => a >= b,
			CompareOp::GeU => (a as u64) >= (b as u64),
			_ => unreachable!("float compare on integer"),
		},
		_ => unreachable!("integer compare requires integer operand type"),
	}
}

fn eval_float_compare(op: CompareOp, ty: ScalarType, a: u64, b: u64) -> bool {
	match ty {
		ScalarType::F32 => {
			let (fa, fb) = (f32::from_bits(a as u32), f32::from_bits(b as u32));
			match op {
				CompareOp::Eq => fa == fb,
				CompareOp::Ne => fa != fb,
				CompareOp::Lt => fa < fb,
				CompareOp::Le => fa <= fb,
				CompareOp::Gt => fa > fb,
				CompareOp::Ge => fa >= fb,
				_ => unreachable!("integer compare on float"),
			}
		}
		ScalarType::F64 => {
			let (fa, fb) = (f64::from_bits(a), f64::from_bits(b));
			match op {
				CompareOp::Eq => fa == fb,
				CompareOp::Ne => fa != fb,
				CompareOp::Lt => fa < fb,
				CompareOp::Le => fa <= fb,
				CompareOp::Gt => fa > fb,
				CompareOp::Ge => fa >= fb,
				_ => unreachable!("integer compare on float"),
			}
		}
		_ => unreachable!("float compare requires float operand type"),
	}
}

fn eval_convert(
	op: ConvertOp,
	from: ScalarType,
	to: ScalarType,
	kind: NodeKind,
) -> Option<NodeKind> {
	match (op, from, to, kind) {
		(
			ConvertOp::ExtendS,
			ScalarType::I32,
			ScalarType::I64,
			NodeKind::Int(v),
		) => Some(NodeKind::Int(i64::from(v as i32))),
		(
			ConvertOp::ExtendU,
			ScalarType::I32,
			ScalarType::I64,
			NodeKind::Int(v),
		) => Some(NodeKind::Int(i64::from(v as u32))),
		(
			ConvertOp::Wrap,
			ScalarType::I64,
			ScalarType::I32,
			NodeKind::Int(v),
		) => Some(NodeKind::Int(i64::from(v as i32))),
		(
			ConvertOp::ConvertS,
			ScalarType::I32,
			ScalarType::F32,
			NodeKind::Int(v),
		) => Some(NodeKind::Float(u64::from(((v as i32) as f32).to_bits()))),
		(
			ConvertOp::ConvertS,
			ScalarType::I32,
			ScalarType::F64,
			NodeKind::Int(v),
		) => Some(NodeKind::Float(((v as i32) as f64).to_bits())),
		(
			ConvertOp::ConvertS,
			ScalarType::I64,
			ScalarType::F32,
			NodeKind::Int(v),
		) => Some(NodeKind::Float(u64::from((v as f32).to_bits()))),
		(
			ConvertOp::ConvertS,
			ScalarType::I64,
			ScalarType::F64,
			NodeKind::Int(v),
		) => Some(NodeKind::Float((v as f64).to_bits())),
		(
			ConvertOp::ConvertU,
			ScalarType::I32,
			ScalarType::F32,
			NodeKind::Int(v),
		) => Some(NodeKind::Float(u64::from(((v as u32) as f32).to_bits()))),
		(
			ConvertOp::ConvertU,
			ScalarType::I32,
			ScalarType::F64,
			NodeKind::Int(v),
		) => Some(NodeKind::Float(((v as u32) as f64).to_bits())),
		(
			ConvertOp::ConvertU,
			ScalarType::I64,
			ScalarType::F32,
			NodeKind::Int(v),
		) => Some(NodeKind::Float(u64::from(((v as u64) as f32).to_bits()))),
		(
			ConvertOp::ConvertU,
			ScalarType::I64,
			ScalarType::F64,
			NodeKind::Int(v),
		) => Some(NodeKind::Float(((v as u64) as f64).to_bits())),
		(
			ConvertOp::Promote,
			ScalarType::F32,
			ScalarType::F64,
			NodeKind::Float(b),
		) => {
			let f = f32::from_bits(b as u32);
			(!f.is_nan()).then(|| NodeKind::Float(f64::from(f).to_bits()))
		}
		(
			ConvertOp::Demote,
			ScalarType::F64,
			ScalarType::F32,
			NodeKind::Float(b),
		) => {
			let f = f64::from_bits(b);
			(!f.is_nan())
				.then(|| NodeKind::Float(u64::from((f as f32).to_bits())))
		}
		(
			ConvertOp::Reinterpret,
			ScalarType::I32,
			ScalarType::F32,
			NodeKind::Int(v),
		) => Some(NodeKind::Float(u64::from(v as u32))),
		(
			ConvertOp::Reinterpret,
			ScalarType::F32,
			ScalarType::I32,
			NodeKind::Float(b),
		) => Some(NodeKind::Int(i64::from(b as i32))),
		(
			ConvertOp::Reinterpret,
			ScalarType::I64,
			ScalarType::F64,
			NodeKind::Int(v),
		) => Some(NodeKind::Float(v as u64)),
		(
			ConvertOp::Reinterpret,
			ScalarType::F64,
			ScalarType::I64,
			NodeKind::Float(b),
		) => Some(NodeKind::Int(b as i64)),
		// Rust's float-to-integer `as` is Wasm's saturating truncation:
		// toward zero, clamped to the type's bounds, `NaN` to 0. An `I32`
		// result is kept sign-extended.
		(
			op @ (ConvertOp::TruncSatS | ConvertOp::TruncSatU),
			from,
			to,
			NodeKind::Float(b),
		) => {
			let f = match from {
				ScalarType::F32 => f64::from(f32::from_bits(b as u32)),
				ScalarType::F64 => f64::from_bits(b),
				_ => unreachable!("a truncation from a float"),
			};
			Some(NodeKind::Int(match (op, to) {
				(ConvertOp::TruncSatS, ScalarType::I32) => i64::from(f as i32),
				(ConvertOp::TruncSatU, ScalarType::I32) => {
					i64::from(f as u32 as i32)
				}
				(ConvertOp::TruncSatS, ScalarType::I64) => f as i64,
				(ConvertOp::TruncSatU, ScalarType::I64) => f as u64 as i64,
				_ => unreachable!("a truncation to an integer"),
			}))
		}
		_ => None,
	}
}

fn eval_float_trunc(
	op: ConvertOp,
	from: ScalarType,
	to: ScalarType,
	bits: u64,
) -> Option<i64> {
	match (op, from, to) {
		(ConvertOp::TruncS, ScalarType::F32, ScalarType::I32) => {
			let f = f32::from_bits(bits as u32);
			(-2_147_483_648.0_f32..2_147_483_648.0_f32)
				.contains(&f)
				.then(|| i64::from(f.trunc() as i32))
		}
		(ConvertOp::TruncU, ScalarType::F32, ScalarType::I32) => {
			let f = f32::from_bits(bits as u32);
			(f > -1.0_f32 && f < 4_294_967_296.0_f32)
				.then(|| i64::from((f.trunc() as u32) as i32))
		}
		(ConvertOp::TruncS, ScalarType::F64, ScalarType::I32) => {
			let f = f64::from_bits(bits);
			(f > -2_147_483_649.0_f64 && f < 2_147_483_648.0_f64)
				.then(|| i64::from(f.trunc() as i32))
		}
		(ConvertOp::TruncU, ScalarType::F64, ScalarType::I32) => {
			let f = f64::from_bits(bits);
			(f > -1.0_f64 && f < 4_294_967_296.0_f64)
				.then(|| i64::from((f.trunc() as u32) as i32))
		}
		(ConvertOp::TruncS, ScalarType::F32, ScalarType::I64) => {
			let f = f32::from_bits(bits as u32);
			(-9_223_372_036_854_775_808.0_f32..9_223_372_036_854_775_808.0_f32)
				.contains(&f)
				.then(|| f.trunc() as i64)
		}
		(ConvertOp::TruncU, ScalarType::F32, ScalarType::I64) => {
			let f = f32::from_bits(bits as u32);
			(f > -1.0_f32 && f < 18_446_744_073_709_551_616.0_f32)
				.then(|| (f.trunc() as u64) as i64)
		}
		(ConvertOp::TruncS, ScalarType::F64, ScalarType::I64) => {
			let f = f64::from_bits(bits);
			(-9_223_372_036_854_775_808.0_f64..9_223_372_036_854_775_808.0_f64)
				.contains(&f)
				.then(|| f.trunc() as i64)
		}
		(ConvertOp::TruncU, ScalarType::F64, ScalarType::I64) => {
			let f = f64::from_bits(bits);
			(f > -1.0_f64 && f < 18_446_744_073_709_551_616.0_f64)
				.then(|| (f.trunc() as u64) as i64)
		}
		_ => None,
	}
}

#[cfg(test)]
mod tests {
	use super::super::{Effect, NodeKind, RegionKind, build};
	use crate::ast::StringInterner;
	use crate::backend;
	use crate::mir::{BinaryOp, CompareOp, MIR, Shape, UnaryOp};
	use crate::opt::inline::Policy;
	use crate::testing::DiagnosticView;
	use crate::vfs;

	fn lower_source(source: &str) -> (MIR, StringInterner) {
		let mut strings = crate::symbols::Keyword::create_interner();
		let mut builder = vfs::CompilationUnitBuilder::new(&mut strings);
		builder.load_core();
		let root = builder
			.load_package(
				vfs::AbsolutePath::new("/main.wx"),
				&vfs::VirtualFileSource::from_relative(
					std::collections::HashMap::from([(
						"main.wx".to_string(),
						source.to_string(),
					)]),
				),
			)
			.unwrap();
		let graph = builder.build(root);
		DiagnosticView::new(
			"parse",
			&graph.collect_diagnostics(),
			&graph.files,
		)
		.assert_no_errors();
		let mut sema = crate::tir::check(&graph, &mut strings);
		let mir = crate::tir::lower(&mut sema, &strings);
		DiagnosticView::new("check", sema.diagnostics(), &graph.files)
			.assert_no_errors();
		(mir.expect("lowers"), strings)
	}

	fn emit_and_instantiate(
		source: &str,
	) -> (wasmtime::Module, wasmtime::Store<()>, wasmtime::Instance) {
		let (mut mir, strings) = lower_source(source);
		let bytes = backend::emit(&mut mir, &strings, Some(Policy::DEFAULT))
			.expect("emits")
			.encode();
		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		(module, store, instance)
	}

	fn graph_of(source: &str, export: &str) -> super::super::Function {
		let (mut mir, strings) = lower_source(source);
		crate::opt::inline::run_and_optimize(&mut mir, Policy::DEFAULT);
		let id = mir
			.exports
			.iter()
			.find_map(|e| {
				(strings.resolve(e.name) == Some(export)).then_some(
					match e.item {
						crate::mir::Item::Function(id) => id,
						_ => panic!("not a function"),
					},
				)
			})
			.expect("export");
		build(&mir, id)
	}

	#[test]
	fn constant_integer_ops_and_trapping_edge_cases_match_wasm() {
		let source = r#"
			func math() -> i32 {
				local a: i32 = (10 + 32) * 2 - 4;
				local b: i32 = a / 4;
				local u: u32 = 0x8000_0000;
				local c: i32 = (1 << 33) + intrinsics::transmute::<From = u32, Into = i32>(u >> 31);
				b + c
			}
			func rem_min_neg1() -> i32 {
				local m: i32 = -2147483648;
				local n: i32 = -1;
				m % n
			}
			func div_by_zero() -> i32 {
				local a: i32 = 1;
				local b: i32 = 0;
				a / b
			}
			func div_min_neg1() -> i32 {
				local m: i32 = -2147483648;
				local n: i32 = -1;
				m / n
			}
			export { math, rem_min_neg1, div_by_zero, div_min_neg1 }
		"#;

		// `math` and `rem_min_neg1` fold completely with zero Trapping effects.
		for name in ["math", "rem_min_neg1"] {
			let g = graph_of(source, name);
			assert!(
				!g.effects.iter().any(|e| matches!(e, Effect::Trapping(_))),
				"{name} should have no trapping effects left"
			);
		}
		// `div_by_zero` and `div_min_neg1` must preserve their traps.
		for name in ["div_by_zero", "div_min_neg1"] {
			let g = graph_of(source, name);
			assert!(
				g.effects.iter().any(|e| matches!(e, Effect::Trapping(_))),
				"{name} must preserve its trapping op"
			);
		}

		let (_, mut store, inst) = emit_and_instantiate(source);
		let math = inst.get_typed_func::<(), i32>(&mut store, "math").unwrap();
		assert_eq!(math.call(&mut store, ()).unwrap(), 20 + 2 + 1);

		let rem = inst
			.get_typed_func::<(), i32>(&mut store, "rem_min_neg1")
			.unwrap();
		assert_eq!(rem.call(&mut store, ()).unwrap(), 0);

		for trap_fn in ["div_by_zero", "div_min_neg1"] {
			let f =
				inst.get_typed_func::<(), i32>(&mut store, trap_fn).unwrap();
			assert!(f.call(&mut store, ()).is_err(), "{trap_fn} must trap");
		}
	}

	#[test]
	fn constant_float_folding_preserves_wasm_signed_zero_and_trunc_traps() {
		let source = r#"
			func min_neg_zero() -> i32 {
				local a: f32 = -0.0;
				local b: f32 = 0.0;
				core::intrinsics::i32_reinterpret_f32(
					core::intrinsics::f32_min(a, b)
				)
			}
			func max_pos_zero() -> i32 {
				local a: f32 = -0.0;
				local b: f32 = 0.0;
				core::intrinsics::i32_reinterpret_f32(
					core::intrinsics::f32_max(a, b)
				)
			}
			func nearest_ties_even() -> i32 {
				local a: f32 = 2.5;
				local b: f32 = 3.5;
				(core::intrinsics::f32_nearest(a)
					+ core::intrinsics::f32_nearest(b)).trunc_i32()
			}
			func trunc_u_neg_frac() -> u32 {
				local a: f32 = -0.5;
				core::intrinsics::u32_trunc_f32(a)
			}
			func trunc_overflow() -> i32 {
				local a: f32 = 2147483648.0;
				a.trunc_i32()
			}
			export {
				min_neg_zero,
				max_pos_zero,
				nearest_ties_even,
				trunc_u_neg_frac,
				trunc_overflow,
			}
		"#;

		let g = graph_of(source, "nearest_ties_even");
		assert!(
			!g.effects.iter().any(|e| matches!(e, Effect::Trapping(_))),
			"in-range float trunc should fold"
		);

		let (_, mut store, inst) = emit_and_instantiate(source);
		let min_z = inst
			.get_typed_func::<(), i32>(&mut store, "min_neg_zero")
			.unwrap();
		assert_eq!(
			min_z.call(&mut store, ()).unwrap(),
			(-0.0_f32).to_bits() as i32
		);

		let max_z = inst
			.get_typed_func::<(), i32>(&mut store, "max_pos_zero")
			.unwrap();
		assert_eq!(max_z.call(&mut store, ()).unwrap(), 0);

		let nearest = inst
			.get_typed_func::<(), i32>(&mut store, "nearest_ties_even")
			.unwrap();
		assert_eq!(nearest.call(&mut store, ()).unwrap(), 6);

		let trunc_u = inst
			.get_typed_func::<(), i32>(&mut store, "trunc_u_neg_frac")
			.unwrap();
		assert_eq!(trunc_u.call(&mut store, ()).unwrap(), 0);

		let trunc_ovf = inst
			.get_typed_func::<(), i32>(&mut store, "trunc_overflow")
			.unwrap();
		assert!(trunc_ovf.call(&mut store, ()).is_err());
	}

	#[test]
	fn algebraic_identities_and_boolean_inversion_simplify() {
		let source = r#"
			func identities(x: i32) -> i32 {
				local a = (x + 0) * 1;
				local b = (a - 0) | 0;
				local c = (b ^ 0) & -1;
				local d = c / 1;
				d + (x - x) + (x * 0) + (x % 1)
			}
			func not_lt_int(a: i32, b: i32) -> Bool {
				!(a < b)
			}
			func not_lt_float(a: f32, b: f32) -> Bool {
				!(a < b)
			}
			export { identities, not_lt_int, not_lt_float }
		"#;

		let id_graph = graph_of(source, "identities");
		assert!(
			!id_graph
				.effects
				.iter()
				.any(|e| matches!(e, Effect::Trapping(_))),
			"division and remainder by 1 must not stay trapping"
		);
		// The return operand simplifies all the way down to Param(0).
		let returned = id_graph.effects.iter().find_map(|e| match *e {
			Effect::Return { values } => {
				Some(id_graph.resolve(id_graph.operands[values.range()][0]))
			}
			_ => None,
		});
		assert_eq!(id_graph.kind(returned.unwrap()), NodeKind::Param(0));

		// `!(a < b)` on ints folds directly into `CompareOp::GeS`.
		let int_cmp = graph_of(source, "not_lt_int");
		let int_ret = int_cmp.effects.iter().find_map(|e| match *e {
			Effect::Return { values } => {
				Some(int_cmp.resolve(int_cmp.operands[values.range()][0]))
			}
			_ => None,
		});
		assert!(matches!(
			int_cmp.kind(int_ret.unwrap()),
			NodeKind::Compare(CompareOp::GeS, _, _)
		));

		// Float `!(NaN < 1.0)` must remain `True` (not inverted to `NaN >= 1.0`).
		let (_, mut store, inst) = emit_and_instantiate(source);
		let f = inst
			.get_typed_func::<(f32, f32), i32>(&mut store, "not_lt_float")
			.unwrap();
		assert_eq!(f.call(&mut store, (f32::NAN, 1.0)).unwrap(), 1);
		assert_eq!(f.call(&mut store, (1.0, 2.0)).unwrap(), 0);
	}

	#[test]
	fn comparisons_with_a_constant_reduce_by_the_table() {
		let source = r#"
			func is_zero(x: i32) -> Bool { x == 0 }
			func zero_is(x: i32) -> Bool { 0 == x }
			func not(x: Bool) -> Bool { !x }
			func below_zero(x: u32) -> Bool { x < 0 }
			func at_least_zero(x: u32) -> Bool { x >= 0 }
			func at_most_zero(x: u32) -> Bool { x <= 0 }
			func below_one(x: u32) -> Bool { x < 1 }
			func above_zero(x: u32) -> Bool { x > 0 }
			func zero_below(x: u32) -> Bool { 0 < x }
			func at_least_one(x: u32) -> Bool { x >= 1 }
			func is_zero_64(x: i64) -> Bool { x == 0 }
			export {
				is_zero, zero_is, not, below_zero, at_least_zero, at_most_zero,
				below_one, above_zero, zero_below, at_least_one, is_zero_64,
			}
		"#;
		let eqz =
			|kind: NodeKind| matches!(kind, NodeKind::Unary(UnaryOp::Eqz, _));
		let nonzero = |kind: NodeKind| {
			matches!(kind, NodeKind::Compare(CompareOp::Ne, _, _))
		};
		// Each case: the reduced node it returns, and its result on an input.
		let cases: [(&str, &dyn Fn(NodeKind) -> bool, fn(u32) -> bool); 10] = [
			("is_zero", &eqz, |x| x == 0),
			("zero_is", &eqz, |x| x == 0),
			("not", &eqz, |x| x == 0),
			("below_zero", &|k| k == NodeKind::Int(0), |_| false),
			("at_least_zero", &|k| k == NodeKind::Int(1), |_| true),
			("at_most_zero", &eqz, |x| x == 0),
			("below_one", &eqz, |x| x == 0),
			("above_zero", &nonzero, |x| x != 0),
			("zero_below", &nonzero, |x| x != 0),
			("at_least_one", &nonzero, |x| x != 0),
		];
		let returned = |graph: &super::super::Function| {
			let node = graph.effects.iter().find_map(|e| match *e {
				Effect::Return { values } => {
					Some(graph.resolve(graph.operands[values.range()][0]))
				}
				_ => None,
			});
			graph.kind(node.unwrap())
		};
		let (_, mut store, inst) = emit_and_instantiate(source);
		for (name, reduced, expected) in cases {
			let kind = returned(&graph_of(source, name));
			assert!(reduced(kind), "`{name}` reduced to {kind:?}");
			let f = inst.get_typed_func::<i32, i32>(&mut store, name).unwrap();
			// `not` takes a `Bool`, so only 0 and 1 are its inputs.
			let inputs: &[u32] = if name == "not" {
				&[0, 1]
			} else {
				&[0, 1, 5, u32::MAX]
			};
			for &x in inputs {
				assert_eq!(
					f.call(&mut store, x as i32).unwrap(),
					i32::from(expected(x)),
					"`{name}({x})`"
				);
			}
		}
		assert!(eqz(returned(&graph_of(source, "is_zero_64"))));
		let f = inst
			.get_typed_func::<i64, i32>(&mut store, "is_zero_64")
			.unwrap();
		assert_eq!(f.call(&mut store, 0).unwrap(), 1);
		assert_eq!(f.call(&mut store, 1 << 40).unwrap(), 0);
	}

	#[test]
	fn a_boolean_compared_with_zero_or_one_is_itself_or_its_inverse() {
		let source = r#"
			func is_true(a: i32, b: i32) -> Bool { (a < b).value == 1 }
			func above_zero(a: i32, b: i32) -> Bool { (a < b).value > 0 }
			func is_false(a: i32, b: i32) -> Bool { (a < b).value != 1 }
			export { is_true, above_zero, is_false }
		"#;
		let returned = |name: &str| {
			let graph = graph_of(source, name);
			let node = graph.effects.iter().find_map(|e| match *e {
				Effect::Return { values } => {
					Some(graph.resolve(graph.operands[values.range()][0]))
				}
				_ => None,
			});
			graph.kind(node.unwrap())
		};
		assert!(matches!(
			returned("is_true"),
			NodeKind::Compare(CompareOp::LtS, _, _)
		));
		assert!(matches!(
			returned("above_zero"),
			NodeKind::Compare(CompareOp::LtS, _, _)
		));
		// The inverse of `a < b` on integers is `a >= b`.
		assert!(matches!(
			returned("is_false"),
			NodeKind::Compare(CompareOp::GeS, _, _)
		));
	}

	#[test]
	fn constant_if_and_switch_fold_dead_arms_and_drop_dead_imports() {
		let source = r#"
			import "host" as host {
				func dead_if_call() -> i32;
				func dead_switch_call() -> i32;
			}
			func folded_if(x: i32) -> i32 {
				local sum: i32 = 1 + 2;
				if (sum == 4) {
					host::dead_if_call()
				} else {
					x + 10
				}
			}
			func folded_switch(x: i32) -> i32 {
				local tag: i32 = 2;
				match (tag) {
					0 => host::dead_switch_call(),
					1 => x + 1,
					2 => x + 2,
					_ => x + 3,
				}
			}
			export { folded_if, folded_switch }
		"#;

		let if_graph = graph_of(source, "folded_if");
		assert!(
			!if_graph
				.regions
				.iter()
				.any(|r| matches!(r.kind, RegionKind::If { .. })),
			"constant if should be folded away"
		);

		let sw_graph = graph_of(source, "folded_switch");
		assert!(
			!sw_graph
				.regions
				.iter()
				.any(|r| matches!(r.kind, RegionKind::Switch { .. })),
			"constant switch should be folded away"
		);

		// Neither dead host import may survive into the emitted Wasm module.
		let (module, mut store, inst) = emit_and_instantiate(source);
		assert_eq!(module.imports().count(), 0);

		let fi = inst
			.get_typed_func::<i32, i32>(&mut store, "folded_if")
			.unwrap();
		assert_eq!(fi.call(&mut store, 5).unwrap(), 15);

		let fs = inst
			.get_typed_func::<i32, i32>(&mut store, "folded_switch")
			.unwrap();
		assert_eq!(fs.call(&mut store, 5).unwrap(), 7);
	}

	/// The vector operations `graph` still computes.
	fn vector_nodes(graph: &super::super::Function) -> Vec<NodeKind> {
		let uses = crate::opt::Uses::collect(graph);
		uses.used_nodes()
			.iter()
			.map(|&node| graph.kind(node))
			.filter(|kind| {
				matches!(
					kind,
					NodeKind::SimdUnary(..)
						| NodeKind::SimdBinary(..)
						| NodeKind::Splat(..)
						| NodeKind::ExtractLane(..)
						| NodeKind::VectorNew(..)
				)
			})
			.collect()
	}

	/// The bit counts, rotations, sign extensions and saturating
	/// truncations run as Wasm runs them, and fold to the same values: each
	/// `folded_*` export applies its operations to constants and must keep
	/// none of it.
	#[test]
	fn scalar_bit_ops_and_saturating_truncations_fold_as_they_run() {
		let source = r#"
			func ops32(x: i32, n: i32) -> (i32, i32, i32, i32, i32, i32, i32) {
				(x.rotl(n), x.rotr(n), x.clz(), x.ctz(), x.popcnt(),
					x.extend8(), x.extend16())
			}
			func ops64(x: i64, n: i64) -> (i64, i64, i64, i64, i64, i64, i64, i64, Bool) {
				(x.rotl(n), x.rotr(n), x.clz(), x.ctz(), x.popcnt(),
					x.extend8(), x.extend16(), x.extend32(),
					core::intrinsics::i64_eqz(x))
			}
			func unsigned(x: u32, y: u64) -> (u32, u32, u64, u64) {
				(x.rotl(4), x.clz(), y.rotr(8), y.popcnt())
			}
			func sat(a: f32, b: f64) -> (i32, u32, i64, u64, i32, u32, i64, u64) {
				(a.trunc_sat_i32(), a.trunc_sat_u32(), a.trunc_sat_i64(), a.trunc_sat_u64(),
					b.trunc_sat_i32(), b.trunc_sat_u32(), b.trunc_sat_i64(), b.trunc_sat_u64())
			}
			func folded_ops32() -> (i32, i32, i32, i32, i32, i32, i32) {
				local x: i32 = 0x1234_80F0;
				local n: i32 = 36;
				(x.rotl(n), x.rotr(n), x.clz(), x.ctz(), x.popcnt(),
					x.extend8(), x.extend16())
			}
			func folded_ops64() -> (i64, i64, i64, i64, i64, i64, i64, i64, Bool) {
				local x: i64 = 0x0123_4567_89AB_CDEF;
				local n: i64 = 68;
				(x.rotl(n), x.rotr(n), x.clz(), x.ctz(), x.popcnt(),
					x.extend8(), x.extend16(), x.extend32(),
					core::intrinsics::i64_eqz(x))
			}
			func folded_sat_nan() -> (i32, u32, i64, u64, i32, u32, i64, u64) {
				local a = f32::from_bits(0x7FC0_0000);
				local b = f64::from_bits(0x7FF8_0000_0000_0000);
				(a.trunc_sat_i32(), a.trunc_sat_u32(), a.trunc_sat_i64(), a.trunc_sat_u64(),
					b.trunc_sat_i32(), b.trunc_sat_u32(), b.trunc_sat_i64(), b.trunc_sat_u64())
			}
			func folded_sat_big() -> (i32, u32, i64, u64, i32, u32, i64, u64) {
				local a: f32 = -3.0e10;
				local b: f64 = 1.0e30;
				(a.trunc_sat_i32(), a.trunc_sat_u32(), a.trunc_sat_i64(), a.trunc_sat_u64(),
					b.trunc_sat_i32(), b.trunc_sat_u32(), b.trunc_sat_i64(), b.trunc_sat_u64())
			}
			export {
				ops32, ops64, unsigned, sat,
				folded_ops32, folded_ops64, folded_sat_nan, folded_sat_big,
			}
		"#;
		for name in [
			"folded_ops32",
			"folded_ops64",
			"folded_sat_nan",
			"folded_sat_big",
		] {
			let graph = graph_of(source, name);
			assert!(
				!graph
					.effects
					.iter()
					.any(|e| matches!(e, Effect::Call { .. })),
				"{name} calls nothing"
			);
			let uses = crate::opt::Uses::collect(&graph);
			let kept: Vec<_> = uses
				.used_nodes()
				.iter()
				.map(|&node| graph.kind(node))
				.filter(|kind| {
					matches!(
						kind,
						NodeKind::Unary(..)
							| NodeKind::Binary(..)
							| NodeKind::Convert(..)
					)
				})
				.collect();
			assert!(kept.is_empty(), "{name} keeps {kept:?}");
		}

		type Ops32 = (i32, i32, i32, i32, i32, i32, i32);
		type Ops64 = (i64, i64, i64, i64, i64, i64, i64, i64, i32);
		type Sat = (i32, u32, i64, u64, i32, u32, i64, u64);
		let ops32 = |x: i32, n: i32| -> Ops32 {
			(
				x.rotate_left(n as u32 & 31),
				x.rotate_right(n as u32 & 31),
				x.leading_zeros() as i32,
				x.trailing_zeros() as i32,
				x.count_ones() as i32,
				i32::from(x as i8),
				i32::from(x as i16),
			)
		};
		let ops64 = |x: i64, n: i64| -> Ops64 {
			(
				x.rotate_left(n as u32 & 63),
				x.rotate_right(n as u32 & 63),
				i64::from(x.leading_zeros()),
				i64::from(x.trailing_zeros()),
				i64::from(x.count_ones()),
				i64::from(x as i8),
				i64::from(x as i16),
				i64::from(x as i32),
				i32::from(x == 0),
			)
		};
		// Rust's float-to-integer `as` saturates and takes `NaN` to 0.
		let sat = |a: f32, b: f64| -> Sat {
			(
				a as i32, a as u32, a as i64, a as u64, b as i32, b as u32,
				b as i64, b as u64,
			)
		};

		let (_, mut store, instance) = emit_and_instantiate(source);
		let run32 = instance
			.get_typed_func::<(i32, i32), Ops32>(&mut store, "ops32")
			.unwrap();
		for (x, n) in [
			(0x1234_80F0, 36),
			(0, 0),
			(-1, 31),
			(i32::MIN, -1),
			(0x7F, 1),
		] {
			assert_eq!(run32.call(&mut store, (x, n)).unwrap(), ops32(x, n));
		}
		let run64 = instance
			.get_typed_func::<(i64, i64), Ops64>(&mut store, "ops64")
			.unwrap();
		for (x, n) in [
			(0x0123_4567_89AB_CDEF, 68),
			(0, 0),
			(-1, 63),
			(i64::MIN, -1),
			(0x8000_0000, 1),
		] {
			assert_eq!(run64.call(&mut store, (x, n)).unwrap(), ops64(x, n));
		}
		let unsigned = instance
			.get_typed_func::<(u32, u64), (u32, u32, u64, u64)>(
				&mut store, "unsigned",
			)
			.unwrap();
		assert_eq!(
			unsigned
				.call(&mut store, (0xF000_0001, u64::MAX - 1))
				.unwrap(),
			(0x0000_001F, 0, (u64::MAX - 1).rotate_right(8), 63)
		);
		let run_sat = instance
			.get_typed_func::<(f32, f64), Sat>(&mut store, "sat")
			.unwrap();
		for (a, b) in [
			(f32::NAN, f64::NAN),
			(f32::INFINITY, f64::NEG_INFINITY),
			(-1.75, 2.5),
			(-3.0e10, 1.0e30),
			(3.0e9, -3.0e9),
		] {
			assert_eq!(run_sat.call(&mut store, (a, b)).unwrap(), sat(a, b));
		}

		let folded32 = instance
			.get_typed_func::<(), Ops32>(&mut store, "folded_ops32")
			.unwrap();
		assert_eq!(
			folded32.call(&mut store, ()).unwrap(),
			ops32(0x1234_80F0, 36)
		);
		let folded64 = instance
			.get_typed_func::<(), Ops64>(&mut store, "folded_ops64")
			.unwrap();
		assert_eq!(
			folded64.call(&mut store, ()).unwrap(),
			ops64(0x0123_4567_89AB_CDEF, 68)
		);
		for (name, a, b) in [
			("folded_sat_nan", f32::NAN, f64::NAN),
			("folded_sat_big", -3.0e10, 1.0e30),
		] {
			let folded = instance
				.get_typed_func::<(), Sat>(&mut store, name)
				.unwrap();
			assert_eq!(
				folded.call(&mut store, ()).unwrap(),
				sat(a, b),
				"{name}"
			);
		}
	}

	/// Lanes read from a vector built from lanes are those lanes, as the
	/// instructions would give them back: a narrow lane keeps its low bits,
	/// extended as the read says, however it was put in; a lane of the same
	/// width in another type is reinterpreted; constant lanes are read as
	/// bytes in any shape. The module needs no SIMD at all.
	#[test]
	fn lane_reads_of_a_built_vector_are_its_lanes() {
		let source = r#"
			func constant() -> (i32, i32, i32, i32) {
				i32x4::new(1, -2, 3, -4).extract_lanes()
			}
			func runtime(a: f32, b: f32) -> (f32, f32, f32, f32) {
				f32x4::new(a, b, b, a).extract_lanes()
			}
			// `transmute` leaves a `u8` as it is: 300 is put in, 44 is in
			// the lane.
			func narrow(x: i32) -> (u8, i8) {
				local byte = intrinsics::transmute::<From = i32, Into = u8>(x);
				local (u, ..) = u8x16::splat(byte).extract_lanes();
				local signed: i8x16 = intrinsics::transmute(u8x16::splat(byte));
				local (i, ..) = signed.extract_lanes();
				(u, i)
			}
			func bits(a: f32) -> (i32, u8) {
				local (x, ..) =
					intrinsics::transmute::<Into = i32x4>(f32x4::new(a, 1.0, 2.0, 3.0))
						.extract_lanes();
				local (_, b, ..) =
					intrinsics::transmute::<Into = u8x16>(u32x4::new(0x04030201, 0, 0, 0))
						.extract_lanes();
				(x, b)
			}
			export {
				constant as "constant",
				runtime as "runtime",
				narrow as "narrow",
				bits as "bits",
			}
		"#;
		let (mut mir, strings) = lower_source(source);
		let bytes = backend::emit(&mut mir, &strings, Some(Policy::DEFAULT))
			.expect("emits")
			.encode();
		let mut config = wasmtime::Config::new();
		config.wasm_relaxed_simd(false).wasm_simd(false);
		let engine = wasmtime::Engine::new(&config).unwrap();
		let module = wasmtime::Module::new(&engine, &bytes)
			.expect("every lane read folds to scalar code");
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();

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
			runtime.call(&mut store, (1.5, -0.0)).unwrap(),
			(1.5, -0.0, -0.0, 1.5)
		);
		let narrow = instance
			.get_typed_func::<i32, (u32, i32)>(&mut store, "narrow")
			.unwrap();
		assert_eq!(narrow.call(&mut store, 300).unwrap(), (44, 44));
		assert_eq!(narrow.call(&mut store, 200).unwrap(), (200, -56));
		assert_eq!(narrow.call(&mut store, -1).unwrap(), (255, -1));
		let bits = instance
			.get_typed_func::<f32, (i32, u32)>(&mut store, "bits")
			.unwrap();
		assert_eq!(
			bits.call(&mut store, -2.5).unwrap(),
			((-2.5f32).to_bits() as i32, 2)
		);
	}

	/// A vector whose lanes are all read from one vector, each in its own
	/// place and shape, is that vector; one value in every lane is a splat.
	#[test]
	fn a_vector_of_its_own_lanes_is_itself_and_of_one_value_a_splat() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			func copy(vectors: heap::*[f32x4]) {
				local (a, b, c, d) = vectors[0].extract_lanes();
				vectors[1] = f32x4::new(a, b, c, d);
			}
			func fill(vectors: heap::*[f32x4], x: f32) {
				vectors[0] = f32x4::new(x, x, x, x);
			}
			export { copy as "copy", fill as "fill" }
		"#;
		assert_eq!(vector_nodes(&graph_of(source, "copy")), []);
		let fill = vector_nodes(&graph_of(source, "fill"));
		assert!(
			matches!(fill[..], [NodeKind::Splat(Shape::F32x4, _)]),
			"{fill:?}"
		);
	}

	/// A runtime lane read in another width mixes lanes: it stays a vector
	/// read, and still reads the right bytes.
	#[test]
	fn a_read_of_another_width_from_runtime_lanes_stays_a_vector() {
		let source = r#"
			func byte(a: u32) -> u8 {
				local (_, b, ..) =
					intrinsics::transmute::<Into = u8x16>(u32x4::new(a, 0, 0, 0)).extract_lanes();
				b
			}
			export { byte as "byte" }
		"#;
		let reads = vector_nodes(&graph_of(source, "byte"));
		assert!(
			reads
				.iter()
				.any(|kind| matches!(kind, NodeKind::ExtractLane(..))),
			"{reads:?}"
		);
		let (_, mut store, instance) = emit_and_instantiate(source);
		let byte = instance
			.get_typed_func::<u32, u32>(&mut store, "byte")
			.unwrap();
		assert_eq!(byte.call(&mut store, 0x0403_0201).unwrap(), 2);
	}

	/// A division by a constant that cannot trap is a pure computation: two
	/// equal ones are one node, and no trapping effect is left. A divisor
	/// of 0, and `div_s` by -1, keep the trap.
	#[test]
	fn division_by_a_safe_constant_is_pure() {
		let source = r#"
			func quarters(x: u32) -> (u32, u32) {
				local a = x / 4;
				local b = x / 4;
				(a, b)
			}
			func by_zero(x: u32) -> u32 { x / 0 }
			func by_minus_one(x: i32) -> i32 { x / -1 }
			export {
				quarters as "quarters",
				by_zero as "by_zero",
				by_minus_one as "by_minus_one",
			}
		"#;
		let traps = |g: &super::super::Function| {
			g.effects.iter().any(|e| matches!(e, Effect::Trapping(_)))
		};
		let quarters = graph_of(source, "quarters");
		assert!(!traps(&quarters));
		let uses = crate::opt::Uses::collect(&quarters);
		let divisions = uses
			.used_nodes()
			.iter()
			.filter(|&&node| {
				matches!(
					quarters.kind(node),
					NodeKind::Binary(BinaryOp::DivU, ..)
				)
			})
			.count();
		assert_eq!(divisions, 1);
		assert!(traps(&graph_of(source, "by_zero")));
		assert!(traps(&graph_of(source, "by_minus_one")));
	}

	/// Pure divisions keep Wasm's results at the edges: a negative dividend
	/// rounds toward zero, `rem_s` by -1 is 0 even for `MIN`, an unsigned
	/// divisor with its top bit set is not -1, and a divisor of -1 still
	/// traps on `MIN`.
	#[test]
	fn division_by_a_constant_keeps_wasm_results() {
		let source = r#"
			func halves(x: i32) -> (i32, i32) { (x / 2, x % 2) }
			func rem_minus_one(x: i64) -> i64 { x % -1 }
			func by_max(x: u32) -> (u32, u32) {
				(x / 0xFFFF_FFFF, x % 0xFFFF_FFFF)
			}
			func by_minus_one(x: i32) -> i32 { x / -1 }
			export {
				halves as "halves",
				rem_minus_one as "rem_minus_one",
				by_max as "by_max",
				by_minus_one as "by_minus_one",
			}
		"#;
		let (_, mut store, instance) = emit_and_instantiate(source);
		let halves = instance
			.get_typed_func::<i32, (i32, i32)>(&mut store, "halves")
			.unwrap();
		assert_eq!(halves.call(&mut store, -7).unwrap(), (-3, -1));
		assert_eq!(
			halves.call(&mut store, i32::MIN).unwrap(),
			(i32::MIN / 2, 0)
		);
		let rem = instance
			.get_typed_func::<i64, i64>(&mut store, "rem_minus_one")
			.unwrap();
		assert_eq!(rem.call(&mut store, i64::MIN).unwrap(), 0);
		let by_max = instance
			.get_typed_func::<u32, (u32, u32)>(&mut store, "by_max")
			.unwrap();
		assert_eq!(by_max.call(&mut store, u32::MAX).unwrap(), (1, 0));
		assert_eq!(by_max.call(&mut store, 7).unwrap(), (0, 7));
		let by_minus_one = instance
			.get_typed_func::<i32, i32>(&mut store, "by_minus_one")
			.unwrap();
		assert_eq!(by_minus_one.call(&mut store, 5).unwrap(), -5);
		assert!(by_minus_one.call(&mut store, i32::MIN).is_err());
	}
}
