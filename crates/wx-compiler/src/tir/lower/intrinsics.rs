//! Expand compiler-provided function implementations, never source names.

use super::{
	Body, ExprIdx, FunctionInstance, FunctionState, GlobalInstance, Lowerer,
	mir,
};
use crate::tir::intrinsics::Intrinsic;
use crate::tir::types::{Primitive, Type};

impl Lowerer<'_> {
	pub(super) fn lower_intrinsic(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		_expr: ExprIdx,
		callee: FunctionInstance,
		intrinsic: Intrinsic,
		args: ExprIdx,
		ty: mir::ValueType,
	) -> Result<mir::ExprId, ()> {
		let mut prefix = Vec::new();
		// A lone argument is its parameter's value, so it must not be
		// unpacked even when that value is itself a tuple (`transmute((a, b))`).
		let params =
			self.sema.functions[usize::from(callee.function)].param_types();
		let arguments = if params.len() == 1 {
			vec![self.lower_expr(body, state, args)?]
		} else {
			self.lower_arguments(body, state, args, &mut prefix)?
		};
		if let Some(at) = arguments
			.iter()
			.position(|&arg| state.ty(arg) == mir::ValueType::Never)
		{
			// A diverging argument prevents the operation from executing. Do
			// not feed `Never` to a scalar instruction expecting a real value.
			// The arguments after it are kept in the tree, after it, where
			// they never run.
			let mut statements = prefix;
			for (position, &value) in arguments.iter().enumerate() {
				statements.push(if position == at {
					value
				} else {
					state.push(
						mir::ExprKind::Drop { value },
						mir::ValueType::Unit,
					)
				});
			}
			let statements = state.list(statements);
			return Ok(state.push(
				mir::ExprKind::Sequence { statements },
				mir::ValueType::Never,
			));
		}
		self.expand_intrinsic(state, callee, intrinsic, arguments, prefix, ty)
	}

	/// `intrinsic`'s operation over `arguments`, its operands already lowered
	/// (one per parameter), after `prefix`. A call site lowers the operands
	/// from its arguments; an intrinsic's own function
	/// (`lower_intrinsic_function`) reads them from its parameters.
	pub(super) fn expand_intrinsic(
		&mut self,
		state: &mut FunctionState,
		callee: FunctionInstance,
		intrinsic: Intrinsic,
		arguments: Vec<mir::ExprId>,
		mut prefix: Vec<mir::ExprId>,
		ty: mir::ValueType,
	) -> Result<mir::ExprId, ()> {
		let mut arguments = arguments.into_iter();
		macro_rules! operand {
			() => {
				arguments.next().expect("core intrinsic operand")
			};
		}
		macro_rules! unary {
			($op:ident) => {
				mir::ExprKind::Unary {
					op: mir::UnaryOp::$op,
					value: operand!(),
				}
			};
		}
		macro_rules! binary {
			($op:ident) => {
				mir::ExprKind::Binary {
					op: mir::BinaryOp::$op,
					lhs: operand!(),
					rhs: operand!(),
				}
			};
		}
		macro_rules! compare {
			($op:ident) => {
				mir::ExprKind::Compare {
					op: mir::CompareOp::$op,
					lhs: operand!(),
					rhs: operand!(),
				}
			};
		}
		macro_rules! convert {
			($op:ident) => {
				mir::ExprKind::Convert {
					op: mir::ConvertOp::$op,
					value: operand!(),
				}
			};
		}
		let kind = match intrinsic {
			Intrinsic::Trap => mir::ExprKind::Unreachable,
			Intrinsic::F32Neg | Intrinsic::F64Neg => unary!(Neg),
			Intrinsic::I32Eqz | Intrinsic::I64Eqz => unary!(Eqz),
			Intrinsic::I32Clz | Intrinsic::I64Clz => unary!(Clz),
			Intrinsic::I32Ctz | Intrinsic::I64Ctz => unary!(Ctz),
			Intrinsic::I32Popcnt | Intrinsic::I64Popcnt => unary!(Popcnt),
			Intrinsic::I32Extend8S | Intrinsic::I64Extend8S => {
				unary!(SignExtend8)
			}
			Intrinsic::I32Extend16S | Intrinsic::I64Extend16S => {
				unary!(SignExtend16)
			}
			Intrinsic::I64Extend32S => unary!(SignExtend32),
			Intrinsic::F32Sqrt | Intrinsic::F64Sqrt => unary!(Sqrt),
			Intrinsic::F32Abs | Intrinsic::F64Abs => unary!(Abs),
			Intrinsic::F32Floor | Intrinsic::F64Floor => unary!(Floor),
			Intrinsic::F32Ceil | Intrinsic::F64Ceil => unary!(Ceil),
			Intrinsic::F32Trunc | Intrinsic::F64Trunc => unary!(Trunc),
			Intrinsic::F32Nearest | Intrinsic::F64Nearest => unary!(Nearest),
			Intrinsic::I32Add
			| Intrinsic::I64Add
			| Intrinsic::F32Add
			| Intrinsic::F64Add => binary!(Add),
			Intrinsic::I32Sub
			| Intrinsic::I64Sub
			| Intrinsic::F32Sub
			| Intrinsic::F64Sub => binary!(Sub),
			Intrinsic::I32Mul
			| Intrinsic::I64Mul
			| Intrinsic::F32Mul
			| Intrinsic::F64Mul => binary!(Mul),
			Intrinsic::I32DivS | Intrinsic::I64DivS => binary!(DivS),
			Intrinsic::I32DivU | Intrinsic::I64DivU => binary!(DivU),
			Intrinsic::F32Div | Intrinsic::F64Div => binary!(Div),
			Intrinsic::I32RemS | Intrinsic::I64RemS => binary!(RemS),
			Intrinsic::I32RemU | Intrinsic::I64RemU => binary!(RemU),
			Intrinsic::I32BitAnd | Intrinsic::I64BitAnd => binary!(And),
			Intrinsic::I32BitOr | Intrinsic::I64BitOr => binary!(Or),
			Intrinsic::I32BitXor | Intrinsic::I64BitXor => binary!(Xor),
			Intrinsic::I32Shl | Intrinsic::I64Shl => binary!(Shl),
			Intrinsic::I32ShrS | Intrinsic::I64ShrS => binary!(ShrS),
			Intrinsic::I32ShrU | Intrinsic::I64ShrU => binary!(ShrU),
			Intrinsic::I32Rotl | Intrinsic::I64Rotl => binary!(Rotl),
			Intrinsic::I32Rotr | Intrinsic::I64Rotr => binary!(Rotr),
			Intrinsic::I32Eq
			| Intrinsic::I64Eq
			| Intrinsic::F32Eq
			| Intrinsic::F64Eq => compare!(Eq),
			Intrinsic::I32Ne
			| Intrinsic::I64Ne
			| Intrinsic::F32Ne
			| Intrinsic::F64Ne => compare!(Ne),
			Intrinsic::I32LtS | Intrinsic::I64LtS => compare!(LtS),
			Intrinsic::I32LtU | Intrinsic::I64LtU => compare!(LtU),
			Intrinsic::F32Lt | Intrinsic::F64Lt => compare!(Lt),
			Intrinsic::I32LeS | Intrinsic::I64LeS => compare!(LeS),
			Intrinsic::I32LeU | Intrinsic::I64LeU => compare!(LeU),
			Intrinsic::F32Le | Intrinsic::F64Le => compare!(Le),
			Intrinsic::I32GtS | Intrinsic::I64GtS => compare!(GtS),
			Intrinsic::I32GtU | Intrinsic::I64GtU => compare!(GtU),
			Intrinsic::F32Gt | Intrinsic::F64Gt => compare!(Gt),
			Intrinsic::I32GeS | Intrinsic::I64GeS => compare!(GeS),
			Intrinsic::I32GeU | Intrinsic::I64GeU => compare!(GeU),
			Intrinsic::F32Ge | Intrinsic::F64Ge => compare!(Ge),
			Intrinsic::F32Min | Intrinsic::F64Min => binary!(Min),
			Intrinsic::F32Max | Intrinsic::F64Max => binary!(Max),
			Intrinsic::F32Copysign | Intrinsic::F64Copysign => {
				binary!(Copysign)
			}
			Intrinsic::I64ExtendI32S => convert!(ExtendS),
			Intrinsic::I64ExtendI32U => convert!(ExtendU),
			Intrinsic::I32WrapI64 => convert!(Wrap),
			Intrinsic::F32ConvertI32
			| Intrinsic::F32ConvertI64
			| Intrinsic::F64ConvertI32
			| Intrinsic::F64ConvertI64 => convert!(ConvertS),
			Intrinsic::F32ConvertU32
			| Intrinsic::F32ConvertU64
			| Intrinsic::F64ConvertU32
			| Intrinsic::F64ConvertU64 => convert!(ConvertU),
			Intrinsic::I32TruncF32
			| Intrinsic::I32TruncF64
			| Intrinsic::I64TruncF32
			| Intrinsic::I64TruncF64 => convert!(TruncS),
			Intrinsic::U32TruncF32
			| Intrinsic::U32TruncF64
			| Intrinsic::U64TruncF32
			| Intrinsic::U64TruncF64 => convert!(TruncU),
			Intrinsic::I32TruncSatF32
			| Intrinsic::I32TruncSatF64
			| Intrinsic::I64TruncSatF32
			| Intrinsic::I64TruncSatF64 => convert!(TruncSatS),
			Intrinsic::U32TruncSatF32
			| Intrinsic::U32TruncSatF64
			| Intrinsic::U64TruncSatF32
			| Intrinsic::U64TruncSatF64 => convert!(TruncSatU),
			Intrinsic::F64PromoteF32 => convert!(Promote),
			Intrinsic::F32DemoteF64 => convert!(Demote),
			Intrinsic::I32ReinterpretF32
			| Intrinsic::F32ReinterpretI32
			| Intrinsic::I64ReinterpretF64
			| Intrinsic::F64ReinterpretI64 => convert!(Reinterpret),
			// Its bounds give both types the same Wasm values, which are one
			// MIR type: the operand is the value.
			Intrinsic::Transmute | Intrinsic::TransmuteCopy => {
				let value = operand!();
				debug_assert!(
					state.ty(value) == ty,
					"`transmute`'s two types are one MIR type"
				);
				assert!(
					arguments.next().is_none(),
					"core intrinsic operand count"
				);
				return Ok(state.sequence(prefix, value));
			}
			Intrinsic::SimdUnary(op) => mir::ExprKind::SimdUnary {
				op,
				value: operand!(),
			},
			Intrinsic::SimdBinary(op) => mir::ExprKind::SimdBinary {
				op,
				lhs: operand!(),
				rhs: operand!(),
			},
			// `vector_splat<V>(lane)`: `V`'s splat.
			Intrinsic::VectorSplat => mir::ExprKind::Splat {
				shape: shape(self.vector_lane(callee)),
				value: operand!(),
			},
			// `vector_new<V>(lanes)`: its one operand is the tuple of lanes,
			// kept in temporaries and read one by one.
			Intrinsic::VectorNew => {
				let shape = shape(self.vector_lane(callee));
				let (set, lanes) = self.temporary(state, operand!());
				prefix.push(set);
				let lanes: Vec<_> = lanes
					.locals()
					.map(|local| {
						let ty =
							state.locals[usize::from(local)].as_value_type();
						state.push(mir::ExprKind::LocalGet { local }, ty)
					})
					.collect();
				debug_assert_eq!(lanes.len(), usize::from(shape.lanes()));
				let lanes = state.list(lanes);
				mir::ExprKind::VectorNew { shape, lanes }
			}
			// `vector_extract_lanes<V>(vector)`: the vector kept in a
			// temporary, and one extraction of it per lane.
			Intrinsic::VectorExtractLanes => {
				let read = lane_read(self.vector_lane(callee));
				let (set, vector) = self.temporary(state, operand!());
				prefix.push(set);
				let local = vector.locals().next().expect("a vector's local");
				let lane_ty = read.shape().lane_type();
				let lanes: Vec<_> = (0..read.shape().lanes())
					.map(|lane| {
						let vector = state.push(
							mir::ExprKind::LocalGet { local },
							mir::ValueType::V128,
						);
						state.push(
							mir::ExprKind::ExtractLane { read, lane, vector },
							lane_ty,
						)
					})
					.collect();
				let values = state.list(lanes);
				mir::ExprKind::Values { values }
			}
			// `vector_extract_lane<V, L>(vector, lane)`: `lane` is zero-sized
			// (`const L`), evaluated for effects, and `L` is the immediate.
			Intrinsic::VectorExtractLane => {
				let read = lane_read(self.vector_lane(callee));
				let lane = self.vector_lane_index(callee);
				let vector = operand!();
				prefix.push(operand!());
				mir::ExprKind::ExtractLane { read, lane, vector }
			}
			// `vector_replace_lane<V, L>(vector, lane, value)`: `lane` is
			// zero-sized (`const L`), evaluated for effects, and `L` is the
			// immediate.
			Intrinsic::VectorReplaceLane => {
				let shape = shape(self.vector_lane(callee));
				let lane = self.vector_lane_index(callee);
				let vector = operand!();
				prefix.push(operand!());
				let value = operand!();
				mir::ExprKind::ReplaceLane {
					shape,
					lane,
					vector,
					value,
				}
			}
			// `global_get<G>(g)`/`global_set<G>(g, value)`: the handle `g` is
			// zero-sized and runs for its effects; `G` names the global, whose
			// value is one scalar (`Meters(u32)` is its `I32`).
			Intrinsic::GlobalGet | Intrinsic::GlobalSet => {
				let id = self.global_of(callee)?;
				prefix.push(operand!());
				let value = if intrinsic == Intrinsic::GlobalGet {
					debug_assert!(ty == self.globals[usize::from(id)].ty);
					state.push(mir::ExprKind::Global { id }, ty)
				} else {
					let value = operand!();
					state.push(mir::ExprKind::GlobalSet { id, value }, ty)
				};
				assert!(
					arguments.next().is_none(),
					"core intrinsic operand count"
				);
				return Ok(state.sequence(prefix, value));
			}
			// `memory_size<Mem>(mem)`, `memory_grow<Mem>(mem, delta)`: the
			// handle `mem` is zero-sized and runs for its effects; `Mem`
			// names the memory.
			Intrinsic::MemorySize => {
				let memory = self.memory_argument(callee, 0);
				prefix.push(operand!());
				mir::ExprKind::MemorySize { memory }
			}
			Intrinsic::MemoryGrow => {
				let memory = self.memory_argument(callee, 0);
				prefix.push(operand!());
				mir::ExprKind::MemoryGrow {
					memory,
					delta: operand!(),
				}
			}
			// `memory_fill<Mem>(dst, val, len)`.
			Intrinsic::MemoryFill => mir::ExprKind::MemoryFill {
				memory: self.memory_argument(callee, 0),
				dst: operand!(),
				value: operand!(),
				len: operand!(),
			},
			// `memory_copy<Size, SrcMem, DstMem>(dst, src, len)`.
			Intrinsic::MemoryCopy => mir::ExprKind::MemoryCopy {
				src_memory: self.memory_argument(callee, 1),
				dst_memory: self.memory_argument(callee, 2),
				dst: operand!(),
				src: operand!(),
				len: operand!(),
			},
		};
		assert!(arguments.next().is_none(), "core intrinsic operand count");
		let value = state.push(kind, ty);
		Ok(state.sequence(prefix, value))
	}

	/// The lane of the vector type an instance of a vector intrinsic names
	/// as its first type argument, `V`.
	fn vector_lane(&self, callee: FunctionInstance) -> Primitive {
		let vector = self.sema.types.list(callee.args)[0];
		let Type::Vector { lane } = *self.sema.types.resolve(vector) else {
			unreachable!("a vector intrinsic's `V: Vector` is a vector type")
		};
		lane
	}

	/// The constant lane index an instance of `vector_extract_lane` /
	/// `vector_replace_lane` names as its second type argument, `L`.
	fn vector_lane_index(&self, callee: FunctionInstance) -> u8 {
		let arg = self.sema.types.list(callee.args)[1];
		let Type::IntValue {
			bits,
			negative: false,
		} = *self.sema.types.resolve(arg)
		else {
			unreachable!(
				"a vector lane intrinsic's `L` is a non-negative value"
			)
		};
		u8::try_from(bits).expect("`L < V::LANES <= 16` fits in u8")
	}

	/// The memory an instance of a memory intrinsic names as its type
	/// argument at `position`.
	fn memory_argument(
		&mut self,
		callee: FunctionInstance,
		position: usize,
	) -> mir::MemoryId {
		let memory = self.sema.types.list(callee.args)[position];
		self.memory_of_type(memory)
	}

	/// The global a `global_get<G>`/`global_set<G>` instance names: its one
	/// type argument, a global's handle type.
	fn global_of(
		&mut self,
		callee: FunctionInstance,
	) -> Result<mir::GlobalId, ()> {
		let [handle] = *self.sema.types.list(callee.args) else {
			unreachable!("`global_get` and `global_set` take one type argument")
		};
		let Type::Global {
			global_index,
			type_args,
		} = *self.sema.types.resolve(handle)
		else {
			unreachable!("an instance's `G: Global` is a global's handle type")
		};
		self.global(GlobalInstance {
			global: global_index,
			args: type_args,
		})
	}
}

/// The shape an instruction reads a vector of `lane`s in.
fn shape(lane: Primitive) -> mir::Shape {
	match lane {
		Primitive::U8 | Primitive::I8 => mir::Shape::I8x16,
		Primitive::U16 | Primitive::I16 => mir::Shape::I16x8,
		Primitive::U32 | Primitive::I32 => mir::Shape::I32x4,
		Primitive::U64 | Primitive::I64 => mir::Shape::I64x2,
		Primitive::F32 => mir::Shape::F32x4,
		Primitive::F64 => mir::Shape::F64x2,
	}
}

/// How a lane of `lane` is extracted: a narrow one extended as its
/// signedness says, so it is held as its scalar type is.
fn lane_read(lane: Primitive) -> mir::LaneRead {
	match lane {
		Primitive::U8 => mir::LaneRead::I8x16U,
		Primitive::I8 => mir::LaneRead::I8x16S,
		Primitive::U16 => mir::LaneRead::I16x8U,
		Primitive::I16 => mir::LaneRead::I16x8S,
		Primitive::U32 | Primitive::I32 => mir::LaneRead::I32x4,
		Primitive::U64 | Primitive::I64 => mir::LaneRead::I64x2,
		Primitive::F32 => mir::LaneRead::F32x4,
		Primitive::F64 => mir::LaneRead::F64x2,
	}
}
