//! Places in linear memory: reading one, writing one, and taking its
//! address.
//!
//! Every place is reached through a pointer (`p.*`), with fields after it
//! (`p.*.x.y`), so it lowers to the pointer's address, evaluated once, a
//! constant byte offset (TIR's, the fields' offsets in declaration order
//! summed), the memory the pointer's type names, and, for an unsized place,
//! the counts it holds: the pointer's metadata, held in locals, of which a
//! field takes its own run. An element (`s[i]`) moves the address: it is
//! checked against the length, the slice's first count or the array's, and
//! scaled by the element's size, and the fields after it are the constant
//! offset. `Slice::len`, which the compiler supplies, reads the same length
//! (`sequence_length`); the address is the pointer's first part
//! (`sequence_base`). A write evaluates its value first and
//! the place's address after it, as an assignment to a local does; a
//! compound write then reads the place, applies the operation, and writes
//! it back through the same address.

use super::shapes::ScalarRange;
use super::{
	Body, FunctionInstance, FunctionState, LocalRun, Lowerer, binary_kind,
	canonical_narrow, mir,
};
use crate::ast::BinaryOp;
use crate::diagnostics::TextSpan;
use crate::tir::body::{ExprIdx, Place, PlaceIdx, PlaceKind};
use crate::tir::clauses::AssumptionEnvIdx;
use crate::tir::decls::FieldIdx;
use crate::tir::decls::FunctionIdx;
use crate::tir::layout::{
	MemoryForm, MemoryValue, Size, SizeIdx, UnsizedField, UnsizedLayout,
};
use crate::tir::types::Primitive;
use crate::tir::types::{GenericArgs, Type, TypeIndex};

/// Where a place's bytes are: `offset` bytes past the address `pointer`
/// computes, in `memory`. An unsized place's counts are in `metadata`, set
/// by `pointer`, so read after it; a sized place's is empty.
#[derive(Clone, Copy)]
struct Address {
	pointer: mir::ExprId,
	offset: u32,
	metadata: LocalRun,
	memory: mir::MemoryId,
}

/// A value in linear memory: its MIR type, whose scalars it holds, and TIR's
/// layout of it, which says where each is from the place's address.
#[derive(Clone, Copy)]
struct PlaceValue {
	ty: mir::ValueType,
	form: MemoryForm,
}

/// How a load or a store reads the address it accesses, once per scalar.
#[derive(Clone, Copy)]
enum AddressRead {
	/// The address expression itself, for a value of one scalar.
	Direct(mir::ExprId),
	/// The temporary holding the address, of its type, read again for
	/// each scalar.
	Temporary(LocalRun, mir::ValueType),
}

/// What a compound write applies to the value it reads.
#[derive(Clone, Copy)]
pub(super) enum Operation {
	/// A primitive scalar's operator.
	Primitive(BinaryOp),
	/// An operator trait's method: the impl's, or the trait's declaration
	/// that the place's type selects.
	Method {
		method: FunctionIdx,
		type_args: GenericArgs,
	},
}

/// A linear-memory place whose address has been evaluated once and spilled to
/// a temporary local so a `&mut` copy-out call can load before the call and
/// store back to the exact same address after the call without re-evaluating
/// side-effecting index expressions.
#[derive(Clone, Copy)]
pub(super) struct SpilledMemoryPlace {
	address: Address,
	read: AddressRead,
	place_value: PlaceValue,
}

impl Lowerer<'_> {
	/// `place`'s address. Its pointer may diverge (`Never`), in which case
	/// the caller returns it in place of the access.
	fn lower_place(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		place: PlaceIdx,
	) -> Result<Address, ()> {
		let data = *body.place(place);
		match data.kind {
			PlaceKind::Deref { pointer, memory } => {
				let pointer = self.lower_expr(body, state, pointer)?;
				let memory = body.resolve_ty(&mut self.sema.types, memory);
				let memory = self.substitute(memory, state.frame, &state.args);
				let memory = self.memory_of_type(memory);
				// A pointer with counts is held in locals: its address first.
				if state.ty(pointer) == mir::ValueType::Never
					|| self.signatures.scalars(&state.ty(pointer)).len() == 1
				{
					return Ok(Address {
						pointer,
						offset: 0,
						metadata: LocalRun::EMPTY,
						memory,
					});
				}
				let (set, locals) = self.temporary(state, pointer);
				let address = self.sequence_base(state, locals);
				Ok(Address {
					pointer: self.sequence(state, vec![set], address),
					offset: 0,
					metadata: LocalRun {
						start: locals.start + 1,
						len: locals.len - 1,
					},
					memory,
				})
			}
			PlaceKind::Field { object, field, .. } => {
				let address = self.lower_place(body, state, object)?;
				let object_ty = body
					.resolve_ty(&mut self.sema.types, body.place(object).ty);
				let object_ty =
					self.substitute(object_ty, state.frame, &state.args);
				let object_ty =
					self.normalize_type(object_ty, state.file_id, data.span)?;
				if address.metadata.len != 0 {
					return self.lower_unsized_field(
						state, data, address, object_ty, field,
					);
				}
				let offset = match self.sema.field_offset(
					self.strings,
					AssumptionEnvIdx::ROOT,
					object_ty,
					field,
				) {
					Ok(Some(offset)) => offset,
					Ok(None) => {
						self.unsupported(
							state.file_id,
							data.span,
							"a field of an aggregate with no linear-memory \
							 layout",
						)?;
						unreachable!()
					}
					// Checking reported a failure on this type.
					Err(_) => return Err(()),
				};
				let Ok(offset) = u32::try_from(offset) else {
					self.unsupported(
						state.file_id,
						data.span,
						"a field offset wider than u32",
					)?;
					unreachable!()
				};
				Ok(Address {
					offset: address.offset + offset,
					..address
				})
			}
			PlaceKind::Local(_) | PlaceKind::Temp(_) | PlaceKind::Static(_) => {
				unreachable!("linear-memory place expected in lower_place")
			}
			PlaceKind::Element { object, index } => {
				self.lower_element(body, state, data, object, index)
			}
		}
	}

	/// `object.field` where `object` is unsized, laid out over the counts
	/// in `address`: the field's offset, constant or read from them, and
	/// its own run of them.
	fn lower_unsized_field(
		&mut self,
		state: &mut FunctionState,
		data: Place,
		address: Address,
		object_ty: TypeIndex,
		field: FieldIdx,
	) -> Result<Address, ()> {
		let layout = self.unsized_layout_of(state, object_ty, data.span)?;
		debug_assert_eq!(layout.counts, address.metadata.len);
		let fields = self.sema.solver.layouts.unsized_fields(layout);
		let at = usize::from(field);
		let counts_end = fields
			.get(at + 1)
			.map_or(layout.counts, |next| next.counts_start);
		let UnsizedField {
			offset,
			counts_start,
		} = fields[at];
		let metadata = address
			.metadata
			.slice(ScalarRange::new(counts_start, counts_end - counts_start));
		let address = self.offset_by(state, address, offset, data.span)?;
		Ok(Address {
			metadata,
			..address
		})
	}

	/// The layout over its counts of `ty`, an unsized pointee lowering
	/// reached; one with none (a part with no linear-memory layout) is
	/// reported.
	fn unsized_layout_of(
		&mut self,
		state: &FunctionState,
		ty: TypeIndex,
		span: TextSpan,
	) -> Result<UnsizedLayout, ()> {
		match self
			.sema
			.unsized_layout(self.strings, AssumptionEnvIdx::ROOT, ty)
		{
			Ok(Some(layout)) => Ok(layout),
			Ok(None) => {
				self.unsupported(
					state.file_id,
					span,
					"a value with no linear-memory layout",
				)?;
				unreachable!()
			}
			// Checking reported a failure on this type.
			Err(_) => Err(()),
		}
	}

	/// `address` moved by `offset`, over its counts: a constant joins its
	/// offset, any other is added to its pointer, which sets the counts
	/// before they are read.
	fn offset_by(
		&mut self,
		state: &mut FunctionState,
		address: Address,
		offset: SizeIdx,
		span: TextSpan,
	) -> Result<Address, ()> {
		if let Size::Const(offset) = self.sema.solver.layouts.size(offset) {
			let Ok(offset) = u32::try_from(offset) else {
				self.unsupported(
					state.file_id,
					span,
					"a field offset wider than u32",
				)?;
				unreachable!()
			};
			return Ok(Address {
				offset: address.offset + offset,
				..address
			});
		}
		let ty = state.ty(address.pointer);
		let offset = self.lower_size(state, offset, address.metadata, ty);
		let pointer = state.push(
			mir::ExprKind::Binary {
				op: mir::BinaryOp::Add,
				lhs: address.pointer,
				rhs: offset,
			},
			ty,
		);
		Ok(Address { pointer, ..address })
	}

	/// `size` as arithmetic of type `ty` on the counts held in `counts`,
	/// unchecked: a size that overflows its memory's `Size` wraps.
	fn lower_size(
		&self,
		state: &mut FunctionState,
		size: SizeIdx,
		counts: LocalRun,
		ty: mir::ValueType,
	) -> mir::ExprId {
		let binary = |state: &mut FunctionState, op, lhs, rhs| {
			state.push(mir::ExprKind::Binary { op, lhs, rhs }, ty)
		};
		match self.sema.solver.layouts.size(size) {
			Size::Const(value) => state.push(
				mir::ExprKind::Int {
					value: value.cast_signed(),
				},
				ty,
			),
			Size::Count(at) => {
				assert!(at < counts.len, "a count of the value's");
				let local = mir::LocalIndex::new(counts.start + at);
				state.push(mir::ExprKind::LocalGet { local }, ty)
			}
			Size::Add(lhs, rhs) => {
				let lhs = self.lower_size(state, lhs, counts, ty);
				let rhs = self.lower_size(state, rhs, counts, ty);
				binary(state, mir::BinaryOp::Add, lhs, rhs)
			}
			Size::Mul(lhs, rhs) => {
				let lhs = self.lower_size(state, lhs, counts, ty);
				let rhs = self.lower_size(state, rhs, counts, ty);
				binary(state, mir::BinaryOp::Mul, lhs, rhs)
			}
			// `(size + align - 1) & -align`, `align` a power of two.
			Size::AlignUp(inner, align) => {
				let inner = self.lower_size(state, inner, counts, ty);
				let align = i64::from(align);
				let bump =
					state.push(mir::ExprKind::Int { value: align - 1 }, ty);
				let bumped = binary(state, mir::BinaryOp::Add, inner, bump);
				let mask = state.push(mir::ExprKind::Int { value: -align }, ty);
				binary(state, mir::BinaryOp::And, bumped, mask)
			}
		}
	}

	/// `sequence[index]`: the sequence's address, then the index, each
	/// evaluated once into a temporary; a trap unless `index < len`, compared
	/// unsigned; and the address `base + index * stride`. A sequence is any
	/// place (`p.*`, a field, an element): a slice's length is its first
	/// count, an array's its type's, and the constant offset of its place
	/// carries over to the element, as later fields' do. Every element has
	/// the sequence's other counts, so an unsized one's stride is its size
	/// over them.
	fn lower_element(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		element: Place,
		object: PlaceIdx,
		index: ExprIdx,
	) -> Result<Address, ()> {
		let (file_id, span) = (state.file_id, element.span);
		let sequence = *body.place(object);
		let memory = body.resolve_ty(
			&mut self.sema.types,
			body.place_memory(object)
				.expect("indexed sequence place is in linear memory"),
		);
		let memory = self.substitute(memory, state.frame, &state.args);
		let memory = self.memory_of_type(memory);
		let sequence_ty = body.resolve_ty(&mut self.sema.types, sequence.ty);
		let sequence_ty =
			self.substitute(sequence_ty, state.frame, &state.args);
		let sequence_ty = self.normalize_type(sequence_ty, file_id, span)?;
		let element_ty = body.resolve_ty(&mut self.sema.types, element.ty);
		let element_ty = self.substitute(element_ty, state.frame, &state.args);
		let element_ty = self.normalize_type(element_ty, file_id, span)?;
		let Address {
			pointer,
			offset,
			metadata,
			..
		} = self.lower_place(body, state, object)?;
		if state.ty(pointer) == mir::ValueType::Never {
			return Ok(Address {
				pointer,
				offset,
				metadata: LocalRun::EMPTY,
				memory,
			});
		}
		let length_count = u32::from(matches!(
			self.sema.types.resolve(sequence_ty),
			Type::Slice { .. }
		));
		let counts = LocalRun {
			start: metadata.start + length_count,
			len: metadata.len - length_count,
		};
		let stride = if counts.len == 0 {
			match self.sema.memory_layout(
				self.strings,
				AssumptionEnvIdx::ROOT,
				element_ty,
			) {
				Ok(Some(layout)) => {
					self.sema.solver.layouts.constant(layout.size)
				}
				Ok(None) => {
					self.unsupported(
						file_id,
						span,
						"an element with no linear-memory layout",
					)?;
					unreachable!()
				}
				// Checking reported a failure on this type.
				Err(_) => return Err(()),
			}
		} else {
			self.unsized_layout_of(state, element_ty, span)?.size
		};
		let (set_pointer, pointer_locals) = self.temporary(state, pointer);
		let mut prefix = vec![set_pointer];

		let index = self.lower_expr(body, state, index)?;
		if state.ty(index) == mir::ValueType::Never {
			return Ok(Address {
				pointer: self.sequence(state, prefix, index),
				offset,
				metadata: LocalRun::EMPTY,
				memory,
			});
		}
		let size_ty = state.ty(index);
		let (set_index, index_local) = self.temporary(state, index);
		prefix.push(set_index);
		let index = self.read_locals(state, index_local, size_ty);

		let base = self.sequence_base(state, pointer_locals);
		let length =
			self.sequence_length(state, metadata, sequence_ty, size_ty);

		let out_of_bounds = state.push(
			mir::ExprKind::Compare {
				op: mir::CompareOp::GeU,
				lhs: index,
				rhs: length,
			},
			mir::ValueType::I32,
		);
		let trap =
			state.push(mir::ExprKind::Unreachable, mir::ValueType::Never);
		prefix.push(state.push(
			mir::ExprKind::IfElse {
				condition: out_of_bounds,
				then: trap,
				otherwise: None,
			},
			mir::ValueType::Unit,
		));

		let address_ty = state.ty(base);
		// An index is the memory's `Size`, as wide as its addresses.
		debug_assert!(address_ty == size_ty);
		let address = match self.sema.solver.layouts.size(stride) {
			Size::Const(0) => base,
			stride_size => {
				let index = self.read_locals(state, index_local, size_ty);
				let scaled = match stride_size {
					Size::Const(1) => index,
					_ => {
						let stride =
							self.lower_size(state, stride, counts, size_ty);
						state.push(
							mir::ExprKind::Binary {
								op: mir::BinaryOp::Mul,
								lhs: index,
								rhs: stride,
							},
							size_ty,
						)
					}
				};
				state.push(
					mir::ExprKind::Binary {
						op: mir::BinaryOp::Add,
						lhs: base,
						rhs: scaled,
					},
					address_ty,
				)
			}
		};
		Ok(Address {
			pointer: self.sequence(state, prefix, address),
			offset,
			metadata: counts,
			memory,
		})
	}

	/// The address a pointer to a slice or an array holds, read from the
	/// temporaries `pointer` holding the pointer: its first scalar, the
	/// whole of a thin pointer.
	fn sequence_base(
		&self,
		state: &mut FunctionState,
		pointer: LocalRun,
	) -> mir::ExprId {
		let local = pointer.locals().next().expect("a pointer has an address");
		let ty = state.locals[usize::from(local)].ty;
		state.push(mir::ExprKind::LocalGet { local }, ty)
	}

	/// The length of the slice or array (`sequence_ty`, concrete) whose
	/// counts are in `metadata`, as `size_ty`, its memory's `Size`: a
	/// slice's first count, or an array's length, a constant.
	fn sequence_length(
		&self,
		state: &mut FunctionState,
		metadata: LocalRun,
		sequence_ty: TypeIndex,
		size_ty: mir::ValueType,
	) -> mir::ExprId {
		match metadata.locals().next() {
			Some(local) => {
				#[cfg(debug_assertions)]
				debug_assert_eq!(state.locals[usize::from(local)].ty, size_ty);
				state.push(mir::ExprKind::LocalGet { local }, size_ty)
			}
			None => {
				let Type::Array { length, .. } =
					*self.sema.types.resolve(sequence_ty)
				else {
					unreachable!("a sequence with no counts is an array")
				};
				let Type::IntValue { bits, .. } =
					*self.sema.types.resolve(length)
				else {
					unreachable!("a concrete array's length is a value")
				};
				state.push(mir::ExprKind::Int { value: bits as i64 }, size_ty)
			}
		}
	}

	/// A call of a function the compiler supplies, `callee` the
	/// declaration's instance (`[Self, M]` for `Slice`'s), on the value of
	/// `receiver`, evaluated once: `len` is the sequence's length, as
	/// `sequence_length` reads it.
	pub(super) fn lower_supplied(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		expr: ExprIdx,
		callee: FunctionInstance,
		receiver: ExprIdx,
		ty: mir::ValueType,
	) -> Result<mir::ExprId, ()> {
		let (file_id, span) = (state.file_id, body.span(expr));
		let intrinsics = &self.sema.decls.intrinsics;
		if intrinsics.slice_len != Some(callee.function) {
			self.unsupported(
				file_id,
				span,
				"a call of a function reference (`call_ref`)",
			)?;
			unreachable!()
		}
		let sequence_ty = self.sema.types.list(callee.args)[0];
		let sequence_ty = self.normalize_type(sequence_ty, file_id, span)?;
		let pointer = self.lower_expr(body, state, receiver)?;
		if state.ty(pointer) == mir::ValueType::Never {
			return Ok(pointer);
		}
		let (set, locals) = self.temporary(state, pointer);
		let metadata = LocalRun {
			start: locals.start + 1,
			len: locals.len - 1,
		};
		let value = self.sequence_length(state, metadata, sequence_ty, ty);
		#[cfg(debug_assertions)]
		debug_assert_eq!(state.ty(value), ty);
		Ok(self.sequence(state, vec![set], value))
	}

	/// The value stored at `place`, which must have bytes in linear memory.
	fn place_value(
		&mut self,
		body: &Body,
		state: &FunctionState,
		place: PlaceIdx,
	) -> Result<PlaceValue, ()> {
		let data = *body.place(place);
		let ty = body.resolve_ty(&mut self.sema.types, data.ty);
		let ty = self.substitute(ty, state.frame, &state.args);
		let ty = self.normalize_type(ty, state.file_id, data.span)?;
		let lowered = self.lower_type(ty, state.file_id, data.span)?;
		let form = match lowered {
			mir::ValueType::Never => None,
			_ => match self.sema.memory_form(
				self.strings,
				AssumptionEnvIdx::ROOT,
				ty,
			) {
				Ok(form) => form,
				// Checking reported a failure on this type.
				Err(_) => return Err(()),
			},
		};
		let Some(form) = form else {
			self.unsupported(
				state.file_id,
				data.span,
				"a value with no linear-memory layout in memory",
			)?;
			unreachable!()
		};
		// Lowering's shape and TIR's layout flatten a value in one order.
		debug_assert_eq!(
			self.sema.solver.layouts.scalar_count(form),
			self.signatures.scalars(&lowered).len(),
			"TIR's layout and lowering's shape hold the same scalars"
		);
		Ok(PlaceValue { ty: lowered, form })
	}

	/// How to read the address `pointer` computes once per scalar of
	/// `value`: directly for one scalar, or else through a temporary, with
	/// the store into it.
	fn address_read(
		&mut self,
		state: &mut FunctionState,
		pointer: mir::ExprId,
		value: PlaceValue,
	) -> (Option<mir::ExprId>, AddressRead) {
		if self.signatures.scalars(&value.ty).len() == 1 {
			return (None, AddressRead::Direct(pointer));
		}
		let ty = state.ty(pointer);
		let (set, locals) = self.temporary(state, pointer);
		(Some(set), AddressRead::Temporary(locals, ty))
	}

	/// One read of the address, as `address` says.
	fn read_address(
		&self,
		state: &mut FunctionState,
		address: AddressRead,
	) -> mir::ExprId {
		match address {
			AddressRead::Direct(pointer) => pointer,
			AddressRead::Temporary(locals, ty) => {
				self.read_locals(state, locals, ty)
			}
		}
	}

	/// A load of the value at `address`: one `PointerLoad` per scalar, at
	/// its offset in TIR's layout.
	fn load(
		&self,
		state: &mut FunctionState,
		address: Address,
		read: AddressRead,
		value: PlaceValue,
	) -> mir::ExprId {
		let layouts = &self.sema.solver.layouts;
		let loads: Vec<_> = self
			.signatures
			.scalars(&value.ty)
			.iter()
			.enumerate()
			.map(|(at, &ty)| {
				let pointer = self.read_address(state, read);
				let (primitive, offset) = layouts.scalar(value.form, at);
				let offset = u32::try_from(offset)
					.expect("a stack value's scalar offset fits u32");
				state.push(
					mir::ExprKind::PointerLoad {
						pointer,
						offset: address.offset + offset,
						memory: address.memory,
						access: load_access(primitive),
					},
					ty,
				)
			})
			.collect();
		match *loads {
			[] => state.push(mir::ExprKind::Noop, mir::ValueType::Unit),
			[load] => load,
			_ => {
				let values = state.list(loads);
				state.push(mir::ExprKind::Values { values }, value.ty)
			}
		}
	}

	/// A store of the value in the temporaries `values` to `address`: one
	/// `PointerStore` per scalar, at its offset in TIR's layout.
	fn store(
		&self,
		state: &mut FunctionState,
		address: Address,
		read: AddressRead,
		values: LocalRun,
		value: PlaceValue,
	) -> mir::ExprId {
		let layouts = &self.sema.solver.layouts;
		let stores: Vec<_> = values
			.locals()
			.enumerate()
			.map(|(at, local)| {
				let pointer = self.read_address(state, read);
				let ty = state.locals[usize::from(local)].ty;
				let scalar = state.push(mir::ExprKind::LocalGet { local }, ty);
				let (primitive, offset) = layouts.scalar(value.form, at);
				let offset = u32::try_from(offset)
					.expect("a stack value's scalar offset fits u32");
				state.push(
					mir::ExprKind::PointerStore {
						pointer,
						value: scalar,
						offset: address.offset + offset,
						memory: address.memory,
						access: store_access(primitive),
					},
					mir::ValueType::Unit,
				)
			})
			.collect();
		let stores = state.list(stores);
		state.push(
			mir::ExprKind::Sequence { statements: stores },
			mir::ValueType::Unit,
		)
	}

	/// `place` read: `p.*`, `p.*.x`. A zero-sized value takes no bytes, so
	/// only its pointer runs.
	pub(super) fn lower_load(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		place: PlaceIdx,
		ty: mir::ValueType,
	) -> Result<mir::ExprId, ()> {
		if ty == mir::ValueType::Never {
			// The place's value is uninhabited, so its pointer diverges.
			return Ok(self.lower_place(body, state, place)?.pointer);
		}
		let value = self.place_value(body, state, place)?;
		let address = self.lower_place(body, state, place)?;
		if state.ty(address.pointer) == mir::ValueType::Never {
			return Ok(address.pointer);
		}
		if value.ty == mir::ValueType::Unit {
			let drop = state.push(
				mir::ExprKind::Drop {
					value: address.pointer,
				},
				mir::ValueType::Unit,
			);
			let unit = state.push(mir::ExprKind::Noop, mir::ValueType::Unit);
			return Ok(self.sequence(state, vec![drop], unit));
		}
		let (set, read) = self.address_read(state, address.pointer, value);
		let load = self.load(state, address, read, value);
		Ok(self.sequence(state, set.into_iter().collect(), load))
	}

	/// `place.&`: the place's address, its fields' offset added, then its
	/// counts. A shared pointer to a place has the place's memory, so its
	/// width is the pointer's it was reached through.
	pub(super) fn lower_address_of(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		place: PlaceIdx,
		ty: mir::ValueType,
	) -> Result<mir::ExprId, ()> {
		let address = self.lower_place(body, state, place)?;
		let pointer_ty = state.ty(address.pointer);
		if pointer_ty == mir::ValueType::Never {
			return Ok(address.pointer);
		}
		let pointer = match address.offset {
			0 => address.pointer,
			offset => {
				let offset = state.push(
					mir::ExprKind::Int {
						value: i64::from(offset),
					},
					pointer_ty,
				);
				state.push(
					mir::ExprKind::Binary {
						op: mir::BinaryOp::Add,
						lhs: address.pointer,
						rhs: offset,
					},
					pointer_ty,
				)
			}
		};
		if address.metadata.len == 0 {
			return Ok(pointer);
		}
		let mut values = vec![pointer];
		for local in address.metadata.locals() {
			let ty = state.locals[usize::from(local)].ty;
			values.push(state.push(mir::ExprKind::LocalGet { local }, ty));
		}
		let values = state.list(values);
		Ok(state.push(mir::ExprKind::Values { values }, ty))
	}

	/// Evaluates `place`'s address once, spills it to a temporary local, and
	/// loads the value stored there, returning both the loaded value and the
	/// [`SpilledMemoryPlace`] for a subsequent copy-out write-back.
	pub(super) fn lower_load_and_spill_place(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		place: PlaceIdx,
	) -> Result<(mir::ExprId, Option<SpilledMemoryPlace>), ()> {
		let place_value = self.place_value(body, state, place)?;
		let address = self.lower_place(body, state, place)?;
		if state.ty(address.pointer) == mir::ValueType::Never {
			return Ok((address.pointer, None));
		}
		if place_value.ty == mir::ValueType::Unit {
			let drop = state.push(
				mir::ExprKind::Drop {
					value: address.pointer,
				},
				mir::ValueType::Unit,
			);
			return Ok((drop, None));
		}
		let pointer_ty = state.ty(address.pointer);
		let (set_pointer, pointer) = self.temporary(state, address.pointer);
		let read = AddressRead::Temporary(pointer, pointer_ty);
		let loaded = self.load(state, address, read, place_value);
		let spilled = SpilledMemoryPlace {
			address,
			read,
			place_value,
		};
		Ok((
			self.sequence(state, vec![set_pointer], loaded),
			Some(spilled),
		))
	}

	/// Stores `value` back into a previously spilled linear-memory place.
	pub(super) fn lower_store_spilled_place(
		&mut self,
		state: &mut FunctionState,
		spilled: SpilledMemoryPlace,
		value: mir::ExprId,
	) -> mir::ExprId {
		if state.ty(value) == mir::ValueType::Never {
			return value;
		}
		if spilled.place_value.ty == mir::ValueType::Unit {
			return value;
		}
		let (set_value, values) = self.temporary(state, value);
		let write = self.store(
			state,
			spilled.address,
			spilled.read,
			values,
			spilled.place_value,
		);
		self.sequence(state, vec![set_value], write)
	}

	/// `place = value`: the value runs first, then the place's address, then
	/// the write.
	pub(super) fn lower_store(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		place: PlaceIdx,
		value: ExprIdx,
	) -> Result<mir::ExprId, ()> {
		let value = self.lower_expr(body, state, value)?;
		self.lower_store_value(body, state, place, value)
	}

	pub(super) fn lower_store_value(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		place: PlaceIdx,
		value: mir::ExprId,
	) -> Result<mir::ExprId, ()> {
		let place_value = self.place_value(body, state, place)?;
		if state.ty(value) == mir::ValueType::Never {
			return Ok(value);
		}
		let (set_value, values) = self.temporary(state, value);
		let mut prefix = vec![set_value];
		let address = self.lower_place(body, state, place)?;
		if state.ty(address.pointer) == mir::ValueType::Never {
			return Ok(self.sequence(state, prefix, address.pointer));
		}
		let write = if place_value.ty == mir::ValueType::Unit {
			state.push(
				mir::ExprKind::Drop {
					value: address.pointer,
				},
				mir::ValueType::Unit,
			)
		} else {
			let (set_pointer, read) =
				self.address_read(state, address.pointer, place_value);
			prefix.extend(set_pointer);
			self.store(state, address, read, values, place_value)
		};
		Ok(self.sequence(state, prefix, write))
	}

	/// `place op= value`: the value runs first, then the place's address,
	/// held in a temporary; the place is read through it, `operation`
	/// applied, and the result written back through it.
	pub(super) fn lower_compound_store(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		place: PlaceIdx,
		value: ExprIdx,
		operation: Operation,
		span: TextSpan,
	) -> Result<mir::ExprId, ()> {
		let place_value = self.place_value(body, state, place)?;
		let ty = place_value.ty;
		let value = self.lower_expr(body, state, value)?;
		if state.ty(value) == mir::ValueType::Never {
			return Ok(value);
		}
		let (set_value, operand) = self.spill(state, value);
		let address = self.lower_place(body, state, place)?;
		if state.ty(address.pointer) == mir::ValueType::Never {
			return Ok(self.sequence(state, vec![set_value], address.pointer));
		}
		// Read and written back, so the address is always a temporary.
		let pointer_ty = state.ty(address.pointer);
		let (set_pointer, pointer) = self.temporary(state, address.pointer);
		let address_read = AddressRead::Temporary(pointer, pointer_ty);
		let read = self.load(state, address, address_read, place_value);
		let result = match operation {
			Operation::Primitive(op) => {
				let MemoryForm::Scalars {
					value: MemoryValue::Scalar(primitive),
					..
				} = place_value.form
				else {
					unreachable!("a primitive operator's place is a primitive")
				};
				let Some(kind) = binary_kind(op, primitive, read, operand)
				else {
					unreachable!("a compound store's operator is arithmetic")
				};
				let result = state.push(kind, ty);
				canonical_narrow(state, result, primitive)
			}
			Operation::Method { method, type_args } => {
				let (callee, callee_id) =
					self.callee(body, state, method, type_args, span)?;
				// The checked signature's count; nothing about the callee is
				// lowered for it.
				let param_count = self.sema.functions
					[usize::from(callee.function)]
				.param_types()
				.len();
				if param_count != 2 {
					self.unsupported(
						state.file_id,
						span,
						"a compound assignment method that is not a binary \
						 operator",
					)?;
					unreachable!()
				}
				self.build_call(state, callee_id, vec![read, operand], ty)
			}
		};
		let (set_result, results) = self.temporary(state, result);
		let write =
			self.store(state, address, address_read, results, place_value);
		Ok(self.sequence(
			state,
			vec![set_value, set_pointer, set_result],
			write,
		))
	}
}

/// How a load reads a scalar laid out as `value`: a narrow one extended
/// as its signedness says, a vector as aligned as its lane.
fn load_access(value: MemoryValue) -> mir::LoadAccess {
	let primitive = match value {
		MemoryValue::Scalar(primitive) => primitive,
		MemoryValue::Vector { .. } | MemoryValue::V128 => {
			return mir::LoadAccess::V128 {
				align_log2: value.align().trailing_zeros() as u8,
			};
		}
	};
	match primitive {
		Primitive::U8 => mir::LoadAccess::I8U,
		Primitive::I8 => mir::LoadAccess::I8S,
		Primitive::U16 => mir::LoadAccess::I16U,
		Primitive::I16 => mir::LoadAccess::I16S,
		Primitive::U32 | Primitive::I32 => mir::LoadAccess::I32,
		Primitive::U64 | Primitive::I64 => mir::LoadAccess::I64,
		Primitive::F32 => mir::LoadAccess::F32,
		Primitive::F64 => mir::LoadAccess::F64,
	}
}

/// How a store writes a scalar laid out as `value`.
fn store_access(value: MemoryValue) -> mir::StoreAccess {
	let primitive = match value {
		MemoryValue::Scalar(primitive) => primitive,
		MemoryValue::Vector { .. } | MemoryValue::V128 => {
			return mir::StoreAccess::V128 {
				align_log2: value.align().trailing_zeros() as u8,
			};
		}
	};
	match primitive {
		Primitive::U8 | Primitive::I8 => mir::StoreAccess::I8,
		Primitive::U16 | Primitive::I16 => mir::StoreAccess::I16,
		Primitive::U32 | Primitive::I32 => mir::StoreAccess::I32,
		Primitive::U64 | Primitive::I64 => mir::StoreAccess::I64,
		Primitive::F32 => mir::StoreAccess::F32,
		Primitive::F64 => mir::StoreAccess::F64,
	}
}
