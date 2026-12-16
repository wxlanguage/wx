//! Memory layout: where the bytes of a value sit in linear memory.
//!
//! A struct's or tuple's fields are placed one after another, each at the
//! next offset its alignment allows, and the whole is padded to its own
//! alignment, the largest of its fields'. They are placed in descending
//! alignment, which leaves the least padding (a stable sort, so fields of one
//! alignment keep their declaration order), or in declaration order for a
//! struct marked `#[fixed_order]`. A tuple is always sorted. A slice is its
//! address and then its length, and an address is as wide as its memory's
//! `Size`. Zero-sized values (`!`, a function item, a memory's or a global's
//! handle) take no bytes and have alignment 1.
//!
//! This is the one place layout is decided: constant evaluation reads and
//! writes allocations by it, and lowering places values by it. Offsets are
//! physical (where the bytes are) but indexed by declaration, as rustc's
//! `FieldsShape::Arbitrary` keeps them.
//!
//! Only aggregates are remembered. A struct or a tuple is keyed by its
//! normalized type, and only when that type is concrete, so the key needs no
//! scope. Its layout is stored once per distinct content, as rustc interns
//! its `LayoutData`: `Pair<u32, u8>` and `(u32, u8)` are two keys and one
//! layout. Anything else is a direct mapping and is never stored. A layout's
//! fields and scalars are rows of two columns shared by every layout
//! (`Layouts::field_offsets`, `Layouts::scalars`), and it holds a run of
//! each.
//!
//! An unsized value (a slice, or a struct or a tuple holding one) is laid out
//! over the counts a pointer to it carries, its flattened metadata: its size
//! and its fields' offsets are `Size` expressions over them, its alignment a
//! number. Its sized fields are placed first, as a sized aggregate's are, and
//! its unsized ones after them in declaration order, so every sized field and
//! the first unsized one have constant offsets. A slice of an unsized type is
//! rectangular: each element has the slice's inner counts, so one stride.
//!
//! This is memory only. How a value is held on the Wasm stack (its scalars'
//! types, and which of them each field is) is lowering's
//! (`tir/lower/shapes.rs`), its only reader.

use std::hash::BuildHasher;

use hashbrown::HashTable;
use rustc_hash::{FxBuildHasher, FxHashMap};

use super::clauses::AssumptionEnvIdx;
use super::decls::{FieldIdx, FieldOrder, StructIdx};
use super::finiteness::FiniteType;
use super::signatures::Semantics;
use super::solver::{
	NormalizationDepth, RewriteMode, SolverError, metadata_len,
};
use super::types::{Primitive, Type, TypeIndex, TypeList};
use crate::ast::StringInterner;
use crate::index::index_newtype;

index_newtype!(AggregateIdx);
index_newtype!(UnsizedIdx);
index_newtype!(SizeIdx);

/// A byte count over a value's counts, the flattened metadata of a pointer
/// to it: `Count(i)` is its `i`-th count, held as the memory's `Size`.
/// Interned, and folded as it is built, so a constant is always `Const`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) enum Size {
	Const(u64),
	Count(u32),
	Add(SizeIdx, SizeIdx),
	Mul(SizeIdx, SizeIdx),
	/// The next multiple of the alignment, a power of two.
	AlignUp(SizeIdx, u32),
}

/// An unsized value's layout over its `counts` counts: its size and
/// alignment, and its fields in `Layouts::unsized_fields`, none for a slice.
#[derive(Clone, Copy)]
pub(super) struct UnsizedLayout {
	pub(super) size: SizeIdx,
	pub(super) align: u32,
	pub(super) counts: u32,
	fields: FieldList,
}

/// A field of an unsized aggregate: its offset, and where its own counts
/// start among the aggregate's.
#[derive(Clone, Copy)]
pub(super) struct UnsizedField {
	pub(super) offset: SizeIdx,
	pub(super) counts_start: u32,
}

/// How a field or an element is laid out: in a fixed number of bytes, or
/// over its counts.
#[derive(Clone, Copy)]
enum PartLayout {
	Sized(Layout),
	Unsized(UnsizedLayout),
}

impl PartLayout {
	fn align(self) -> u32 {
		match self {
			Self::Sized(layout) => layout.align,
			Self::Unsized(layout) => layout.align,
		}
	}

	fn counts(self) -> u32 {
		match self {
			Self::Sized(_) => 0,
			Self::Unsized(layout) => layout.counts,
		}
	}
}

/// Size and alignment of a value in linear memory.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) struct Layout {
	pub(super) size: u64,
	pub(super) align: u32,
}

/// A struct's or a tuple's layout: its size and alignment, and its rows in
/// `Layouts`' columns.
#[derive(Clone, Copy)]
struct AggregateLayout {
	layout: Layout,
	fields: FieldList,
	scalars: ScalarList,
}

/// A run of `Layouts::field_offsets`: one row per field, by declared index.
#[derive(Clone, Copy)]
struct FieldList {
	start: u32,
	len: u32,
}

/// A run of `Layouts::scalars`: one row per Wasm value, in declaration
/// pre-order.
#[derive(Clone, Copy)]
struct ScalarList {
	start: u32,
	len: u32,
}

fn rows<T>(column: &[T], start: u32, len: u32) -> &[T] {
	&column[start as usize..(start + len) as usize]
}

/// What an aggregate's layout is remembered by: its normalized type, read
/// from the interner, so equal types give equal keys.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum AggregateKey {
	Struct(StructIdx, TypeList),
	Tuple(TypeList),
}

/// The layouts the solver has computed.
#[derive(Default)]
pub(super) struct Layouts {
	keys: FxHashMap<AggregateKey, AggregateIdx>,
	aggregates: Vec<AggregateLayout>,
	/// Each field's byte offset from its aggregate's start.
	field_offsets: Vec<u64>,
	/// Each Wasm value an aggregate holds, nested aggregates flattened, in
	/// declaration order: its primitive and its byte offset from the
	/// aggregate's start. An array field holds none: an aggregate holding
	/// one is no `StackValue`, so it is never one value.
	scalars: Vec<(MemoryValue, u64)>,
	/// The index of every aggregate layout, found by its contents.
	lookup: HashTable<AggregateIdx>,
	hasher: FxBuildHasher,
	/// Unsized layouts of concrete types, by their normalized type.
	unsized_keys: FxHashMap<TypeIndex, UnsizedIdx>,
	unsized_layouts: Vec<UnsizedLayout>,
	unsized_fields: Vec<UnsizedField>,
	sizes: Vec<Size>,
	size_keys: FxHashMap<Size, SizeIdx>,
}

/// One Wasm value as linear memory holds it, which picks the load or the
/// store that reads or writes it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) enum MemoryValue {
	/// A primitive, as many bytes as its alignment.
	Scalar(Primitive),
	/// A `v128` holding `lane`s: 16 bytes aligned as one lane, so it has
	/// the layout of its lanes' array (`[f32; 4]` for `f32x4`).
	Vector { lane: Primitive },
	/// A `v128` as bits: 16 bytes aligned as their size, as a primitive is.
	V128,
}

impl MemoryValue {
	pub(super) fn size(self) -> u32 {
		match self {
			Self::Scalar(primitive) => primitive.size(),
			Self::Vector { .. } | Self::V128 => 16,
		}
	}

	pub(super) fn align(self) -> u32 {
		match self {
			Self::Scalar(primitive) | Self::Vector { lane: primitive } => {
				primitive.size()
			}
			Self::V128 => 16,
		}
	}
}

/// The form a value takes in linear memory: its layout and where its scalars
/// are. What a field contributes to its aggregate, and what a load or a store
/// reads its scalars' offsets from (`Layouts::scalar`).
#[derive(Clone, Copy)]
pub(super) enum MemoryForm {
	/// No bytes and no values.
	Empty,
	/// `count` values of `value`, one after another: one for a primitive
	/// or a vector type or an address, two for a slice (its address and its
	/// length).
	Scalars {
		value: MemoryValue,
		count: u32,
	},
	Aggregate(AggregateIdx),
	/// An array of a known length: its elements' bytes, one after another,
	/// and no values (`memory_values` repeats its element's).
	Array(Layout),
}

impl Layouts {
	pub(super) fn size(&self, index: SizeIdx) -> Size {
		self.sizes[usize::from(index)]
	}

	pub(super) fn unsized_layout(&self, index: UnsizedIdx) -> UnsizedLayout {
		self.unsized_layouts[usize::from(index)]
	}

	/// Each field's offset and counts, by declared index.
	pub(super) fn unsized_fields(
		&self,
		layout: UnsizedLayout,
	) -> &[UnsizedField] {
		rows(&self.unsized_fields, layout.fields.start, layout.fields.len)
	}

	fn intern_size(&mut self, size: Size) -> SizeIdx {
		if let Some(&index) = self.size_keys.get(&size) {
			return index;
		}
		let index = SizeIdx::new(u32::try_from(self.sizes.len()).unwrap());
		self.sizes.push(size);
		self.size_keys.insert(size, index);
		index
	}

	pub(super) fn constant(&mut self, value: u64) -> SizeIdx {
		self.intern_size(Size::Const(value))
	}

	fn add(
		&mut self,
		lhs: SizeIdx,
		rhs: SizeIdx,
	) -> Result<SizeIdx, SolverError> {
		Ok(match (self.size(lhs), self.size(rhs)) {
			(Size::Const(a), Size::Const(b)) => {
				self.constant(a.checked_add(b).ok_or(SolverError::Overflow)?)
			}
			(Size::Const(0), _) => rhs,
			(_, Size::Const(0)) => lhs,
			_ => self.intern_size(Size::Add(lhs, rhs)),
		})
	}

	fn mul(
		&mut self,
		lhs: SizeIdx,
		rhs: SizeIdx,
	) -> Result<SizeIdx, SolverError> {
		Ok(match (self.size(lhs), self.size(rhs)) {
			(Size::Const(a), Size::Const(b)) => {
				self.constant(a.checked_mul(b).ok_or(SolverError::Overflow)?)
			}
			(Size::Const(0), _) | (_, Size::Const(1)) => lhs,
			(_, Size::Const(0)) | (Size::Const(1), _) => rhs,
			_ => self.intern_size(Size::Mul(lhs, rhs)),
		})
	}

	/// The largest power of two `size` is always a multiple of, at most
	/// 2^32, which no alignment exceeds.
	fn known_alignment(&self, size: SizeIdx) -> u64 {
		const LIMIT: u64 = 1 << 32;
		match self.size(size) {
			Size::Const(0) => LIMIT,
			Size::Const(value) => (1 << value.trailing_zeros()).min(LIMIT),
			Size::Count(_) => 1,
			Size::Add(lhs, rhs) => {
				self.known_alignment(lhs).min(self.known_alignment(rhs))
			}
			Size::Mul(lhs, rhs) => (self.known_alignment(lhs)
				* self.known_alignment(rhs))
			.min(LIMIT),
			Size::AlignUp(inner, align) => {
				self.known_alignment(inner).max(u64::from(align))
			}
		}
	}

	fn align_up(
		&mut self,
		size: SizeIdx,
		align: u32,
	) -> Result<SizeIdx, SolverError> {
		Ok(match self.size(size) {
			_ if self.known_alignment(size) >= u64::from(align) => size,
			Size::Const(value) => self.constant(
				value
					.checked_next_multiple_of(u64::from(align))
					.ok_or(SolverError::Overflow)?,
			),
			_ => self.intern_size(Size::AlignUp(size, align)),
		})
	}

	/// `size` with every count moved `by` places, as a part's size reads
	/// its counts where they are among its whole's.
	fn shift(
		&mut self,
		size: SizeIdx,
		by: u32,
	) -> Result<SizeIdx, SolverError> {
		if by == 0 {
			return Ok(size);
		}
		Ok(match self.size(size) {
			Size::Const(_) => size,
			Size::Count(at) => self.intern_size(Size::Count(at + by)),
			Size::Add(lhs, rhs) => {
				let (lhs, rhs) = (self.shift(lhs, by)?, self.shift(rhs, by)?);
				self.add(lhs, rhs)?
			}
			Size::Mul(lhs, rhs) => {
				let (lhs, rhs) = (self.shift(lhs, by)?, self.shift(rhs, by)?);
				self.mul(lhs, rhs)?
			}
			Size::AlignUp(inner, align) => {
				let inner = self.shift(inner, by)?;
				self.align_up(inner, align)?
			}
		})
	}

	/// A part's size among its whole's counts, its own starting at `counts_start`.
	fn part_size(
		&mut self,
		part: PartLayout,
		counts_start: u32,
	) -> Result<SizeIdx, SolverError> {
		match part {
			PartLayout::Sized(layout) => Ok(self.constant(layout.size)),
			PartLayout::Unsized(layout) => {
				self.shift(layout.size, counts_start)
			}
		}
	}

	/// An unsized layout with its fields' rows appended.
	fn store_unsized(
		&mut self,
		size: SizeIdx,
		align: u32,
		counts: u32,
		fields: &[UnsizedField],
	) -> UnsizedLayout {
		let start = u32::try_from(self.unsized_fields.len()).unwrap();
		self.unsized_fields.extend_from_slice(fields);
		UnsizedLayout {
			size,
			align,
			counts,
			fields: FieldList {
				start,
				len: u32::try_from(fields.len()).unwrap(),
			},
		}
	}

	/// Each field's byte offset, by declared index.
	pub(super) fn field_offsets(&self, index: AggregateIdx) -> &[u64] {
		let fields = self.aggregates[usize::from(index)].fields;
		rows(&self.field_offsets, fields.start, fields.len)
	}

	/// Each Wasm value's primitive and byte offset, in declaration order.
	pub(super) fn scalars(&self, index: AggregateIdx) -> &[(MemoryValue, u64)] {
		let scalars = self.aggregates[usize::from(index)].scalars;
		rows(&self.scalars, scalars.start, scalars.len)
	}

	/// How many Wasm values `form` holds.
	pub(super) fn scalar_count(&self, form: MemoryForm) -> usize {
		match form {
			MemoryForm::Empty | MemoryForm::Array(_) => 0,
			MemoryForm::Scalars { count, .. } => count as usize,
			MemoryForm::Aggregate(index) => {
				self.aggregates[usize::from(index)].scalars.len as usize
			}
		}
	}

	/// `form`'s Wasm value `at`: the primitive it is in memory and its
	/// byte offset from the start.
	pub(super) fn scalar(
		&self,
		form: MemoryForm,
		at: usize,
	) -> (MemoryValue, u64) {
		match form {
			MemoryForm::Scalars { value, count } => {
				assert!(at < count as usize, "a scalar of the value");
				(value, u64::try_from(at).unwrap() * u64::from(value.size()))
			}
			MemoryForm::Aggregate(index) => self.scalars(index)[at],
			MemoryForm::Empty | MemoryForm::Array(_) => {
				unreachable!("an empty value or an array holds no scalar")
			}
		}
	}

	pub(super) fn layout(&self, form: MemoryForm) -> Layout {
		match form {
			MemoryForm::Empty => Layout { size: 0, align: 1 },
			MemoryForm::Scalars { value, count } => Layout {
				size: u64::from(value.size()) * u64::from(count),
				align: value.align(),
			},
			MemoryForm::Aggregate(index) => {
				self.aggregates[usize::from(index)].layout
			}
			MemoryForm::Array(layout) => layout,
		}
	}

	/// Places `fields` (in declaration order) in `order` and stores the
	/// layout, once per distinct content.
	fn place(
		&mut self,
		fields: &[MemoryForm],
		order: FieldOrder,
	) -> Result<AggregateIdx, SolverError> {
		let layouts: Vec<Layout> =
			fields.iter().map(|&field| self.layout(field)).collect();
		let placed =
			placement(order, layouts.iter().map(|layout| Some(layout.align)));
		let (mut size, mut align) = (0u64, 1u32);
		let mut offsets = vec![0u64; fields.len()];
		for at in placed {
			size = size
				.checked_next_multiple_of(u64::from(layouts[at].align))
				.ok_or(SolverError::Overflow)?;
			offsets[at] = size;
			size = size
				.checked_add(layouts[at].size)
				.ok_or(SolverError::Overflow)?;
			align = align.max(layouts[at].align);
		}
		let size = size
			.checked_next_multiple_of(u64::from(align))
			.ok_or(SolverError::Overflow)?;

		let mut scalars = Vec::new();
		for (&field, &base) in fields.iter().zip(&offsets) {
			match field {
				MemoryForm::Empty | MemoryForm::Array(_) => {}
				MemoryForm::Scalars { value, count } => {
					scalars.extend((0..count).map(|at| {
						(value, base + u64::from(at) * u64::from(value.size()))
					}))
				}
				MemoryForm::Aggregate(index) => scalars.extend(
					self.scalars(index)
						.iter()
						.map(|&(primitive, offset)| (primitive, base + offset)),
				),
			}
		}

		let layout = Layout { size, align };
		Ok(self.intern(layout, &offsets, &scalars))
	}

	/// The index of the layout with these rows, stored only if no equal one
	/// is: its rows are appended to the columns then.
	fn intern(
		&mut self,
		layout: Layout,
		field_offsets: &[u64],
		scalars: &[(MemoryValue, u64)],
	) -> AggregateIdx {
		let hash = self.hasher.hash_one((layout, field_offsets, scalars));
		let Self {
			aggregates,
			field_offsets: offset_column,
			scalars: scalar_column,
			lookup,
			hasher,
			..
		} = self;
		if let Some(&index) = lookup.find(hash, |&index| {
			let aggregate = &aggregates[usize::from(index)];
			contents(aggregate, offset_column, scalar_column)
				== (layout, field_offsets, scalars)
		}) {
			return index;
		}
		let index = AggregateIdx::new(u32::try_from(aggregates.len()).unwrap());
		aggregates.push(AggregateLayout {
			layout,
			fields: FieldList {
				start: u32::try_from(offset_column.len()).unwrap(),
				len: u32::try_from(field_offsets.len()).unwrap(),
			},
			scalars: ScalarList {
				start: u32::try_from(scalar_column.len()).unwrap(),
				len: u32::try_from(scalars.len()).unwrap(),
			},
		});
		offset_column.extend_from_slice(field_offsets);
		scalar_column.extend_from_slice(scalars);
		lookup.insert_unique(hash, index, |&index| {
			let aggregate = &aggregates[usize::from(index)];
			hasher.hash_one(contents(aggregate, offset_column, scalar_column))
		});
		index
	}
}

/// The order fields are placed in, given each one's alignment, `None` for an
/// unsized field: declaration order, or for `Optimal` the sized fields by
/// descending alignment (a stable sort, so fields of one alignment keep their
/// order) and the unsized ones after them in declaration order.
fn placement(
	order: FieldOrder,
	aligns: impl Iterator<Item = Option<u32>>,
) -> Vec<usize> {
	let aligns: Vec<Option<u32>> = aligns.collect();
	let mut placed: Vec<usize> = (0..aligns.len()).collect();
	if order == FieldOrder::Optimal {
		placed.sort_by_key(|&at| match aligns[at] {
			Some(align) => (false, std::cmp::Reverse(align)),
			None => (true, std::cmp::Reverse(0)),
		});
	}
	placed
}

/// What an aggregate layout is compared and hashed by: its size and
/// alignment, and its rows.
fn contents<'a>(
	aggregate: &AggregateLayout,
	field_offsets: &'a [u64],
	scalars: &'a [(MemoryValue, u64)],
) -> (Layout, &'a [u64], &'a [(MemoryValue, u64)]) {
	(
		aggregate.layout,
		rows(field_offsets, aggregate.fields.start, aggregate.fields.len),
		rows(scalars, aggregate.scalars.start, aggregate.scalars.len),
	)
}

impl Semantics {
	/// The layout of a value of `ty` in linear memory. `None` when the
	/// compiler does not know its bytes: some part of it is abstract (a
	/// parameter, a projection that does not reduce, an address into a memory
	/// not known yet), or it is a reference, which Wasm keeps out of linear
	/// memory. An infinite type is `Poisoned`: finiteness reported it where
	/// its cycle closed.
	pub(super) fn memory_layout(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
	) -> Result<Option<Layout>, SolverError> {
		let form = self.memory_form(strings, assumption_context, ty)?;
		Ok(form.map(|form| self.solver.layouts.layout(form)))
	}

	/// The layout of a value of `ty`, as `memory_layout` answers it, and
	/// the values it holds: each one's primitive and its byte offset, in
	/// declaration order (an aggregate's `values`; an array's element's,
	/// once per element, as static data writes it).
	pub(super) fn memory_values(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
	) -> Result<Option<(Layout, Box<[(MemoryValue, u64)]>)>, SolverError> {
		let Some(form) = self.memory_form(strings, assumption_context, ty)?
		else {
			return Ok(None);
		};
		let values = match form {
			MemoryForm::Empty => Box::default(),
			MemoryForm::Scalars { value, count } => (0..count)
				.map(|at| (value, u64::from(at) * u64::from(value.size())))
				.collect(),
			MemoryForm::Aggregate(index) => {
				self.solver.layouts.scalars(index).into()
			}
			MemoryForm::Array(_) => {
				let ty = self.normalize(
					strings,
					assumption_context,
					ty,
					NormalizationDepth::Shallow,
					RewriteMode::TypesAndValues,
				)?;
				let Type::Array { of, .. } = *self.types.resolve(ty) else {
					unreachable!("an array's form is an array's")
				};
				let Some((element, values)) =
					self.memory_values(strings, assumption_context, of)?
				else {
					unreachable!(
						"an array with a layout has an element with one"
					)
				};
				let count = match element.size {
					0 => 0,
					size => self.solver.layouts.layout(form).size / size,
				};
				(0..count)
					.flat_map(|at| {
						values.iter().map(move |&(primitive, offset)| {
							(primitive, at * element.size + offset)
						})
					})
					.collect()
			}
		};
		Ok(Some((self.solver.layouts.layout(form), values)))
	}

	/// Where a value of `ty`'s bytes and scalars are, as `memory_layout`
	/// answers its layout; read a scalar's offset with
	/// `Layouts::scalar`, with no copy of the aggregate's rows.
	pub(super) fn memory_form(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
	) -> Result<Option<MemoryForm>, SolverError> {
		let ty = self.finite(strings, assumption_context, ty)?;
		self.finite_form(strings, ty)
	}

	/// The layout of a struct or a tuple, as `memory_layout` answers it.
	/// `None` for any other type, too.
	pub(super) fn aggregate_layout(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
	) -> Result<Option<AggregateIdx>, SolverError> {
		let form = self.memory_form(strings, assumption_context, ty)?;
		Ok(match form {
			Some(MemoryForm::Aggregate(index)) => Some(index),
			_ => None,
		})
	}

	/// The byte offset of `field` in a sized value of `ty`, normalized: a
	/// struct's, a tuple's or an enum's field. `None` when `ty` has no
	/// constant layout; an unsized one's is its `unsized_layout`'s.
	pub(super) fn field_offset(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
		field: FieldIdx,
	) -> Result<Option<u64>, SolverError> {
		// An enum is laid out as its repr, its one field.
		if let Type::Enum { .. } = *self.types.resolve(ty) {
			return Ok(Some(0));
		}
		let layout = self.aggregate_layout(strings, assumption_context, ty)?;
		Ok(layout.map(|index| {
			self.solver.layouts.field_offsets(index)[usize::from(field)]
		}))
	}

	/// The layout of an unsized value of `ty` over its counts: a slice, an
	/// array of an unsized element, or a struct or a tuple holding one.
	/// `None` when `ty` is sized, or some part of it has no layout.
	pub(super) fn unsized_layout(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
	) -> Result<Option<UnsizedLayout>, SolverError> {
		let ty = self.finite(strings, assumption_context, ty)?;
		self.finite_unsized(strings, ty)
	}

	fn part_layout(
		&mut self,
		strings: &StringInterner,
		ty: FiniteType,
	) -> Result<Option<PartLayout>, SolverError> {
		if let Some(form) = self.finite_form(strings, ty)? {
			let layout = self.solver.layouts.layout(form);
			return Ok(Some(PartLayout::Sized(layout)));
		}
		Ok(self.finite_unsized(strings, ty)?.map(PartLayout::Unsized))
	}

	fn finite_unsized(
		&mut self,
		strings: &StringInterner,
		ty: FiniteType,
	) -> Result<Option<UnsizedLayout>, SolverError> {
		let ty =
			self.normalize_finite(strings, ty, NormalizationDepth::Deep)?;
		let concrete = !self.types.has_param(ty.ty())
			&& !self.types.has_projection(ty.ty());
		if concrete
			&& let Some(&index) = self.solver.layouts.unsized_keys.get(&ty.ty())
		{
			return Ok(Some(self.solver.layouts.unsized_layout(index)));
		}
		let layout = match *self.types.resolve(ty.ty()) {
			// Its length is its first count, its element's counts after it.
			Type::Slice { .. } => {
				let [element] = self.parts(ty)[..] else {
					unreachable!("a slice's one part is its element")
				};
				let Some(element) = self.part_layout(strings, element)? else {
					return Ok(None);
				};
				let layouts = &mut self.solver.layouts;
				let stride = layouts.part_size(element, 1)?;
				let length = layouts.intern_size(Size::Count(0));
				let size = layouts.mul(length, stride)?;
				layouts.store_unsized(
					size,
					element.align(),
					1 + element.counts(),
					&[],
				)
			}
			Type::Array { length, .. } => {
				let length = self.normalize(
					strings,
					ty.env(),
					length,
					NormalizationDepth::Shallow,
					RewriteMode::TypesAndValues,
				)?;
				let Type::IntValue { bits, .. } = *self.types.resolve(length)
				else {
					return Ok(None);
				};
				let [element] = self.parts(ty)[..] else {
					unreachable!("an array's one part is its element")
				};
				let Some(PartLayout::Unsized(element)) =
					self.part_layout(strings, element)?
				else {
					return Ok(None);
				};
				let layouts = &mut self.solver.layouts;
				let length = layouts.constant(bits);
				let size = layouts.mul(length, element.size)?;
				layouts.store_unsized(size, element.align, element.counts, &[])
			}
			Type::Struct { .. } | Type::Tuple { .. } => {
				let Some(layout) = self.unsized_aggregate(strings, ty)? else {
					return Ok(None);
				};
				layout
			}
			_ => return Ok(None),
		};
		let layouts = &mut self.solver.layouts;
		if concrete {
			let index = UnsizedIdx::new(
				u32::try_from(layouts.unsized_layouts.len()).unwrap(),
			);
			layouts.unsized_layouts.push(layout);
			layouts.unsized_keys.insert(ty.ty(), index);
		}
		Ok(Some(layout))
	}

	/// A struct or a tuple with an unsized field: each field's counts after
	/// the fields' before it in declaration order, and each placed after
	/// those before it in `placement`'s order. `None` when every field is
	/// sized or one has no layout.
	fn unsized_aggregate(
		&mut self,
		strings: &StringInterner,
		ty: FiniteType,
	) -> Result<Option<UnsizedLayout>, SolverError> {
		let order = match *self.types.resolve(ty.ty()) {
			Type::Struct { struct_index, .. } => {
				self.decls.structs[usize::from(struct_index)].order
			}
			_ => FieldOrder::Optimal,
		};
		let parts = self.parts(ty);
		let mut fields = Vec::with_capacity(parts.len());
		for part in parts {
			let Some(layout) = self.part_layout(strings, part)? else {
				return Ok(None);
			};
			fields.push(layout);
		}
		if fields
			.iter()
			.all(|field| matches!(field, PartLayout::Sized(_)))
		{
			return Ok(None);
		}
		let layouts = &mut self.solver.layouts;
		let zero = layouts.constant(0);
		let mut placed_fields = vec![
			UnsizedField {
				offset: zero,
				counts_start: 0,
			};
			fields.len()
		];
		let mut counts = 0;
		for (field, placed) in fields.iter().zip(&mut placed_fields) {
			placed.counts_start = counts;
			counts += field.counts();
		}
		let order = placement(
			order,
			fields.iter().map(|field| match field {
				PartLayout::Sized(layout) => Some(layout.align),
				PartLayout::Unsized(_) => None,
			}),
		);
		let (mut end, mut align) = (zero, 1);
		for at in order {
			let offset = layouts.align_up(end, fields[at].align())?;
			placed_fields[at].offset = offset;
			let size = layouts
				.part_size(fields[at], placed_fields[at].counts_start)?;
			end = layouts.add(offset, size)?;
			align = align.max(fields[at].align());
		}
		let size = layouts.align_up(end, align)?;
		Ok(Some(layouts.store_unsized(
			size,
			align,
			counts,
			&placed_fields,
		)))
	}

	fn finite_form(
		&mut self,
		strings: &StringInterner,
		ty: FiniteType,
	) -> Result<Option<MemoryForm>, SolverError> {
		let ty =
			self.normalize_finite(strings, ty, NormalizationDepth::Shallow)?;
		let assumption_context = ty.env();
		let form = match *self.types.resolve(ty.ty()) {
			Type::Error
			| Type::InferVar(_)
			| Type::ConstInt
			| Type::ConstFloat
			| Type::ConstChar
			| Type::IntValue { .. }
			| Type::CharValue(_)
			| Type::ConstRef { .. } => return Err(SolverError::Poisoned),
			Type::Never
			| Type::Function { .. }
			| Type::Memory { .. }
			| Type::Global { .. }
			| Type::Singleton { .. } => MemoryForm::Empty,
			Type::U8
			| Type::I8
			| Type::U16
			| Type::I16
			| Type::U32
			| Type::I32
			| Type::U64
			| Type::I64
			| Type::F32
			| Type::F64 => MemoryForm::Scalars {
				value: MemoryValue::Scalar(
					Primitive::of(ty.ty()).expect("a primitive type"),
				),
				count: 1,
			},
			Type::Vector { lane } => MemoryForm::Scalars {
				value: MemoryValue::Vector { lane },
				count: 1,
			},
			Type::V128 => MemoryForm::Scalars {
				value: MemoryValue::V128,
				count: 1,
			},
			Type::Funcref | Type::TypedFuncref { .. } => return Ok(None),
			Type::GenericParam { .. } | Type::Alias { .. } => {
				let intrinsics = &self.decls.intrinsics;
				let is_handle =
					[intrinsics.memory, intrinsics.global, intrinsics.function]
						.into_iter()
						.flatten()
						.try_fold(false, |found, trait_idx| {
							Ok(found
								|| self.assumes(
									assumption_context,
									ty.ty(),
									trait_idx,
								)?)
						})?;
				if is_handle {
					MemoryForm::Empty
				} else {
					return Ok(None);
				}
			}
			Type::Enum { .. } => {
				let [repr] = self.parts(ty)[..] else {
					unreachable!("an enum's one part is its repr")
				};
				return self.finite_form(strings, repr);
			}
			// An address, then the pointee's counts, each as wide as the
			// memory's `Size`.
			Type::Pointer { to, memory, .. } => {
				let Some(primitive) = self.address_primitive(
					strings,
					assumption_context,
					memory,
				)?
				else {
					return Ok(None);
				};
				let Some(metadata) = self.pointer_metadata(
					strings,
					assumption_context,
					to,
					memory,
				)?
				else {
					return Ok(None);
				};
				MemoryForm::Scalars {
					value: MemoryValue::Scalar(primitive),
					count: 1 + metadata_len(&self.types, metadata) as u32,
				}
			}
			// An array of a known length is its elements, one after another.
			// A slice has no size, nor does an array of an abstract length.
			Type::Array { length, .. } => {
				let length = self.normalize(
					strings,
					assumption_context,
					length,
					NormalizationDepth::Shallow,
					RewriteMode::TypesAndValues,
				)?;
				let Type::IntValue { bits, .. } = *self.types.resolve(length)
				else {
					return Ok(None);
				};
				let [element] = self.parts(ty)[..] else {
					unreachable!("an array's one part is its element")
				};
				let Some(element) = self.finite_form(strings, element)? else {
					return Ok(None);
				};
				let element = self.solver.layouts.layout(element);
				let size = element
					.size
					.checked_mul(bits)
					.ok_or(SolverError::Overflow)?;
				MemoryForm::Array(Layout {
					size,
					align: element.align,
				})
			}
			Type::Slice { .. } => return Ok(None),
			Type::Tuple { .. } | Type::Struct { .. } => {
				return self.aggregate_form(strings, ty);
			}
		};
		Ok(Some(form))
	}

	fn aggregate_form(
		&mut self,
		strings: &StringInterner,
		ty: FiniteType,
	) -> Result<Option<MemoryForm>, SolverError> {
		let ty =
			self.normalize_finite(strings, ty, NormalizationDepth::Deep)?;
		let (key, order) = match *self.types.resolve(ty.ty()) {
			Type::Struct {
				struct_index,
				type_args,
			} => (
				AggregateKey::Struct(struct_index, type_args),
				self.decls.structs[usize::from(struct_index)].order,
			),
			Type::Tuple { elements } => {
				(AggregateKey::Tuple(elements), FieldOrder::Optimal)
			}
			_ => unreachable!("normalizing deeper keeps a struct or a tuple"),
		};
		let concrete = !self.types.has_param(ty.ty())
			&& !self.types.has_projection(ty.ty());
		if concrete && let Some(&index) = self.solver.layouts.keys.get(&key) {
			return Ok(Some(MemoryForm::Aggregate(index)));
		}
		let fields = self.parts(ty);
		let mut forms = Vec::with_capacity(fields.len());
		for field in fields {
			let Some(form) = self.finite_form(strings, field)? else {
				return Ok(None);
			};
			forms.push(form);
		}

		let index = self.solver.layouts.place(&forms, order)?;
		if concrete {
			self.solver.layouts.keys.insert(key, index);
		}
		Ok(Some(MemoryForm::Aggregate(index)))
	}

	/// The primitive of an address into `memory`, its `Size`. `None` for a
	/// memory not known yet.
	pub(super) fn address_primitive(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		memory: TypeIndex,
	) -> Result<Option<Primitive>, SolverError> {
		let memory = self.normalize(
			strings,
			assumption_context,
			memory,
			NormalizationDepth::Shallow,
			RewriteMode::TypesAndValues,
		)?;
		let Type::Memory {
			memory_index,
			type_args,
		} = *self.types.resolve(memory)
		else {
			return Ok(None);
		};
		let size = self.memory_size_type(strings, memory_index, type_args)?;
		let size = self.normalize(
			strings,
			assumption_context,
			size,
			NormalizationDepth::Shallow,
			RewriteMode::TypesAndValues,
		)?;
		Primitive::of(size).map(Some).ok_or(SolverError::Poisoned)
	}
}

#[cfg(test)]
mod tests {
	use indoc::indoc;

	use super::*;
	use crate::ast::{self, Spanned, StringInterner};
	use crate::diagnostics::TextOffset;
	use crate::diagnostics::{DiagnosticCode, TextSpan};
	use crate::testing::DiagnosticView;
	use crate::tir::decls::{DeclKind, FunctionIdx};
	use crate::tir::paths::PathResolver;
	use crate::tir::resolutions::NameResolutions;
	use crate::tir::signatures::FunctionSignature;
	use crate::tir::signatures::tests::source_graph;
	use crate::vfs::Files;

	/// A checked `Semantics`, with the inputs it was checked from.
	struct TestCase {
		files: Files,
		strings: StringInterner,
		sema: Semantics,
	}

	impl TestCase {
		fn new(source: &str) -> Self {
			let mut strings = ast::Keyword::create_interner();
			let graph = source_graph(source, &mut strings);
			let sema = crate::tir::check(&graph, &mut strings);
			Self {
				files: graph.files,
				strings,
				sema,
			}
		}

		fn diagnostics(&self) -> DiagnosticView<'_> {
			DiagnosticView::new("layout", &self.sema.diagnostics, &self.files)
		}

		/// The function a root-level `name` resolves to, by real path
		/// resolution.
		fn function(&self, name: &str) -> FunctionIdx {
			let root = self
				.sema
				.decls
				.namespaces
				.package_scope(self.sema.decls.root_package);
			let file_id = self.sema.decls.namespaces.file_id(root.into());
			let segment = ast::PathSegment::new(Spanned {
				inner: self
					.strings
					.get(name)
					.expect("already interned from source"),
				span: TextSpan::empty_at(TextOffset::ZERO),
			});
			let mut scratch = Vec::new();
			let mut resolutions = NameResolutions::default();
			let target = PathResolver::new(
				&mut scratch,
				&mut resolutions,
				&self.strings,
				&self.sema.decls,
				&[],
			)
			.resolve_path(file_id, root, &[segment]);
			let loc = target.loc().unwrap_or_else(|| {
				panic!("expected `{name}` to resolve: {scratch:?}")
			});
			let DeclKind::Function(index) = loc.symbol_kind(&self.sema.decls)
			else {
				panic!("expected `{name}` to be a function");
			};
			index
		}

		fn function_signature(&self, name: &str) -> &FunctionSignature {
			&self.sema.functions[usize::from(self.function(name))]
		}

		fn param_types(&self, name: &str) -> &[TypeIndex] {
			self.sema.types.list(
				self.function_signature(name).param_types().in_own_frame(),
			)
		}
	}
	/// The declarations a layout test builds on: a 32-bit and a 64-bit
	/// memory.
	fn with_memories(source: &str) -> String {
		format!(
			"{}\n{source}",
			indoc! {"
			memory heap: u32;
			memory wide: u64;
		"}
		)
	}

	/// The layout of parameter `index` of function `path`, in the
	/// function's own scope.
	fn param_layout(
		case: &mut TestCase,
		path: &str,
		index: usize,
	) -> Result<Option<Layout>, SolverError> {
		let frame = case.function_signature(path).generic_params;
		let ty = case.param_types(path)[index];
		case.sema.memory_layout(
			&case.strings,
			case.sema.assumption_envs.normalized(frame),
			ty,
		)
	}

	/// The aggregate layout of parameter `index` of function `path`.
	fn param_aggregate(
		case: &mut TestCase,
		path: &str,
		index: usize,
	) -> Option<AggregateIdx> {
		let frame = case.function_signature(path).generic_params;
		let ty = case.param_types(path)[index];
		case.sema
			.aggregate_layout(
				&case.strings,
				case.sema.assumption_envs.normalized(frame),
				ty,
			)
			.expect("a parameter's layout is final")
	}

	/// An aggregate layout's contents, read out of the columns.
	#[derive(Debug, PartialEq)]
	struct Contents {
		layout: Layout,
		field_offsets: Vec<u64>,
		scalars: Vec<(MemoryValue, u64)>,
	}

	fn contents(case: &TestCase, index: AggregateIdx) -> Contents {
		let layouts = &case.sema.solver.layouts;
		Contents {
			layout: layouts.layout(MemoryForm::Aggregate(index)),
			field_offsets: layouts.field_offsets(index).to_vec(),
			scalars: layouts.scalars(index).to_vec(),
		}
	}

	fn param_aggregate_layout(
		case: &mut TestCase,
		path: &str,
		index: usize,
	) -> Contents {
		let aggregate = param_aggregate(case, path, index)
			.expect("the parameter is a struct or a tuple");
		contents(case, aggregate)
	}

	fn known(size: u64, align: u32) -> Option<Layout> {
		Some(Layout { size, align })
	}

	/// `size` written out: `c0` for count 0, `align(x, 4)` for `AlignUp`.
	fn render(layouts: &Layouts, size: SizeIdx) -> String {
		match layouts.size(size) {
			Size::Const(value) => value.to_string(),
			Size::Count(at) => format!("c{at}"),
			Size::Add(lhs, rhs) => {
				format!("({} + {})", render(layouts, lhs), render(layouts, rhs))
			}
			Size::Mul(lhs, rhs) => {
				format!("{} * {}", render(layouts, lhs), render(layouts, rhs))
			}
			Size::AlignUp(inner, align) => {
				format!("align({}, {align})", render(layouts, inner))
			}
		}
	}

	/// The unsized layout of what parameter `index` of `path`, a pointer,
	/// points at, written out: its size, alignment and count, and each
	/// field's offset and first count.
	fn param_unsized(
		case: &mut TestCase,
		path: &str,
		index: usize,
	) -> (String, u32, u32, Vec<(String, u32)>) {
		let frame = case.function_signature(path).generic_params;
		let pointer = case.param_types(path)[index];
		let Type::Pointer { to: ty, .. } = *case.sema.types.resolve(pointer)
		else {
			panic!("the parameter is a pointer");
		};
		let layout = case
			.sema
			.unsized_layout(
				&case.strings,
				case.sema.assumption_envs.normalized(frame),
				ty,
			)
			.expect("a parameter's layout is final")
			.expect("the parameter is unsized");
		let layouts = &case.sema.solver.layouts;
		let fields = layouts
			.unsized_fields(layout)
			.iter()
			.map(|field| (render(layouts, field.offset), field.counts_start))
			.collect();
		(
			render(layouts, layout.size),
			layout.align,
			layout.counts,
			fields,
		)
	}

	/// Sized fields first at constant offsets, unsized ones after them in
	/// declaration order over their own counts, each count where the
	/// metadata has it.
	#[test]
	fn an_unsized_layout_is_an_expression_over_the_counts() {
		let source = indoc! {"
			struct Text(bytes: [u8]);
			struct Message(payload: [u8], header: u32);
			struct Pair(first: [u8], second: [u32]);
			struct Rows(tag: u8, rows: [[u8]]);
			struct Doc(title: Text, body: Message);
			#[fixed_order]
			struct Fixed(first: [u8], after: u16);
			func f(
				a: heap::*[u32],
				b: heap::*Text,
				c: heap::*Message,
				d: heap::*Pair,
				e: heap::*Rows,
				f: heap::*Doc,
				g: heap::*[Message; 2],
				h: heap::*Fixed,
			) {}
		"};
		let mut case = TestCase::new(&with_memories(source));
		let owned = |fields: &[(&str, u32)]| {
			fields
				.iter()
				.map(|&(offset, start)| (offset.to_string(), start))
				.collect::<Vec<_>>()
		};
		assert_eq!(
			param_unsized(&mut case, "f", 0),
			("c0 * 4".into(), 4, 1, vec![])
		);
		assert_eq!(
			param_unsized(&mut case, "f", 1),
			("c0".into(), 1, 1, owned(&[("0", 0)]))
		);
		assert_eq!(
			param_unsized(&mut case, "f", 2),
			(
				"align((4 + c0), 4)".into(),
				4,
				1,
				owned(&[("4", 0), ("0", 1)])
			)
		);
		assert_eq!(
			param_unsized(&mut case, "f", 3),
			(
				"(align(c0, 4) + c1 * 4)".into(),
				4,
				2,
				owned(&[("0", 0), ("align(c0, 4)", 1)])
			)
		);
		assert_eq!(
			param_unsized(&mut case, "f", 4),
			("(1 + c0 * c1)".into(), 1, 2, owned(&[("0", 0), ("1", 0)]))
		);
		assert_eq!(
			param_unsized(&mut case, "f", 5),
			(
				"(align(c0, 4) + align((4 + c1), 4))".into(),
				4,
				2,
				owned(&[("0", 0), ("align(c0, 4)", 1)])
			)
		);
		assert_eq!(
			param_unsized(&mut case, "f", 6),
			("2 * align((4 + c0), 4)".into(), 4, 1, vec![])
		);
		assert_eq!(
			param_unsized(&mut case, "f", 7),
			(
				"(align(c0, 2) + 2)".into(),
				2,
				1,
				owned(&[("0", 0), ("align(c0, 2)", 1)])
			)
		);
		case.diagnostics().assert_none();
	}

	/// Layout numbers the counts as the solver's metadata flattens them: in
	/// all, and each field's run as long as its own metadata.
	#[test]
	fn an_unsized_layout_reads_the_counts_a_pointer_carries() {
		let source = indoc! {"
			struct Text(bytes: [u8]);
			struct Message(header: u32, payload: [u8], checksum: [u8]);
			struct Rows(tag: u8, rows: [[u8]]);
			struct Doc(title: Text, body: Message, tags: [Text]);
			#[fixed_order]
			struct Fixed(first: [u8], after: u16, last: [[u32]]);
			func f(
				a: heap::*[[u8]],
				b: heap::*Text,
				c: heap::*Message,
				d: heap::*Rows,
				e: heap::*Doc,
				f: heap::*[Message; 2],
				g: heap::*Fixed,
				h: heap::*(u8, [u16], Text),
				i: wide::*Doc,
			) {}
		"};
		let mut case = TestCase::new(&with_memories(source));
		case.diagnostics().assert_none();
		let env = AssumptionEnvIdx::ROOT;
		for index in 0..9 {
			let pointer = case.param_types("f")[index];
			let Type::Pointer { to, memory, .. } =
				*case.sema.types.resolve(pointer)
			else {
				panic!("the parameter is a pointer");
			};
			let counts = |case: &mut TestCase, ty| {
				let metadata = case
					.sema
					.pointer_metadata(&case.strings, env, ty, memory)
					.unwrap()
					.expect("a concrete pointee's metadata is known");
				u32::try_from(metadata_len(&case.sema.types, metadata)).unwrap()
			};
			let layout = case
				.sema
				.unsized_layout(&case.strings, env, to)
				.unwrap()
				.expect("the pointee is unsized");
			assert_eq!(
				layout.counts,
				counts(&mut case, to),
				"parameter {index}"
			);
			let fields: Vec<UnsizedField> =
				case.sema.solver.layouts.unsized_fields(layout).to_vec();
			if fields.is_empty() {
				continue;
			}
			let pointee = case.sema.finite(&case.strings, env, to).unwrap();
			let parts = case.sema.parts(pointee);
			assert_eq!(parts.len(), fields.len());
			for (at, (field, part)) in fields.iter().zip(parts).enumerate() {
				let end = fields
					.get(at + 1)
					.map_or(layout.counts, |next| next.counts_start);
				assert_eq!(
					end - field.counts_start,
					counts(&mut case, part.ty()),
					"parameter {index}, field {at}"
				);
			}
		}
	}

	#[test]
	fn aggregate_layout_rejects_sizes_that_overflow_u64() {
		let mut layouts = Layouts::default();
		let large = MemoryForm::Array(Layout {
			size: u64::MAX,
			align: 1,
		});
		let byte = MemoryForm::Scalars {
			value: MemoryValue::Scalar(Primitive::U8),
			count: 1,
		};
		let aligned = MemoryForm::Array(Layout { size: 0, align: 8 });
		for (fields, order) in [
			// Both fields fit individually, but their aggregate does not.
			(vec![large, byte], FieldOrder::Optimal),
			// Aligning a later field overflows before adding its size.
			(vec![large, aligned], FieldOrder::Fixed),
			// Trailing padding alone exceeds the layout limit.
			(vec![aligned, large], FieldOrder::Optimal),
		] {
			assert!(matches!(
				layouts.place(&fields, order),
				Err(SolverError::Overflow)
			));
			assert!(layouts.aggregates.is_empty());
			assert!(layouts.field_offsets.is_empty());
			assert!(layouts.scalars.is_empty());
		}
		assert!(layouts.place(&[large], FieldOrder::Optimal).is_ok());
	}

	#[test]
	fn oversized_struct_layout_queries_return_overflow_without_caching() {
		let mut case = TestCase::new(
			"memory heap: u64;
			 struct Huge(a: [u8; 18446744073709551615], b: u8);
			 func f(p: heap::*Huge) {}",
		);
		case.diagnostics().assert_none();
		let Type::Pointer { to, .. } =
			*case.sema.types.resolve(case.param_types("f")[0])
		else {
			panic!("the parameter is a pointer");
		};
		for _ in 0..2 {
			assert_eq!(
				case.sema.memory_layout(
					&case.strings,
					AssumptionEnvIdx::ROOT,
					to,
				),
				Err(SolverError::Overflow),
			);
		}
	}

	fn aggregate(
		(size, align): (u64, u32),
		field_offsets: &[u64],
		scalars: &[(MemoryValue, u64)],
	) -> Contents {
		Contents {
			layout: Layout { size, align },
			field_offsets: field_offsets.into(),
			scalars: scalars.into(),
		}
	}

	#[test]
	fn primitives_and_addresses_take_their_width() {
		let source = with_memories(indoc! {"
			enum Small(value: u16) { A = 0 }
			func f(
				a: u8, b: u16, c: u32, d: u64, e: Bool, g: f64,
				h: heap::*u8, i: wide::*u64, j: heap::*[u8; 4],
				k: heap::*[u8], l: wide::*[u8], m: (), n: Small,
			) {}
		"});
		let mut case = TestCase::new(&source);
		case.diagnostics().assert_none();
		let expected = [
			known(1, 1),
			known(2, 2),
			known(4, 4),
			known(8, 8),
			known(1, 1),
			known(8, 8),
			known(4, 4),
			known(8, 8),
			known(4, 4),
			known(8, 4),
			known(16, 8),
			known(0, 1),
			known(2, 2),
		];
		for (index, expected) in expected.into_iter().enumerate() {
			assert_eq!(
				param_layout(&mut case, "f", index),
				Ok(expected),
				"parameter {index}"
			);
		}
		// Only a struct or a tuple has an aggregate layout.
		assert_eq!(param_aggregate(&mut case, "f", 9), None);
	}

	#[test]
	fn fields_are_sorted_by_alignment_unless_fixed() {
		let source = with_memories(indoc! {"
			struct Mixed(a: u8, b: u64, c: u16, d: u8);
			#[fixed_order]
			struct Fixed(a: u8, b: u64, c: u16, d: u8);
			struct Empty();
			func f(a: Mixed, b: Fixed, c: (u8, u64, u16), d: Empty) {}
		"});
		let mut case = TestCase::new(&source);
		case.diagnostics().assert_none();
		// `b` at 0, `c` at 8, then `a` and `d` in declaration order. The
		// values stay in declaration order, whatever their offsets.
		assert_eq!(
			param_aggregate_layout(&mut case, "f", 0),
			aggregate(
				(16, 8),
				&[10, 0, 8, 11],
				&[
					(MemoryValue::Scalar(Primitive::U8), 10),
					(MemoryValue::Scalar(Primitive::U64), 0),
					(MemoryValue::Scalar(Primitive::U16), 8),
					(MemoryValue::Scalar(Primitive::U8), 11)
				],
			)
		);
		assert_eq!(
			param_aggregate_layout(&mut case, "f", 1),
			aggregate(
				(24, 8),
				&[0, 8, 16, 18],
				&[
					(MemoryValue::Scalar(Primitive::U8), 0),
					(MemoryValue::Scalar(Primitive::U64), 8),
					(MemoryValue::Scalar(Primitive::U16), 16),
					(MemoryValue::Scalar(Primitive::U8), 18)
				],
			)
		);
		assert_eq!(
			param_aggregate_layout(&mut case, "f", 2),
			aggregate(
				(16, 8),
				&[10, 0, 8],
				&[
					(MemoryValue::Scalar(Primitive::U8), 10),
					(MemoryValue::Scalar(Primitive::U64), 0),
					(MemoryValue::Scalar(Primitive::U16), 8)
				],
			)
		);
		assert_eq!(
			param_aggregate_layout(&mut case, "f", 3),
			aggregate((0, 1), &[], &[])
		);
	}

	#[test]
	fn a_nested_aggregate_is_flattened_at_its_offset() {
		let source = with_memories(indoc! {"
			enum Small(value: u16) { A = 0 }
			struct Text(len: u8, bytes: heap::*[u8]);
			struct Outer(a: u8, inner: Text);
			struct WideText(len: u8, bytes: wide::*[u8]);
			struct Tagged(tag: Small, x: u32);
			struct Pair<T>(a: T, b: T);
			func f(
				a: Text, b: Outer, c: WideText, d: Tagged,
				e: Pair<Pair<u8>>,
			) {}
		"});
		let mut case = TestCase::new(&source);
		case.diagnostics().assert_none();
		// A slice is two values: its address, then its length.
		assert_eq!(
			param_aggregate_layout(&mut case, "f", 0),
			aggregate(
				(12, 4),
				&[8, 0],
				&[
					(MemoryValue::Scalar(Primitive::U8), 8),
					(MemoryValue::Scalar(Primitive::U32), 0),
					(MemoryValue::Scalar(Primitive::U32), 4)
				],
			)
		);
		assert_eq!(
			param_aggregate_layout(&mut case, "f", 1),
			aggregate(
				(16, 4),
				&[12, 0],
				&[
					(MemoryValue::Scalar(Primitive::U8), 12),
					(MemoryValue::Scalar(Primitive::U8), 8),
					(MemoryValue::Scalar(Primitive::U32), 0),
					(MemoryValue::Scalar(Primitive::U32), 4)
				],
			)
		);
		assert_eq!(
			param_aggregate_layout(&mut case, "f", 2),
			aggregate(
				(24, 8),
				&[16, 0],
				&[
					(MemoryValue::Scalar(Primitive::U8), 16),
					(MemoryValue::Scalar(Primitive::U64), 0),
					(MemoryValue::Scalar(Primitive::U64), 8)
				],
			)
		);
		// An enum is its repr.
		assert_eq!(
			param_aggregate_layout(&mut case, "f", 3),
			aggregate(
				(8, 4),
				&[4, 0],
				&[
					(MemoryValue::Scalar(Primitive::U16), 4),
					(MemoryValue::Scalar(Primitive::U32), 0)
				],
			)
		);
		// A struct nested in itself with other arguments is no loop.
		assert_eq!(
			param_aggregate_layout(&mut case, "f", 4),
			aggregate(
				(4, 1),
				&[0, 2],
				&[
					(MemoryValue::Scalar(Primitive::U8), 0),
					(MemoryValue::Scalar(Primitive::U8), 1),
					(MemoryValue::Scalar(Primitive::U8), 2),
					(MemoryValue::Scalar(Primitive::U8), 3)
				],
			)
		);
	}

	#[test]
	fn a_bool_is_held_as_a_u8_and_a_char_as_a_u32() {
		let source = with_memories(indoc! {"
			struct Letter(upper: Bool, code: Char);
			func f(a: Letter) {}
		"});
		let mut case = TestCase::new(&source);
		case.diagnostics().assert_none();
		assert_eq!(
			param_aggregate_layout(&mut case, "f", 0),
			aggregate(
				(8, 4),
				&[4, 0],
				&[
					(MemoryValue::Scalar(Primitive::U8), 4),
					(MemoryValue::Scalar(Primitive::U32), 0)
				],
			)
		);
	}

	#[test]
	fn types_of_one_layout_share_it() {
		let source = with_memories(indoc! {"
			struct Pair<A, B>(a: A, b: B);
			struct Named(x: u32, y: u8);
			#[fixed_order]
			struct Swapped(a: u8, b: u32);
			struct Wrap<T>(a: T);
			func f<T: Sized>(
				a: Pair<u32, u8>, b: (u32, u8), c: Named, d: Swapped,
				e: Wrap<heap::*T>, g: Wrap<heap::*u8>,
			) {}
		"});
		let mut case = TestCase::new(&source);
		case.diagnostics().assert_none();
		let pair = param_aggregate(&mut case, "f", 0);
		assert!(pair.is_some());
		assert_eq!(param_aggregate(&mut case, "f", 0), pair);
		assert_eq!(param_aggregate(&mut case, "f", 1), pair);
		assert_eq!(param_aggregate(&mut case, "f", 2), pair);
		// Same size and offsets, but its values are in another order.
		assert_ne!(param_aggregate(&mut case, "f", 3), pair);
		// A layout that does not depend on `T` is known, and shared.
		let wrap = param_aggregate(&mut case, "f", 5);
		assert!(wrap.is_some());
		assert_eq!(param_aggregate(&mut case, "f", 4), wrap);
	}

	#[test]
	fn a_pointer_holds_one_count_per_slice_level() {
		let source = with_memories(indoc! {"
			func f<S: Slice, A: Array + Sized>(
				a: heap::*[[u8]], b: wide::*[[[u16]]], c: heap::*[[u8; 4]],
				d: heap::*S, e: heap::*A,
			) {}
		"});
		let mut case = TestCase::new(&source);
		case.diagnostics().assert_none();
		assert_eq!(param_layout(&mut case, "f", 0), Ok(known(12, 4)));
		assert_eq!(param_layout(&mut case, "f", 1), Ok(known(32, 8)));
		assert_eq!(param_layout(&mut case, "f", 2), Ok(known(8, 4)));
		// A slice: its counts are not known until it is.
		assert_eq!(param_layout(&mut case, "f", 3), Ok(None));
		assert_eq!(param_layout(&mut case, "f", 4), Ok(known(4, 4)));
	}

	#[test]
	fn an_abstract_part_or_a_reference_has_no_layout() {
		let source = with_memories(indoc! {"
			struct Wrap<T>(a: T);
			func f<T: StackValue + Sized, Mem: Memory>(
				a: T, b: Wrap<T>, c: heap::*T, d: Mem::*u8,
				e: func(u32) -> u32, g: (u8, func(u32) -> u32),
			) {}
		"});
		let mut case = TestCase::new(&source);
		case.diagnostics().assert_none();
		assert_eq!(param_layout(&mut case, "f", 0), Ok(None));
		assert_eq!(param_layout(&mut case, "f", 1), Ok(None));
		// An address is as wide as its memory, whatever it points to.
		assert_eq!(param_layout(&mut case, "f", 2), Ok(known(4, 4)));
		assert_eq!(param_layout(&mut case, "f", 3), Ok(None));
		assert_eq!(param_layout(&mut case, "f", 4), Ok(None));
		assert_eq!(param_layout(&mut case, "f", 5), Ok(None));
	}

	/// A sized array is its elements, one after another, aligned as one; an
	/// aggregate holding it gets its bytes but no values, since it is never
	/// one value. A slice or an abstract length has no size.
	#[test]
	fn an_array_field_takes_its_elements_bytes() {
		let source = with_memories(indoc! {"
			#[fixed_order]
			struct Header(len: u8, data: [u16; 3], tail: u32);
			struct Holder<A>(a: A);
			func f(
				a: heap::*Header, b: heap::*[[u8; 2]; 3],
				c: heap::*Holder<[u8]>, d: heap::*Holder<[[u32; 2]; 0]>,
			) {}
		"});
		let mut case = TestCase::new(&source);
		case.diagnostics().assert_none();
		let pointees: Vec<TypeIndex> = (case.param_types("f").to_vec())
			.into_iter()
			.map(|ty| match *case.sema.types.resolve(ty) {
				Type::Pointer { to, .. } => to,
				_ => panic!("a pointer"),
			})
			.collect();
		let index = case
			.sema
			.aggregate_layout(
				&case.strings,
				AssumptionEnvIdx::ROOT,
				pointees[0],
			)
			.unwrap()
			.expect("a laid-out struct");
		// `len` at 0, `data` at 2 (six bytes), `tail` at 8.
		assert_eq!(
			contents(&case, index),
			aggregate(
				(12, 4),
				&[0, 2, 8],
				&[
					(MemoryValue::Scalar(Primitive::U8), 0),
					(MemoryValue::Scalar(Primitive::U32), 8)
				],
			)
		);
		// An array's values are its element's, once per element.
		let (layout, values) = case
			.sema
			.memory_values(&case.strings, AssumptionEnvIdx::ROOT, pointees[1])
			.unwrap()
			.expect("a laid-out array");
		assert_eq!(layout, Layout { size: 6, align: 1 });
		assert_eq!(
			&*values,
			(0..6)
				.map(|at| (MemoryValue::Scalar(Primitive::U8), at))
				.collect::<Vec<_>>()
		);
		let mut layout = |ty| {
			case.sema
				.memory_layout(&case.strings, AssumptionEnvIdx::ROOT, ty)
		};
		assert_eq!(layout(pointees[2]), Ok(None));
		assert_eq!(layout(pointees[3]), Ok(known(0, 4)));
	}

	#[test]
	fn a_struct_containing_itself_has_no_layout() {
		let source = with_memories(indoc! {"
			struct Selfish(s: Selfish);
			func f(x: Selfish) {}
		"});
		let mut case = TestCase::new(&source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::RecursiveTypeWithoutIndirection]);
		assert_eq!(param_layout(&mut case, "f", 0), Err(SolverError::Poisoned));
	}
}
