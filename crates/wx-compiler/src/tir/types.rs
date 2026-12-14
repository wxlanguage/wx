//! Type identity: the structurally hash-consed `Type` arena every resolved
//! signature and expression points into, plus `GenericFrameArena` — the
//! complementary arena answering "what does this *written name* currently
//! mean," rather than "what does this *shape* mean."
//!
//! Deliberately independent of `decls`/`signatures`' resolution machinery —
//! this module only answers identity questions, never "what type does this
//! path/expression have" or "what scope am I resolving in." It depends on
//! `decls` for `TraitIdx` (an associated-type projection names the trait
//! that declares it) and `StructIdx`/`EnumIdx`/`FunctionIdx`/`MemoryIdx`/
//! `GlobalIdx` (all pre-allocated in `decls.rs`'s Phase 1, for the same
//! reason as `TraitIdx`) but nothing
//! here calls into name resolution, and nothing in `decls` depends back on
//! this module — see `tir/decls.rs`'s own doc comment for why that direction
//! has to stay one-way. `GenericFrameArena` fits the same charter: given a name,
//! it hands back a `TypeIndex` already sitting in this module, with no
//! namespace lookup, no diagnostics, and no notion of `signatures.rs`'s
//! demand-driven queries at all.
//! Structural substitution likewise only replaces parameter identities in
//! an existing type; it never resolves or normalizes associated types.
//!
//! A generic-parameter frame's owner (`GenericFrameOwner`) is an enum of registry
//! indices, so it indexes straight into the right registry array
//! (`decls.structs`, `decls.functions`, ...) without a lookup.

use std::hash::BuildHasher;

use hashbrown::HashTable;
use rustc_hash::FxBuildHasher;
use smallvec::SmallVec;

use crate::ast::Spanned;
use crate::diagnostics::TextSpan;
use crate::index::index_newtype;
use crate::tir::decls::{Declarations, FunctionIdx, IntrinsicDefs};
use crate::vfs::{FileId, PackageId};
use string_interner::symbol::SymbolU32;

use super::decls::{
	AliasIdx, ConstIdx, EnumIdx, GlobalIdx, InherentImplIdx, MemoryIdx,
	StructIdx, TraitIdx, TraitImplIdx,
};

index_newtype!(TypeIndex);
index_newtype!(InferVarIdx);

impl TypeIndex {
	pub fn is_const_kind(self) -> bool {
		self == TypeIndex::CONST_INT
			|| self == TypeIndex::CONST_FLOAT
			|| self == TypeIndex::CONST_CHAR
	}

	#[inline]
	pub fn is_numeric_const_kind(self) -> bool {
		self == TypeIndex::CONST_INT || self == TypeIndex::CONST_FLOAT
	}

	#[inline]
	pub fn is_integer(self) -> bool {
		self == TypeIndex::U8
			|| self == TypeIndex::I8
			|| self == TypeIndex::U16
			|| self == TypeIndex::I16
			|| self == TypeIndex::U32
			|| self == TypeIndex::I32
			|| self == TypeIndex::U64
			|| self == TypeIndex::I64
	}

	#[inline]
	pub fn is_float(self) -> bool {
		self == TypeIndex::F32 || self == TypeIndex::F64
	}

	#[inline]
	pub fn is_numeric(self) -> bool {
		self.is_integer() || self.is_float()
	}

	// Pre-allocated indices for primitive types. The `TypeInterner` reserves
	// these slots at startup so comparisons like `ty == TypeIndex::U32` work
	// without a pool lookup.
	pub const ERROR: TypeIndex = TypeIndex::new(0);
	pub const UNIT: TypeIndex = TypeIndex::new(1);
	pub const NEVER: TypeIndex = TypeIndex::new(2);
	pub const CONST_INT: TypeIndex = TypeIndex::new(3);
	pub const CONST_FLOAT: TypeIndex = TypeIndex::new(4);
	pub const U8: TypeIndex = TypeIndex::new(5);
	pub const I8: TypeIndex = TypeIndex::new(6);
	pub const U16: TypeIndex = TypeIndex::new(7);
	pub const I16: TypeIndex = TypeIndex::new(8);
	pub const U32: TypeIndex = TypeIndex::new(9);
	pub const I32: TypeIndex = TypeIndex::new(10);
	pub const U64: TypeIndex = TypeIndex::new(11);
	pub const I64: TypeIndex = TypeIndex::new(12);
	pub const F32: TypeIndex = TypeIndex::new(13);
	pub const F64: TypeIndex = TypeIndex::new(14);
	/// core's `Bool`, an enum.
	pub const BOOL: TypeIndex = TypeIndex::new(15);
	/// core's `Char`, a struct.
	pub const CHAR: TypeIndex = TypeIndex::new(16);
	pub const FUNCREF: TypeIndex = TypeIndex::new(17);
	pub const CONST_CHAR: TypeIndex = TypeIndex::new(18);
	pub const V128: TypeIndex = TypeIndex::new(19);
	/// The vector types, in `Primitive::ALL`'s order of their lanes, so
	/// `vector(lane)` finds one without a pool lookup.
	pub const U8X16: TypeIndex = TypeIndex::new(20);
	pub const F64X2: TypeIndex = TypeIndex::new(29);

	/// The vector type of `lane`s: `f32x4` for `F32`.
	pub fn vector(lane: Primitive) -> TypeIndex {
		TypeIndex::new(20 + lane as u32)
	}

	/// The type of `primitive`, whose slots follow `Primitive::ALL`'s order
	/// from `U8`.
	pub fn primitive(primitive: Primitive) -> TypeIndex {
		TypeIndex::new(5 + primitive as u32)
	}
}

/// A primitive numeric type: what the builtin operators are defined on, what
/// constant evaluation holds a number as, and how linear memory holds one
/// value (an address as its memory's `Size`).
// `Debug` in every build: `ImplTarget`, which has it, holds a vector's lane.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub enum Primitive {
	U8,
	I8,
	U16,
	I16,
	U32,
	I32,
	U64,
	I64,
	F32,
	F64,
}

impl Primitive {
	/// Every primitive, in declaration order: the order of the vector types'
	/// `TypeIndex` slots (`TypeIndex::vector`).
	pub const ALL: [Self; 10] = [
		Self::U8,
		Self::I8,
		Self::U16,
		Self::I16,
		Self::U32,
		Self::I32,
		Self::U64,
		Self::I64,
		Self::F32,
		Self::F64,
	];

	/// Its name in wx: `u8`, `f32`, ...
	pub fn name(self) -> &'static str {
		match self {
			Self::U8 => "u8",
			Self::I8 => "i8",
			Self::U16 => "u16",
			Self::I16 => "i16",
			Self::U32 => "u32",
			Self::I32 => "i32",
			Self::U64 => "u64",
			Self::I64 => "i64",
			Self::F32 => "f32",
			Self::F64 => "f64",
		}
	}

	/// How many of it a `v128` holds: 16 for `U8`, 4 for `F32`.
	pub fn lanes(self) -> u32 {
		16 / self.size()
	}

	/// The primitive `ty` is, if it is one.
	pub(super) fn of(ty: TypeIndex) -> Option<Self> {
		Some(match ty {
			TypeIndex::U8 => Self::U8,
			TypeIndex::I8 => Self::I8,
			TypeIndex::U16 => Self::U16,
			TypeIndex::I16 => Self::I16,
			TypeIndex::U32 => Self::U32,
			TypeIndex::I32 => Self::I32,
			TypeIndex::U64 => Self::U64,
			TypeIndex::I64 => Self::I64,
			TypeIndex::F32 => Self::F32,
			TypeIndex::F64 => Self::F64,
			_ => return None,
		})
	}

	pub(super) fn is_integer(self) -> bool {
		!self.is_float()
	}

	/// An operator on it reads it signed.
	pub fn is_signed(self) -> bool {
		matches!(self, Self::I8 | Self::I16 | Self::I32 | Self::I64)
	}

	pub(super) fn is_float(self) -> bool {
		matches!(self, Self::F32 | Self::F64)
	}

	/// The bytes it takes, which is also its alignment.
	pub(super) fn size(self) -> u32 {
		match self {
			Self::U8 | Self::I8 => 1,
			Self::U16 | Self::I16 => 2,
			Self::U32 | Self::I32 | Self::F32 => 4,
			Self::U64 | Self::I64 | Self::F64 => 8,
		}
	}
}

/// An impl's arguments while one match or proof uses them. Impl chains
/// rarely have more than two parameters, and four inline make it no larger
/// than a `Vec` (with `smallvec`'s `union` layout).
pub(super) type ImplArgs = SmallVec<[TypeIndex; INLINE_GENERIC_ARGS]>;

/// How many generic arguments a scratch list keeps inline before it spills
/// to the heap: most items take few parameters.
pub(super) const INLINE_GENERIC_ARGS: usize = 4;

/// A list of types: a run of `TypeInterner::lists`, interned by its
/// elements, so equal lists share one handle and `==` compares contents,
/// whether the list is inside a type or held on its own (a trait clause's
/// arguments, an instance's). Built only by the interner.
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct TypeList {
	start: u32,
	len: u32,
}

impl TypeList {
	pub const EMPTY: TypeList = TypeList { start: 0, len: 0 };

	pub fn len(self) -> usize {
		self.len as usize
	}

	pub fn is_empty(self) -> bool {
		self.len == 0
	}

	/// This list's elements, out of the interner's `lists`.
	fn slice(self, lists: &[TypeIndex]) -> &[TypeIndex] {
		&lists[self.start as usize..][..self.len as usize]
	}
}

/// The generic arguments of one use of an item (a written type, a path, a
/// call, a selected impl): a run of `GenericArgArena`, flat over the item's
/// whole chain as `Substitution` reads them.
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
#[derive(Clone, Copy)]
pub struct GenericArgs {
	start: u32,
	len: u32,
}

impl GenericArgs {
	pub(super) const EMPTY: GenericArgs = GenericArgs { start: 0, len: 0 };

	pub(super) fn len(self) -> usize {
		self.len as usize
	}

	pub(super) fn is_empty(self) -> bool {
		self.len == 0
	}

	/// The first `len` arguments: those of a flat list's outer frames.
	pub(super) fn prefix(self, len: usize) -> GenericArgs {
		assert!(len <= self.len(), "a prefix longer than its arguments");
		GenericArgs {
			start: self.start,
			len: len as u32,
		}
	}

	fn range(self) -> std::ops::Range<usize> {
		self.start as usize..(self.start + self.len) as usize
	}
}

/// Every use's generic arguments, each with the span it is given at: the
/// written argument, the value it was learned from, or the use. Uses are
/// not interned, so this is apart from the interner's lists.
#[derive(Default)]
pub struct GenericArgArena {
	types: Vec<TypeIndex>,
	spans: Vec<TextSpan>,
}

impl GenericArgArena {
	pub(super) fn push(
		&mut self,
		args: impl IntoIterator<Item = (TypeIndex, TextSpan)>,
	) -> GenericArgs {
		let start = self.types.len();
		for (ty, span) in args {
			self.types.push(ty);
			self.spans.push(span);
		}
		GenericArgs {
			start: u32::try_from(start)
				.expect("generic arguments exceeded u32"),
			len: u32::try_from(self.types.len() - start)
				.expect("generic arguments exceeded u32"),
		}
	}

	pub fn types(&self, args: GenericArgs) -> &[TypeIndex] {
		&self.types[args.range()]
	}

	pub(super) fn spans(&self, args: GenericArgs) -> &[TextSpan] {
		&self.spans[args.range()]
	}
}

#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
// `TypedFuncref` starts with the enum's own name because "typed" is the
// domain term, not accidental repetition. A parameter is a `GenericParam`:
// its slot holds a type or a constant (`ParamKind`).
#[allow(clippy::enum_variant_names)]
pub enum Type {
	Error,
	/// A function-scoped inference variable, created during body checking
	/// (a written `_`, an omitted generic argument), bound when the body
	/// settles. A body's types keep it; their readers resolve it through the
	/// body's table, and it never reaches MIR/codegen.
	InferVar(InferVarIdx),
	Never,
	/// An integer literal or untyped constant, before a use gives it a
	/// concrete type. Written `int` in constant annotations.
	ConstInt,
	/// A float literal or untyped floating constant before a use gives it a
	/// concrete type. Written `float` in constant annotations.
	ConstFloat,
	/// A character literal or untyped constant before a use gives it a
	/// concrete type: `Char`, or an integer type that can represent its
	/// code point (`coerce`). Written `char` in constant annotations.
	ConstChar,
	U8,
	I8,
	U16,
	I16,
	U32,
	I32,
	U64,
	I64,
	F32,
	F64,
	/// A reference to a function of any signature, written `funcref`: the
	/// untyped counterpart of `TypedFuncref`.
	Funcref,
	/// Wasm's `v128`: 128 bits with no lanes of their own, which each SIMD
	/// instruction reads in its own shape, as `i32` serves `u32` and `i32`.
	V128,
	/// A `v128` read as `16 / lane.size()` lanes of `lane`, written `f32x4`,
	/// `u8x16`, ...: its `Repr` is `v128`, its layout its lanes' array.
	Vector {
		lane: Primitive,
	},
	/// `()` is the empty tuple, pre-interned as `TypeIndex::UNIT`.
	Tuple {
		elements: TypeList,
	},
	Struct {
		struct_index: StructIdx,
		/// One argument per type parameter of the struct.
		type_args: TypeList,
	},
	/// A reference to a function of a known signature, written
	/// `func(A) -> R`: Wasm's typed function reference. It takes exactly
	/// one parameter type; a written parameter list is sugar for it:
	/// `func()` takes `()`, `func(A)` takes `A`, `func(A, B)` takes
	/// `(A, B)`, so `func((A, B))` is the same type.
	TypedFuncref {
		param: TypeIndex,
		/// `TypeIndex::UNIT` when the written function type omits its result.
		result: TypeIndex,
	},
	/// A function's own zero-sized type, written with its name (`foo<i32>`).
	/// Always applied: one argument per type parameter of the function, so a
	/// generic function has no type until it is instantiated.
	///
	/// Nominal, like a struct: it equals only itself. A trait's function is
	/// its declaration applied to `Self` first (`<Point as Make>::make` is
	/// `make<Point>`), and stays that at every use, concrete `Self` included;
	/// which impl's body runs is decided where it is called, never by
	/// rewriting the type. The impl's own member appears only as the type of
	/// its definition.
	Function {
		func_index: FunctionIdx,
		type_args: TypeList,
	},
	Pointer {
		to: TypeIndex,
		memory: TypeIndex,
		ownership: crate::ast::Ownership,
	},
	/// `[T; N]`: exactly `N` values of `T`, in no memory. Only a pointer or a
	/// constant holds one (`M::&[T; N]` is a `Pointer` to it). The length is
	/// a count: a `Value`, a `ConstRef`, or an `InferVar` until its context gives one.
	Array {
		of: TypeIndex,
		length: TypeIndex,
	},
	/// `[T]`: values of `T` whose count is known only at runtime, in no
	/// memory. Unsized: only a pointer holds one, and that pointer is fat
	/// (its address and a length of its memory's `Size`).
	Slice {
		of: TypeIndex,
	},
	Enum {
		enum_index: EnumIdx,
		/// The captured package arguments, in slot order. An enum has no type
		/// parameters of its own, so this list is empty until the enclosing
		/// package is instantiated.
		type_args: TypeList,
	},
	/// Every `memory` declaration is its own nominal type constructor. Its
	/// `Size` — and anything else `Memory`'s synthetic impl carries — is
	/// never duplicated here; query it through that impl instead (see
	/// `MemoryDecl::size_assoc_type_index`), the same way a struct's own
	/// field types live on `StructDecl`/`StructSignature`, not on
	/// `Type::Struct` itself.
	Memory {
		memory_index: MemoryIdx,
		/// The captured package arguments, as `Enum::type_args`.
		type_args: TypeList,
	},
	/// Every `global` declaration is its own nominal type constructor, same
	/// reasoning as `Memory` above — `Value` lives on the synthetic impl
	/// (`GlobalDecl::value_assoc_type_index`), not here.
	Global {
		global_index: GlobalIdx,
		/// The captured package arguments, as `Enum::type_args`.
		type_args: TypeList,
	},
	/// One generic parameter: its position in the flat argument list of
	/// the chain that declares it, outer frames first, with its name and kind.
	/// It names no frame, so parameters at the same position with the same
	/// name and kind are one type in every item: a type is only read in the
	/// frame it is written in, or one nested inside it, and is instantiated
	/// to be read anywhere else.
	GenericParam {
		index: u32,
		name: SymbolU32,
		kind: ParamKind,
	},
	/// A constant in a type, such as an array's length or a constant argument.
	/// For typed parameters and array lengths, `negative` is `false` and `bits`
	/// holds the scalar's bits. For untyped `int` values, `negative`
	/// records the sign and `bits` holds the magnitude (`-i128::from(bits)`
	/// when `negative`, `i128::from(bits)` otherwise).
	IntValue {
		bits: u64,
		negative: bool,
	},
	/// A character constant in a type, such as `const 'a'` or a `Char` /
	/// `char` constant argument or comparison bound.
	CharValue(char),
	/// A constant named in a type (`[u8; SIZE]`), with its flat type
	/// arguments as a `Function`'s: an impl's, then its own, or `[Self]`
	/// for a trait's declaration. Like a projection, it is replaced by what
	/// it means, its `Value`, once that is known: a free constant's once it
	/// is evaluated.
	ConstRef {
		constant: ConstIdx,
		type_args: TypeList,
	},
	/// An alias applied to its arguments, pending normalization; its
	/// declaration's owner says what replaces it. Only a trait's declaration
	/// is interned so far: `<Base as Trait>::Item`, its one argument the
	/// trait's `Self`, concrete or abstract (`TypeInterner::projection`).
	/// Substitution keeps the alias and transforms the arguments.
	Alias {
		alias: AliasIdx,
		args: TypeList,
	},
	/// The zero-sized singleton type `const V`, inhabited only by the
	/// compile-time constant `value` (`Type::IntValue`, `Type::GenericParam`,
	/// `Type::ConstRef`, or `Type::InferVar`).
	Singleton {
		value: TypeIndex,
	},
}

impl Type {
	/// A non-negative or typed constant value's bits.
	pub(super) const fn value(bits: u64) -> Self {
		Self::IntValue {
			bits,
			negative: false,
		}
	}

	/// An exact signed integer (`int`) value.
	pub(super) fn exact_int(value: i128) -> Self {
		if value < 0 {
			Self::IntValue {
				bits: u64::try_from(value.unsigned_abs())
					.expect("negative int magnitude fits u64"),
				negative: true,
			}
		} else {
			Self::IntValue {
				bits: u64::try_from(value).expect("non-negative int fits u64"),
				negative: false,
			}
		}
	}

	/// Decodes a `Type::IntValue` as an exact `i128`, or `None` for other types.
	pub(super) const fn as_exact_int(&self) -> Option<i128> {
		match *self {
			Self::IntValue { bits, negative } => {
				Some(Self::exact_int_value(bits, negative))
			}
			_ => None,
		}
	}

	/// Decodes a `Type::IntValue` or `Type::CharValue` into its ordered integer
	/// value for `ConstGraph` comparisons.
	pub(super) const fn as_ordered_const(&self) -> Option<i128> {
		match *self {
			Self::IntValue { bits, negative } => {
				Some(Self::exact_int_value(bits, negative))
			}
			Self::CharValue(ch) => Some(ch as u32 as i128),
			_ => None,
		}
	}

	/// Decodes `(bits, negative)` from `Type::IntValue` into an exact `i128`.
	pub(super) const fn exact_int_value(bits: u64, negative: bool) -> i128 {
		if negative {
			-(bits as i128)
		} else {
			bits as i128
		}
	}
}

/// What holds of a type or anything inside it, computed once when the type
/// is interned, from its own kind and its parts' flags (rustc's
/// `TypeFlags`). An interned type never changes, so neither do its flags.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct TypeFlags(u8);

impl TypeFlags {
	/// An `InferVar` is in it: a function-scoped inference variable, which a
	/// reader of a body's types resolves through the body's table.
	pub(super) const HAS_INFER_VAR: Self = Self(1 << 0);
	/// An `Error` is in it: something about the type was reported.
	pub(super) const HAS_ERROR: Self = Self(1 << 1);
	/// A const kind (`ConstInt`, `ConstFloat`, `ConstChar`) is in it,
	/// which context has not replaced with a concrete type yet.
	pub(super) const HAS_CONST_KIND: Self = Self(1 << 2);
	/// A `GenericParam` is in it: substitution can change the type.
	pub(super) const HAS_PARAM: Self = Self(1 << 3);
	/// An `Alias` or a `ConstRef` is in it: normalization can
	/// change the type.
	pub(super) const HAS_PROJECTION: Self = Self(1 << 4);
	/// A `ConstRef` is in it: its value can replace it, once evaluated.
	pub(super) const HAS_CONST_REF: Self = Self(1 << 5);
	/// A slice or an array is in it, held directly or by a tuple's element:
	/// as an expression's type, data not placed in a memory yet, which its
	/// context places. Only a tuple passes it on; behind a pointer, in a
	/// nominal type's arguments or in a function type the data is placed (or
	/// is no expression's own), so those drop it.
	pub(super) const HAS_UNPLACED: Self = Self(1 << 6);

	fn union(self, other: Self) -> Self {
		Self(self.0 | other.0)
	}

	fn without(self, other: Self) -> Self {
		Self(self.0 & !other.0)
	}

	fn contains(self, other: Self) -> bool {
		self.0 & other.0 == other.0
	}
}

/// `<base as Trait>::Item`, read off an interned `Type::Alias`: `declaration`
/// is the trait's `Item`, whose owner is the trait.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) struct Projection {
	pub(super) declaration: AliasIdx,
	pub(super) base: TypeIndex,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
#[cfg_attr(any(debug_assertions, test), serde(transparent))]
pub struct TypeInterner {
	entries: Vec<Type>,
	/// Each entry's flags, by the entry's index.
	#[cfg_attr(any(debug_assertions, test), serde(skip))]
	flags: Vec<TypeFlags>,
	/// Every `TypeList`'s elements, back to back.
	#[cfg_attr(any(debug_assertions, test), serde(skip))]
	lists: Vec<TypeIndex>,
	/// The index of every entry, found by its contents: a type's fields
	/// and its list's elements, never where the list is stored.
	#[cfg_attr(any(debug_assertions, test), serde(skip))]
	index_lookup: HashTable<TypeIndex>,
	/// Every list but the empty one, found by its elements.
	#[cfg_attr(any(debug_assertions, test), serde(skip))]
	list_lookup: HashTable<TypeList>,
	#[cfg_attr(any(debug_assertions, test), serde(skip))]
	hasher: FxBuildHasher,
}

impl Type {
	/// This type with its list blanked, and the list: hashing and comparing
	/// the first ignores where the list lives, so the list is compared by
	/// its elements.
	fn split_list(self) -> (Type, TypeList) {
		match self {
			Type::Tuple { elements } => (
				Type::Tuple {
					elements: TypeList::EMPTY,
				},
				elements,
			),
			Type::Struct {
				struct_index,
				type_args,
			} => (
				Type::Struct {
					struct_index,
					type_args: TypeList::EMPTY,
				},
				type_args,
			),
			Type::Enum {
				enum_index,
				type_args,
			} => (
				Type::Enum {
					enum_index,
					type_args: TypeList::EMPTY,
				},
				type_args,
			),
			Type::Memory {
				memory_index,
				type_args,
			} => (
				Type::Memory {
					memory_index,
					type_args: TypeList::EMPTY,
				},
				type_args,
			),
			Type::Global {
				global_index,
				type_args,
			} => (
				Type::Global {
					global_index,
					type_args: TypeList::EMPTY,
				},
				type_args,
			),
			Type::Function {
				func_index,
				type_args,
			} => (
				Type::Function {
					func_index,
					type_args: TypeList::EMPTY,
				},
				type_args,
			),
			Type::ConstRef {
				constant,
				type_args,
			} => (
				Type::ConstRef {
					constant,
					type_args: TypeList::EMPTY,
				},
				type_args,
			),
			Type::Alias { alias, args } => (
				Type::Alias {
					alias,
					args: TypeList::EMPTY,
				},
				args,
			),
			ty => (ty, TypeList::EMPTY),
		}
	}
}

/// Fills a generic argument's empty `slot` with `ty`. A filled slot keeps its
/// argument, unless one side is a reported `ERROR`, which takes the other
/// with it.
pub(super) fn learn_slot(slot: &mut Option<TypeIndex>, ty: TypeIndex) {
	match *slot {
		None => *slot = Some(ty),
		Some(known)
			if known != ty
				&& (known == TypeIndex::ERROR || ty == TypeIndex::ERROR) =>
		{
			*slot = Some(TypeIndex::ERROR);
		}
		Some(_) => {}
	}
}

impl TypeInterner {
	/// Match a resolved impl target against one receiver. The parameters on
	/// its frame's chain are holes, filled into the chain's flat argument
	/// list (see `Substitution`); a nested frame's parameters are ordinary
	/// identities. All holes must be determined by the target. A receiver
	/// that is not known yet matches nothing.
	pub(super) fn match_impl_target(
		&self,
		pattern: FrameType,
		actual: TypeIndex,
		frames: &GenericFrameArena,
	) -> Option<ImplArgs> {
		let mut slots =
			SmallVec::<[Option<TypeIndex>; INLINE_GENERIC_ARGS]>::from_elem(
				None,
				frames.generic_count(pattern.frame),
			);
		self.match_pattern(
			pattern.ty,
			actual,
			frames,
			pattern.frame,
			&mut slots,
		)?;
		slots.into_iter().collect()
	}

	pub(super) fn match_pattern(
		&self,
		pattern: TypeIndex,
		actual: TypeIndex,
		frames: &GenericFrameArena,
		frame: GenericFrameIdx,
		args: &mut [Option<TypeIndex>],
	) -> Option<()> {
		let (expected, found) = (self.resolve(pattern), self.resolve(actual));
		if matches!(expected, Type::Error | Type::InferVar(_))
			|| matches!(found, Type::Error | Type::InferVar(_))
		{
			return None;
		}
		match (expected, found) {
			(Type::GenericParam { index, .. }, _) => {
				match frames.flat_slot(frame, pattern, *index) {
					Some(slot) => match args.get_mut(slot)? {
						Some(known) => (*known == actual).then_some(()),
						empty => {
							*empty = Some(actual);
							Some(())
						}
					},
					None => (pattern == actual).then_some(()),
				}
			}
			(
				Type::Struct {
					struct_index: a,
					type_args: xs,
				},
				Type::Struct {
					struct_index: b,
					type_args: ys,
				},
			) if a == b => self.match_patterns(
				self.list(*xs),
				self.list(*ys),
				frames,
				frame,
				args,
			),
			(Type::Tuple { elements: xs }, Type::Tuple { elements: ys }) => {
				self.match_patterns(
					self.list(*xs),
					self.list(*ys),
					frames,
					frame,
					args,
				)
			}
			(
				Type::Function {
					func_index: a,
					type_args: xs,
				},
				Type::Function {
					func_index: b,
					type_args: ys,
				},
			) if a == b => self.match_patterns(
				self.list(*xs),
				self.list(*ys),
				frames,
				frame,
				args,
			),
			(
				Type::Enum {
					enum_index: a,
					type_args: xs,
				},
				Type::Enum {
					enum_index: b,
					type_args: ys,
				},
			) if a == b => self.match_patterns(
				self.list(*xs),
				self.list(*ys),
				frames,
				frame,
				args,
			),
			(
				Type::Memory {
					memory_index: a,
					type_args: xs,
				},
				Type::Memory {
					memory_index: b,
					type_args: ys,
				},
			) if a == b => self.match_patterns(
				self.list(*xs),
				self.list(*ys),
				frames,
				frame,
				args,
			),
			(
				Type::Global {
					global_index: a,
					type_args: xs,
				},
				Type::Global {
					global_index: b,
					type_args: ys,
				},
			) if a == b => self.match_patterns(
				self.list(*xs),
				self.list(*ys),
				frames,
				frame,
				args,
			),
			(
				Type::ConstRef {
					constant: a,
					type_args: xs,
				},
				Type::ConstRef {
					constant: b,
					type_args: ys,
				},
			) if a == b => self.match_patterns(
				self.list(*xs),
				self.list(*ys),
				frames,
				frame,
				args,
			),
			(
				Type::TypedFuncref {
					param: xp,
					result: xr,
				},
				Type::TypedFuncref {
					param: yp,
					result: yr,
				},
			) => {
				self.match_pattern(*xp, *yp, frames, frame, args)?;
				self.match_pattern(*xr, *yr, frames, frame, args)
			}
			(
				Type::Pointer {
					to: x,
					memory: xm,
					ownership: xo,
				},
				Type::Pointer {
					to: y,
					memory: ym,
					ownership: yo,
				},
			) if xo == yo => {
				self.match_pattern(*x, *y, frames, frame, args)?;
				self.match_pattern(*xm, *ym, frames, frame, args)
			}
			(
				Type::Array { of: x, length: xl },
				Type::Array { of: y, length: yl },
			) => {
				self.match_pattern(*x, *y, frames, frame, args)?;
				self.match_pattern(*xl, *yl, frames, frame, args)
			}
			(Type::Slice { of: x }, Type::Slice { of: y }) => {
				self.match_pattern(*x, *y, frames, frame, args)
			}
			(Type::Singleton { value: x }, Type::Singleton { value: y }) => {
				self.match_pattern(*x, *y, frames, frame, args)
			}
			(
				Type::Alias { alias: a, args: xs },
				Type::Alias { alias: b, args: ys },
			) if a == b => self.match_patterns(
				self.list(*xs),
				self.list(*ys),
				frames,
				frame,
				args,
			),
			_ if pattern == actual => Some(()),
			_ => None,
		}
	}

	fn match_patterns(
		&self,
		expected: &[TypeIndex],
		found: &[TypeIndex],
		frames: &GenericFrameArena,
		frame: GenericFrameIdx,
		args: &mut [Option<TypeIndex>],
	) -> Option<()> {
		if expected.len() != found.len() {
			return None;
		}
		for (pattern, actual) in
			expected.iter().copied().zip(found.iter().copied())
		{
			self.match_pattern(pattern, actual, frames, frame, args)?;
		}
		Some(())
	}

	/// `bool` and `char` are core's `Bool` and `Char`, which hold the
	/// `BOOL` and `CHAR` slots, so interning their types finds them.
	pub fn new(bool: EnumIdx, char: StructIdx) -> Self {
		let mut types = Self {
			entries: Vec::new(),
			flags: Vec::new(),
			lists: Vec::new(),
			index_lookup: HashTable::new(),
			list_lookup: HashTable::new(),
			hasher: FxBuildHasher,
		};
		// Order must match the `TypeIndex` constants below.
		for ty in [
			Type::Error,
			// `()` is the empty tuple, not a type of its own, so interning
			// an empty tuple anywhere finds this slot.
			Type::Tuple {
				elements: TypeList::EMPTY,
			},
			Type::Never,
			Type::ConstInt,
			Type::ConstFloat,
			Type::U8,
			Type::I8,
			Type::U16,
			Type::I16,
			Type::U32,
			Type::I32,
			Type::U64,
			Type::I64,
			Type::F32,
			Type::F64,
			Type::Enum {
				enum_index: bool,
				type_args: TypeList::EMPTY,
			},
			Type::Struct {
				struct_index: char,
				type_args: TypeList::EMPTY,
			},
			Type::Funcref,
			Type::ConstChar,
			Type::V128,
		] {
			types.intern(ty);
		}
		for lane in Primitive::ALL {
			types.intern(Type::Vector { lane });
		}
		types
	}

	/// An interner whose `Bool` and `Char` are no declaration, for tests
	/// that have none.
	#[cfg(test)]
	pub(super) fn for_tests() -> Self {
		Self::new(EnumIdx::new(u32::MAX - 1), StructIdx::new(u32::MAX - 1))
	}

	/// Interns a type whose list, if it has one, is already stored.
	pub fn intern(&mut self, ty: Type) -> TypeIndex {
		// There is no tuple of one: it is its element.
		if let Type::Tuple { elements } = ty
			&& let [element] = *self.list(elements)
		{
			return element;
		}
		let (shape, list) = ty.split_list();
		let hash = self.hasher.hash_one((shape, list.slice(&self.lists)));
		match self.find(hash, shape, list.slice(&self.lists)) {
			Some(index) => index,
			None => self.insert(hash, ty),
		}
	}

	pub fn intern_tuple(&mut self, elements: &[TypeIndex]) -> TypeIndex {
		// There is no tuple of one: it is its element.
		if let [element] = *elements {
			return element;
		}
		let shape = Type::Tuple {
			elements: TypeList::EMPTY,
		};
		let hash = self.hasher.hash_one((shape, elements));
		if let Some(index) = self.find(hash, shape, elements) {
			return index;
		}
		// Stored only now, when no equal type exists yet.
		let list = self.push_list(elements);
		self.insert(hash, Type::Tuple { elements: list })
	}

	pub fn intern_struct(
		&mut self,
		struct_index: StructIdx,
		type_args: &[TypeIndex],
	) -> TypeIndex {
		let shape = Type::Struct {
			struct_index,
			type_args: TypeList::EMPTY,
		};
		let hash = self.hasher.hash_one((shape, type_args));
		if let Some(index) = self.find(hash, shape, type_args) {
			return index;
		}
		let list = self.push_list(type_args);
		self.insert(
			hash,
			Type::Struct {
				struct_index,
				type_args: list,
			},
		)
	}

	pub fn intern_enum(
		&mut self,
		enum_index: EnumIdx,
		type_args: &[TypeIndex],
	) -> TypeIndex {
		let shape = Type::Enum {
			enum_index,
			type_args: TypeList::EMPTY,
		};
		let hash = self.hasher.hash_one((shape, type_args));
		if let Some(index) = self.find(hash, shape, type_args) {
			return index;
		}
		let list = self.push_list(type_args);
		self.insert(
			hash,
			Type::Enum {
				enum_index,
				type_args: list,
			},
		)
	}

	pub fn intern_memory(
		&mut self,
		memory_index: MemoryIdx,
		type_args: &[TypeIndex],
	) -> TypeIndex {
		let shape = Type::Memory {
			memory_index,
			type_args: TypeList::EMPTY,
		};
		let hash = self.hasher.hash_one((shape, type_args));
		if let Some(index) = self.find(hash, shape, type_args) {
			return index;
		}
		let list = self.push_list(type_args);
		self.insert(
			hash,
			Type::Memory {
				memory_index,
				type_args: list,
			},
		)
	}

	pub fn intern_global(
		&mut self,
		global_index: GlobalIdx,
		type_args: &[TypeIndex],
	) -> TypeIndex {
		let shape = Type::Global {
			global_index,
			type_args: TypeList::EMPTY,
		};
		let hash = self.hasher.hash_one((shape, type_args));
		if let Some(index) = self.find(hash, shape, type_args) {
			return index;
		}
		let list = self.push_list(type_args);
		self.insert(
			hash,
			Type::Global {
				global_index,
				type_args: list,
			},
		)
	}

	pub fn intern_function(
		&mut self,
		func_index: FunctionIdx,
		type_args: &[TypeIndex],
	) -> TypeIndex {
		let shape = Type::Function {
			func_index,
			type_args: TypeList::EMPTY,
		};
		let hash = self.hasher.hash_one((shape, type_args));
		if let Some(index) = self.find(hash, shape, type_args) {
			return index;
		}
		let list = self.push_list(type_args);
		self.insert(
			hash,
			Type::Function {
				func_index,
				type_args: list,
			},
		)
	}

	pub(super) fn intern_alias(
		&mut self,
		alias: AliasIdx,
		args: &[TypeIndex],
	) -> TypeIndex {
		let shape = Type::Alias {
			alias,
			args: TypeList::EMPTY,
		};
		let hash = self.hasher.hash_one((shape, args));
		if let Some(index) = self.find(hash, shape, args) {
			return index;
		}
		let list = self.push_list(args);
		self.insert(hash, Type::Alias { alias, args: list })
	}

	/// `<base as Trait>::Item`, `declaration` being the trait's `Item`.
	pub(super) fn intern_projection(
		&mut self,
		declaration: AliasIdx,
		base: TypeIndex,
	) -> TypeIndex {
		self.intern_alias(declaration, &[base])
	}

	/// The trait declaration and the `Self` a projection names; `None` for
	/// any other type.
	pub(super) fn projection(&self, ty: TypeIndex) -> Option<Projection> {
		match *self.resolve(ty) {
			Type::Alias { alias, args } => Some(Projection {
				declaration: alias,
				base: self.list(args)[0],
			}),
			_ => None,
		}
	}

	pub(super) fn intern_const_ref(
		&mut self,
		constant: ConstIdx,
		type_args: &[TypeIndex],
	) -> TypeIndex {
		let shape = Type::ConstRef {
			constant,
			type_args: TypeList::EMPTY,
		};
		let hash = self.hasher.hash_one((shape, type_args));
		if let Some(index) = self.find(hash, shape, type_args) {
			return index;
		}
		let list = self.push_list(type_args);
		self.insert(
			hash,
			Type::ConstRef {
				constant,
				type_args: list,
			},
		)
	}

	/// The list of `elements`: an equal one if it is stored already, else
	/// a new one.
	pub(super) fn push_list<'e>(
		&mut self,
		elements: impl IntoIterator<Item = &'e TypeIndex>,
	) -> TypeList {
		// Appended first, to be hashed and compared as a slice; dropped
		// again if an equal list is stored already.
		let start = self.lists.len();
		self.lists.extend(elements);
		let pushed = TypeList {
			start: u32::try_from(start)
				.expect("type interner exceeded u32 list capacity"),
			len: u32::try_from(self.lists.len() - start).unwrap(),
		};
		if pushed.is_empty() {
			return TypeList::EMPTY;
		}
		let Self {
			lists,
			list_lookup,
			hasher,
			..
		} = self;
		let elements = pushed.slice(lists);
		let hash = hasher.hash_one(elements);
		let list = *list_lookup
			.entry(
				hash,
				|&known| known.slice(lists) == elements,
				|&known| hasher.hash_one(known.slice(lists)),
			)
			.or_insert(pushed)
			.get();
		if list != pushed {
			self.lists.truncate(start);
		}
		list
	}

	fn find(
		&self,
		hash: u64,
		shape: Type,
		elements: &[TypeIndex],
	) -> Option<TypeIndex> {
		self.index_lookup
			.find(hash, |&index| {
				let (candidate, list) = self.resolve(index).split_list();
				candidate == shape && list.slice(&self.lists) == elements
			})
			.copied()
	}

	fn insert(&mut self, hash: u64, ty: Type) -> TypeIndex {
		let index = TypeIndex::new(
			u32::try_from(self.entries.len())
				.expect("type interner exceeded u32 index capacity"),
		);
		let flags = self.flags_of(ty);
		self.entries.push(ty);
		self.flags.push(flags);
		let Self {
			entries,
			flags: _,
			lists,
			index_lookup,
			list_lookup: _,
			hasher,
		} = self;
		// Growing the table rehashes what it holds, from the same contents.
		index_lookup.insert_unique(hash, index, |&index| {
			let (shape, list) = entries[usize::from(index)].split_list();
			hasher.hash_one((shape, list.slice(lists)))
		});
		index
	}

	pub fn list(&self, list: TypeList) -> &[TypeIndex] {
		list.slice(&self.lists)
	}

	/// The flags of a list's elements, joined.
	fn flags_of_list(&self, list: TypeList) -> TypeFlags {
		list.slice(&self.lists)
			.iter()
			.fold(TypeFlags::default(), |flags, &part| {
				flags.union(self.flags[usize::from(part)])
			})
	}

	/// The flags of a type about to be interned: its own kind's, joined with
	/// those of its parts, which are interned already.
	fn flags_of(&self, ty: Type) -> TypeFlags {
		match ty {
			Type::InferVar(_) => TypeFlags::HAS_INFER_VAR,
			Type::Error => TypeFlags::HAS_ERROR,
			Type::ConstInt | Type::ConstFloat | Type::ConstChar => {
				TypeFlags::HAS_CONST_KIND
			}
			Type::Tuple { elements } => self.flags_of_list(elements),
			Type::Struct { type_args, .. }
			| Type::Function { type_args, .. }
			| Type::Enum { type_args, .. }
			| Type::Memory { type_args, .. }
			| Type::Global { type_args, .. } => self
				.flags_of_list(type_args)
				.without(TypeFlags::HAS_UNPLACED),
			Type::Pointer { to, memory, .. } => self.flags[usize::from(to)]
				.union(self.flags[usize::from(memory)])
				.without(TypeFlags::HAS_UNPLACED),
			Type::Slice { of } => {
				TypeFlags::HAS_UNPLACED.union(self.flags[usize::from(of)])
			}
			Type::Singleton { value } => {
				self.flags[usize::from(value)].without(TypeFlags::HAS_UNPLACED)
			}
			Type::Array { of, length } => TypeFlags::HAS_UNPLACED
				.union(self.flags[usize::from(of)])
				.union(self.flags[usize::from(length)]),
			Type::TypedFuncref { param, result } => self.flags
				[usize::from(param)]
			.union(self.flags[usize::from(result)])
			.without(TypeFlags::HAS_UNPLACED),
			Type::Alias { args, .. } => TypeFlags::HAS_PROJECTION
				.union(self.flags_of_list(args))
				.without(TypeFlags::HAS_UNPLACED),
			Type::ConstRef { type_args, .. } => TypeFlags::HAS_PROJECTION
				.union(TypeFlags::HAS_CONST_REF)
				.union(self.flags_of_list(type_args))
				.without(TypeFlags::HAS_UNPLACED),
			Type::GenericParam { .. } => TypeFlags::HAS_PARAM,
			Type::Never
			| Type::U8
			| Type::I8
			| Type::U16
			| Type::I16
			| Type::U32
			| Type::I32
			| Type::U64
			| Type::I64
			| Type::F32
			| Type::F64
			| Type::Funcref
			| Type::V128
			| Type::Vector { .. }
			| Type::IntValue { .. }
			| Type::CharValue(_) => TypeFlags::default(),
		}
	}

	/// Whether an `InferVar` is anywhere in `ty`.
	pub(super) fn has_infer_var(&self, ty: TypeIndex) -> bool {
		self.flags[usize::from(ty)].contains(TypeFlags::HAS_INFER_VAR)
	}

	/// Whether something in `ty` was reported (an `Error` anywhere in it).
	pub fn has_error(&self, ty: TypeIndex) -> bool {
		self.flags[usize::from(ty)].contains(TypeFlags::HAS_ERROR)
	}

	/// `ty`, collapsed to `ERROR` when an `Error` is anywhere in it: a type
	/// built of a reported part would only be reported again, as a mismatch
	/// against `Wrapper<{unknown}>`.
	pub(super) fn collapse_error(&self, ty: TypeIndex) -> TypeIndex {
		if self.has_error(ty) {
			TypeIndex::ERROR
		} else {
			ty
		}
	}

	/// Whether a const kind is anywhere in `ty`.
	/// The declared type of the constant parameter `ty` is, or `None` when
	/// `ty` is no constant parameter.
	pub(super) fn const_param_type(&self, ty: TypeIndex) -> Option<TypeIndex> {
		match *self.resolve(ty) {
			Type::GenericParam {
				kind: ParamKind::Const { ty },
				..
			} => Some(ty),
			_ => None,
		}
	}

	pub(super) fn has_const_kind(&self, ty: TypeIndex) -> bool {
		self.flags[usize::from(ty)].contains(TypeFlags::HAS_CONST_KIND)
	}

	/// Whether `ty` is a slice or an array, `[T]` or `[T; N]`: as an
	/// expression's type, data not placed in a memory yet (a string or array
	/// literal, a constant holding one), which its context places.
	pub(super) fn is_unplaced(&self, ty: TypeIndex) -> bool {
		matches!(self.resolve(ty), Type::Slice { .. } | Type::Array { .. })
	}

	/// Whether a slice or an array is in `ty`, held directly or by a
	/// tuple (`HAS_UNPLACED`).
	pub(super) fn has_unplaced(&self, ty: TypeIndex) -> bool {
		self.flags[usize::from(ty)].contains(TypeFlags::HAS_UNPLACED)
	}

	/// Whether an expression of type `ty` waits for its context: an untyped
	/// literal is given a type, and unplaced data a memory, a tuple's
	/// included.
	pub fn needs_context(&self, ty: TypeIndex) -> bool {
		self.has_const_kind(ty) || self.has_unplaced(ty)
	}

	/// Whether `ty`'s head is a parameter or a projection: the types with
	/// declarations of their own (a parameter's bounds, the bounds its trait
	/// declares on an associated type), which hold wherever `ty` is used.
	pub(super) fn is_param_or_projection(&self, ty: TypeIndex) -> bool {
		matches!(
			self.resolve(ty),
			Type::GenericParam { .. } | Type::Alias { .. }
		)
	}

	/// Whether `ty` is a parameter or a projection out of one (`T::Item`,
	/// `T::Item::Size`): the only types that take traits and equalities from
	/// assumptions. Any other type has a trait exactly when an impl or a
	/// builtin says so: a tuple or a pointer, and a projection out of a
	/// concrete type too (`<P as Container>::Item` is whatever `P`'s impl
	/// says, unreduced or not).
	pub(super) fn is_abstract(&self, ty: TypeIndex) -> bool {
		match *self.resolve(ty) {
			Type::GenericParam { .. } => true,
			Type::Alias { args, .. } => self.is_abstract(self.list(args)[0]),
			_ => false,
		}
	}

	/// Whether something in `ty` is a parameter: without one, no substitution
	/// changes it.
	pub(super) fn has_param(&self, ty: TypeIndex) -> bool {
		self.flags[usize::from(ty)].contains(TypeFlags::HAS_PARAM)
	}

	/// Whether something in `ty` is a projection: without one, it is already
	/// normal, in every assumption context.
	pub(super) fn has_projection(&self, ty: TypeIndex) -> bool {
		self.flags[usize::from(ty)].contains(TypeFlags::HAS_PROJECTION)
	}

	/// Whether something in `ty` is a constant named, not evaluated: without
	/// one, no value changes it.
	pub(super) fn has_const_ref(&self, ty: TypeIndex) -> bool {
		self.flags[usize::from(ty)].contains(TypeFlags::HAS_CONST_REF)
	}

	/// Learns parameters of `frame` from a value: walks `declared`, a type
	/// written in `frame`, beside `actual`, the value's type, and fills each
	/// of `frame`'s parameters' empty slot with the part of `actual` at its
	/// position.
	/// Parts that do not line up teach nothing; the value's own check against
	/// the declared type reports them. A value with an untyped literal in it
	/// is not known yet, so it teaches nothing either.
	pub(super) fn learn(
		&self,
		frames: &GenericFrameArena,
		slots: &mut [Option<TypeIndex>],
		declared: FrameType,
		actual: TypeIndex,
	) {
		self.learn_parts(frames, declared.frame, slots, declared.ty, actual);
	}

	fn learn_parts(
		&self,
		frames: &GenericFrameArena,
		frame: GenericFrameIdx,
		slots: &mut [Option<TypeIndex>],
		declared: TypeIndex,
		actual: TypeIndex,
	) {
		if self.has_const_kind(actual) {
			return;
		}
		match (*self.resolve(declared), *self.resolve(actual)) {
			(Type::GenericParam { index, .. }, _) => {
				let Some(slot) = frames.flat_slot(frame, declared, index)
				else {
					return;
				};
				learn_slot(&mut slots[slot], actual);
			}
			(
				Type::Tuple { elements: declared },
				Type::Tuple { elements: actual },
			) => self.learn_lists(frames, frame, slots, declared, actual),
			(
				Type::Struct {
					struct_index,
					type_args: declared,
				},
				Type::Struct {
					struct_index: other,
					type_args: actual,
				},
			) if struct_index == other => {
				self.learn_lists(frames, frame, slots, declared, actual)
			}
			(
				Type::Enum {
					enum_index,
					type_args: declared,
				},
				Type::Enum {
					enum_index: other,
					type_args: actual,
				},
			) if enum_index == other => {
				self.learn_lists(frames, frame, slots, declared, actual)
			}
			(
				Type::Memory {
					memory_index,
					type_args: declared,
				},
				Type::Memory {
					memory_index: other,
					type_args: actual,
				},
			) if memory_index == other => {
				self.learn_lists(frames, frame, slots, declared, actual)
			}
			(
				Type::Global {
					global_index,
					type_args: declared,
				},
				Type::Global {
					global_index: other,
					type_args: actual,
				},
			) if global_index == other => {
				self.learn_lists(frames, frame, slots, declared, actual)
			}
			(
				Type::Function {
					func_index,
					type_args: declared,
				},
				Type::Function {
					func_index: other,
					type_args: actual,
				},
			) if func_index == other => {
				self.learn_lists(frames, frame, slots, declared, actual)
			}
			(
				Type::ConstRef {
					constant,
					type_args: declared,
				},
				Type::ConstRef {
					constant: other,
					type_args: actual,
				},
			) if constant == other => {
				self.learn_lists(frames, frame, slots, declared, actual)
			}
			(
				Type::TypedFuncref { param, result },
				Type::TypedFuncref {
					param: other_param,
					result: other_result,
				},
			) => {
				self.learn_parts(frames, frame, slots, param, other_param);
				self.learn_parts(frames, frame, slots, result, other_result);
			}
			(
				Type::Pointer {
					to,
					memory,
					ownership,
				},
				Type::Pointer {
					to: other_to,
					memory: other_memory,
					ownership: other_ownership,
				},
			) if ownership == other_ownership
				// An exclusive pointer is accepted where a shared one is
				// declared (`expect` converts it), so it teaches as one.
				|| (ownership == crate::ast::Ownership::Shared
					&& other_ownership == crate::ast::Ownership::Exclusive) =>
			{
				self.learn_parts(frames, frame, slots, to, other_to);
				self.learn_parts(frames, frame, slots, memory, other_memory);
			}
			(Type::Slice { of }, Type::Slice { of: other_of }) => {
				self.learn_parts(frames, frame, slots, of, other_of);
			}
			(
				Type::Singleton { value },
				Type::Singleton { value: other_value },
			) => {
				self.learn_parts(frames, frame, slots, value, other_value);
			}
			(
				Type::Array { of, length },
				Type::Array {
					of: other_of,
					length: other_length,
				},
			) => {
				self.learn_parts(frames, frame, slots, of, other_of);
				self.learn_parts(frames, frame, slots, length, other_length);
			}
			// A projection's value is not its base: `<T as Tr>::X` being `u8`
			// says nothing of `T`.
			_ => {}
		}
	}

	/// `learn` over two lists, element by element, when their lengths agree.
	fn learn_lists(
		&self,
		frames: &GenericFrameArena,
		frame: GenericFrameIdx,
		slots: &mut [Option<TypeIndex>],
		declared: TypeList,
		actual: TypeList,
	) {
		if declared.len() != actual.len() {
			return;
		}
		for at in 0..declared.len() {
			let (part, other) =
				(self.list(declared)[at], self.list(actual)[at]);
			self.learn_parts(frames, frame, slots, part, other);
		}
	}

	#[inline]
	pub fn resolve(&self, index: TypeIndex) -> &Type {
		&self.entries[usize::from(index)]
	}

	/// Replaces parameters from one frame throughout `ty`. Parameters from
	/// other frames stay unchanged, and replacements are inserted as-is:
	/// this does not recursively substitute inside `substitution.args`.
	/// Projections keep their identity and only substitute their receiver;
	/// selecting an impl or normalizing its value is a separate operation.
	/// Unchanged types retain their indices without allocating. Child lists
	/// are copied only after a change requires a new owning type node.
	///
	/// Panics if an encountered parameter in the targeted frame has no
	/// corresponding argument. Argument arity is the caller's responsibility.
	/// Substitutes every element of `list`, returning `list` unchanged without
	/// allocating when no element contains a parameter in `substitution.frame`.
	pub(super) fn substitute_type_list(
		&mut self,
		list: TypeList,
		substitution: Substitution<'_>,
	) -> TypeList {
		match self.substitute_list(list, substitution) {
			Some(substituted) => self.push_list(&substituted),
			None => list,
		}
	}

	/// `ty` with `args` for the parameters of its frame's chain, every one
	/// of them.
	pub(super) fn instantiate(
		&mut self,
		ty: FrameType,
		frames: &GenericFrameArena,
		args: &[TypeIndex],
	) -> TypeIndex {
		debug_assert_eq!(
			args.len(),
			frames.generic_count(ty.frame),
			"an instantiation gives every parameter of the chain"
		);
		self.substitute(
			ty.ty,
			Substitution {
				frames,
				frame: ty.frame,
				args,
			},
		)
	}

	/// Whether `ty` mentions any `GenericParam` whose flat index satisfies `pred`.
	pub(super) fn references_param(
		&self,
		ty: TypeIndex,
		pred: impl Fn(u32) -> bool + Copy,
	) -> bool {
		if !self.has_param(ty) {
			return false;
		}
		match *self.resolve(ty) {
			Type::GenericParam { index, .. } => pred(index),
			Type::Tuple { elements: list }
			| Type::Struct {
				type_args: list, ..
			}
			| Type::Function {
				type_args: list, ..
			}
			| Type::Enum {
				type_args: list, ..
			}
			| Type::Memory {
				type_args: list, ..
			}
			| Type::Global {
				type_args: list, ..
			}
			| Type::ConstRef {
				type_args: list, ..
			}
			| Type::Alias { args: list, .. } => self
				.list(list)
				.iter()
				.any(|&item| self.references_param(item, pred)),
			Type::TypedFuncref {
				param: a,
				result: b,
			}
			| Type::Pointer {
				to: a, memory: b, ..
			}
			| Type::Array { of: a, length: b } => {
				self.references_param(a, pred) || self.references_param(b, pred)
			}
			Type::Slice { of } => self.references_param(of, pred),
			Type::Singleton { value } => self.references_param(value, pred),
			_ => false,
		}
	}

	pub(super) fn substitute(
		&mut self,
		ty: TypeIndex,
		substitution: Substitution<'_>,
	) -> TypeIndex {
		if !self.has_param(ty) {
			return ty;
		}
		match *self.resolve(ty) {
			Type::GenericParam { index, .. } => match substitution
				.frames
				.flat_slot(substitution.frame, ty, index)
			{
				Some(slot) => *substitution.args.get(slot).expect(
					"substitution is missing an argument for its parameter chain",
				),
				None => ty,
			},
			Type::Tuple { elements } => {
				match self.substitute_list(elements, substitution) {
					Some(elements) => self.intern_tuple(&elements),
					None => ty,
				}
			}
			Type::Struct {
				struct_index,
				type_args,
			} => match self.substitute_list(type_args, substitution) {
				Some(type_args) => self.intern_struct(struct_index, &type_args),
				None => ty,
			},
			Type::Function {
				func_index,
				type_args,
			} => match self.substitute_list(type_args, substitution) {
				Some(type_args) => self.intern_function(func_index, &type_args),
				None => ty,
			},
			Type::Enum {
				enum_index,
				type_args,
			} => match self.substitute_list(type_args, substitution) {
				Some(type_args) => self.intern_enum(enum_index, &type_args),
				None => ty,
			},
			Type::Memory {
				memory_index,
				type_args,
			} => match self.substitute_list(type_args, substitution) {
				Some(type_args) => self.intern_memory(memory_index, &type_args),
				None => ty,
			},
			Type::Global {
				global_index,
				type_args,
			} => match self.substitute_list(type_args, substitution) {
				Some(type_args) => self.intern_global(global_index, &type_args),
				None => ty,
			},
			Type::ConstRef {
				constant,
				type_args,
			} => match self.substitute_list(type_args, substitution) {
				Some(type_args) => self.intern_const_ref(constant, &type_args),
				None => ty,
			},
			Type::TypedFuncref { param, result } => {
				let next_param = self.substitute(param, substitution);
				let next_result = self.substitute(result, substitution);
				if next_param == param && next_result == result {
					ty
				} else {
					self.intern(Type::TypedFuncref {
						param: next_param,
						result: next_result,
					})
				}
			}
			Type::Pointer {
				to,
				memory,
				ownership,
			} => {
				let next_to = self.substitute(to, substitution);
				let next_memory = self.substitute(memory, substitution);
				if next_to == to && next_memory == memory {
					ty
				} else {
					self.intern(Type::Pointer {
						to: next_to,
						memory: next_memory,
						ownership,
					})
				}
			}
			Type::Array { of, length } => {
				let next_of = self.substitute(of, substitution);
				let next_length = self.substitute(length, substitution);
				if next_of == of && next_length == length {
					ty
				} else {
					self.intern(Type::Array {
						of: next_of,
						length: next_length,
					})
				}
			}
			Type::Slice { of } => {
				let next_of = self.substitute(of, substitution);
				if next_of == of {
					ty
				} else {
					self.intern(Type::Slice { of: next_of })
				}
			}
			Type::Singleton { value } => {
				let next_value = self.substitute(value, substitution);
				if next_value == value {
					ty
				} else {
					self.intern(Type::Singleton { value: next_value })
				}
			}
			Type::Alias { alias, args } => {
				match self.substitute_list(args, substitution) {
					Some(args) => self.intern_alias(alias, &args),
					None => ty,
				}
			}
			Type::Error
			| Type::InferVar(_)
			| Type::Never
			| Type::ConstInt
			| Type::ConstFloat
			| Type::ConstChar
			| Type::U8
			| Type::I8
			| Type::U16
			| Type::I16
			| Type::U32
			| Type::I32
			| Type::U64
			| Type::I64
			| Type::F32
			| Type::F64
			| Type::Funcref
			| Type::V128
			| Type::Vector { .. }
			| Type::IntValue { .. }
			| Type::CharValue(_) => ty,
		}
	}

	/// The substituted elements, copied only after the first changed one.
	/// Each element is read by position: substituting may store more lists.
	fn substitute_list(
		&mut self,
		list: TypeList,
		substitution: Substitution<'_>,
	) -> Option<SmallVec<[TypeIndex; 4]>> {
		let mut substituted: Option<SmallVec<[TypeIndex; 4]>> = None;
		for index in 0..list.len as usize {
			let original = self.list(list)[index];
			let next = self.substitute(original, substitution);
			if next != original {
				substituted.get_or_insert_with(|| {
					SmallVec::from_slice(self.list(list))
				})[index] = next;
			}
		}
		substituted
	}
}

// A `Copy` handle into a `GenericFrameArena` — see that type's doc comment.
index_newtype!(GenericFrameIdx);

/// A type in terms of the parameters of `frame`'s chain, as a signature
/// states it. It is a type only inside `frame` or a frame nested in it
/// (`in_frame`); anywhere else it is instantiated with arguments for the
/// chain (`Semantics::instantiate`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct FrameType {
	frame: GenericFrameIdx,
	ty: TypeIndex,
}

impl FrameType {
	pub(super) fn new(frame: GenericFrameIdx, ty: TypeIndex) -> Self {
		Self { frame, ty }
	}

	pub fn frame(self) -> GenericFrameIdx {
		self.frame
	}

	/// The type read in `reader`, which is `frame` or nested inside it.
	pub(super) fn in_frame(
		self,
		frames: &GenericFrameArena,
		reader: GenericFrameIdx,
	) -> TypeIndex {
		debug_assert!(
			frames.encloses(self.frame, reader),
			"a frame's type is read outside it"
		);
		self.ty
	}

	/// The type read in the frame it is written in, as its declaration's
	/// own checks read it.
	pub(super) fn in_own_frame(self) -> TypeIndex {
		self.ty
	}

	/// The type in its frame's own terms, to show it or read its shape:
	/// never compared with a type of another frame.
	pub fn as_written(self) -> TypeIndex {
		self.ty
	}
}

/// A list of types in terms of the parameters of `frame`'s chain, as
/// `FrameType` is one.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct FrameTypeList {
	frame: GenericFrameIdx,
	list: TypeList,
}

impl FrameTypeList {
	pub(super) fn new(frame: GenericFrameIdx, list: TypeList) -> Self {
		Self { frame, list }
	}

	pub fn frame(self) -> GenericFrameIdx {
		self.frame
	}

	pub fn len(self) -> usize {
		self.list.len()
	}

	pub fn is_empty(self) -> bool {
		self.list.is_empty()
	}

	pub fn get(self, types: &TypeInterner, at: usize) -> FrameType {
		FrameType::new(self.frame, types.list(self.list)[at])
	}

	/// The tuple of the types after the first `skip`, in the same frame: a
	/// lone one's own type.
	pub(super) fn tuple_after(
		self,
		types: &mut TypeInterner,
		skip: usize,
	) -> FrameType {
		let elements = ImplArgs::from_slice(&types.list(self.list)[skip..]);
		FrameType::new(self.frame, types.intern_tuple(&elements))
	}

	/// The list read in `reader`, which is `frame` or nested inside it.
	pub(super) fn in_frame(
		self,
		frames: &GenericFrameArena,
		reader: GenericFrameIdx,
	) -> TypeList {
		debug_assert!(
			frames.encloses(self.frame, reader),
			"a frame's types are read outside it"
		);
		self.list
	}

	/// The list read in the frame it is written in, as
	/// `FrameType::in_own_frame`.
	pub(super) fn in_own_frame(self) -> TypeList {
		self.list
	}

	/// The list in its frame's own terms, as `FrameType::as_written`.
	pub fn as_written(self) -> TypeList {
		self.list
	}
}

/// Replacements for every parameter on `frame`'s chain: `args` is the chain's
/// flat argument list, outer frames first, so `GenericParam { index, .. }` is
/// replaced by `args[index]` (`GenericFrameArena::flat_slot`). The parameters
/// of a frame nested inside `frame` come after the chain's and are untouched,
/// so instantiating an outer frame alone is a partial substitution. The type
/// must be written in `frame` or a frame nested inside it. This borrows an instantiation's arguments
/// without changing the original lexical environment. Replacement types may
/// themselves contain parameters.
#[derive(Clone, Copy)]
pub(super) struct Substitution<'a> {
	pub(super) frames: &'a GenericFrameArena,
	pub(super) frame: GenericFrameIdx,
	pub(super) args: &'a [TypeIndex],
}

/// A generic reference site's target, identified the same way dispatch and
/// every other `decls.rs`-facing lookup is — by index into its own registry
/// array — so `name`/`file_id` can reach straight into `decls.structs[..]`. Constants and enums are also represented for
/// diagnostics, even though they currently have no type parameters.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum GenericFrameOwner {
	Package(PackageId),
	Constant(ConstIdx),
	Enum(EnumIdx),
	Struct(StructIdx),
	Function(FunctionIdx),
	Trait(TraitIdx),
	TypeAlias(AliasIdx),
	/// An impl block's own `<T>` frame — has no written name (see `name`).
	InherentImpl(InherentImplIdx),
	TraitImpl(TraitImplIdx),
}

/// The impl a frame chain is inside of: what `Self` there names.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) enum ImplKind {
	Inherent(InherentImplIdx),
	Trait(TraitImplIdx),
}

impl GenericFrameOwner {
	pub(super) fn noun(self) -> &'static str {
		match self {
			Self::Package(_) => "package",
			Self::Constant(_) => "constant",
			Self::Enum(_) => "enum",
			Self::Struct(_) => "struct",
			Self::Trait(_) => "trait",
			Self::Function(_) => "function",
			Self::TypeAlias(_) => "type alias",
			Self::InherentImpl(_) | Self::TraitImpl(_) => "impl block",
		}
	}

	/// `None` for `Package`/`InherentImpl`/`TraitImpl` — a package or impl
	/// block has no written name to report.
	pub(super) fn name(
		self,
		decls: &Declarations,
	) -> Option<Spanned<SymbolU32>> {
		Some(match self {
			Self::Package(_) => return None,
			Self::Constant(index) => decls.name(index),
			Self::Enum(index) => decls.name(index),
			Self::Struct(struct_index) => decls.name(struct_index),
			Self::Function(func_index) => decls.name(func_index),
			Self::Trait(trait_index) => decls.name(trait_index),
			Self::TypeAlias(type_alias_index) => decls.name(type_alias_index),
			Self::InherentImpl(_) | Self::TraitImpl(_) => return None,
		})
	}

	pub(super) fn file_id(self, decls: &Declarations) -> FileId {
		match self {
			Self::Package(package) => decls
				.namespaces
				.file_id(decls.namespaces.package_scope(package).into()),
			Self::Constant(index) => {
				decls.file_id(decls.constants[usize::from(index)].loc)
			}
			Self::Enum(index) => {
				decls.file_id(decls.enums[usize::from(index)].loc)
			}
			Self::Struct(struct_index) => {
				decls.file_id(decls.structs[usize::from(struct_index)].loc)
			}
			Self::Function(func_index) => {
				decls.file_id(decls.functions[usize::from(func_index)].loc)
			}
			Self::Trait(trait_index) => {
				decls.file_id(decls.traits[usize::from(trait_index)].loc)
			}
			Self::TypeAlias(type_alias_index) => {
				decls.file_id(decls.aliases[usize::from(type_alias_index)].loc)
			}
			Self::InherentImpl(index) => {
				decls.inherent_impls[usize::from(index)].file_id
			}
			Self::TraitImpl(index) => {
				decls.trait_impls[usize::from(index)].file_id
			}
		}
	}
}

/// One frame of the chain of generic-parameter names visible while resolving
/// one item's own signature — composed parent-first, the way lexical scopes
/// are: a trait's synthetic single-entry `Self` frame, or an impl's own
/// `<T>` frame (which every impl has, even an empty one); then the item's
/// own explicit `<T>`. Every frame declares parameters, and nothing else.
///
/// A parameter is a `T` from `<T: Bound>`, or a trait's or typeset's own
/// `Self`, interned as `Type::GenericParam` at its flat position the moment its
/// frame is built. An impl's `Self` is not a parameter: it names the impl's
/// target, found through the impl's frame (`GenericFrameArena::enclosing_impl`).
/// No bounds here: those are a resolved-signature fact (see `signatures.rs`'s
/// own doc comment), not an identity one.
///
/// `parent_count` is how many parameters the frames above this one declare
/// (rustc's `Generics::parent_count`): a parameter's position in its chain's
/// flat argument list is `parent_count + param_index`. A frame's parameters
/// live in the arena's tables: `len` declarations from `params_start`, and
/// from `types_start` its identity arguments, `parent_count + len` of them.
enum GenericFrame {
	Root,
	Item {
		owner: GenericFrameOwner,
		parent: GenericFrameIdx,
		parent_count: u32,
		len: u32,
		params_start: u32,
		types_start: u32,
	},
}

/// Owns every [`GenericFrame`] ever pushed while resolving *any* item's
/// signature — one arena for the whole Phase 2 run, same lifetime and shape
/// as `TypeInterner` (append-only, addressed by a cheap `Copy` id, never
/// invalidated). A signature struct stores the `GenericFrameIdx` of its own frame
/// rather than an owned param list.
///
/// Generalizes `builder::type_compare::GenericEnv` (which answers "what does
/// this abstract variable mean, once an impl's own args are known," for
/// read-only structural comparison after signatures already exist) to also
/// answer "what does this written name refer to" while a signature is
/// being built in the first place; where it was written is recorded in
/// `NameResolutions`, which the frame's position identifies. Being append-only is what
/// makes that persistence safe under reentrancy: `ensure_signature` calling
/// back into itself for some *other* item (a field type naming another
/// struct, say) pushes that item's own frames on top without disturbing —
/// or invalidating the `GenericFrameIdx` of — anything the outer call already
/// holds, the exact same guarantee `TypeInterner::intern` already gives for
/// `TypeIndex`.
pub struct GenericFrameArena {
	frames: Vec<GenericFrame>,
	/// Every frame's own parameters, each frame's a run.
	params: Vec<GenericParamDecl>,
	/// Each frame's identity arguments: the parameters of its whole chain,
	/// outer frames first, so an instantiation of a frame with its own
	/// parameters is a slice of this.
	types: Vec<TypeIndex>,
}

/// One declared generic parameter.
#[derive(Clone, Copy)]
pub struct GenericParamDecl {
	pub name: Spanned<SymbolU32>,
	pub kind: ParamKind,
}

/// What a generic parameter holds: a type, or a constant of a type
/// (`const N: u32`). This is the parameter itself, not an assumption about
/// it: a type parameter's bounds, and a constant's refinements, are clauses
/// in its frame's assumption env. A constant parameter keeps a `GenericParam`
/// slot like a type's, and its argument is a constant in a type
/// (`Type::IntValue`, `Type::ConstRef`, or another constant parameter), as an
/// array's length is.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum ParamKind {
	Type,
	/// `ty` is resolved in the frame right after it is pushed
	/// (`resolve_const_kind`); until then, and when it is reported, `ERROR`.
	Const {
		ty: TypeIndex,
	},
}

impl GenericFrameIdx {
	/// The always-present slot-0 frame — a [`GenericFrame::Root`]. A sentinel
	/// constant on the id type itself, same as `TypeIndex::ERROR`/`UNIT`/…,
	/// rather than on the arena that produces the rest.
	pub const ROOT: GenericFrameIdx = GenericFrameIdx::new(0);
}

impl GenericFrameArena {
	pub(super) fn new() -> Self {
		Self {
			frames: vec![GenericFrame::Root],
			params: Vec::new(),
			types: Vec::new(),
		}
	}

	/// Builds a new frame out of `owner`'s own declared parameters —
	/// the "insert the identities" step, and *only* that: no bounds (a
	/// bound can reference a sibling param, so it can only resolve once the
	/// frame this returns already exists — the caller's job, strictly
	/// afterward) and no duplicate-name checking (a diagnostic concern this
	/// module has no vocabulary for, and just as cheaply done over the
	/// caller's own name list before ever calling this). Covers both a
	/// fresh `<T, U>` list and a single-entry abstract `Self` frame (trait,
	/// typeset); it is the only way a frame is made.
	///
	/// Interns each parameter's own `Type::GenericParam` at its flat position.
	#[inline]
	pub(super) fn push_param_frame(
		&mut self,
		types: &mut TypeInterner,
		owner: GenericFrameOwner,
		parent: GenericFrameIdx,
		params: impl IntoIterator<Item = GenericParamDecl>,
	) -> GenericFrameIdx {
		let frame =
			GenericFrameIdx::new(u32::try_from(self.frames.len()).unwrap());
		let parent_count = self.generic_count(parent);
		let params_start = self.params.len();
		self.params.extend(params);
		let len = self.params.len() - params_start;
		let types_start = self.types.len();
		self.types.extend_from_within(self.identity_range(parent));
		self.types
			.extend(self.params[params_start..].iter().enumerate().map(
				|(at, param)| {
					types.intern(Type::GenericParam {
						index: u32::try_from(parent_count + at).unwrap(),
						name: param.name.inner,
						kind: param.kind,
					})
				},
			));
		self.frames.push(GenericFrame::Item {
			owner,
			parent,
			parent_count: u32::try_from(parent_count).unwrap(),
			len: u32::try_from(len).unwrap(),
			params_start: u32::try_from(params_start).unwrap(),
			types_start: u32::try_from(types_start).unwrap(),
		});
		frame
	}

	/// Every frame that declares parameters of its own.
	pub fn frames(&self) -> impl Iterator<Item = GenericFrameIdx> + '_ {
		(0..self.frames.len())
			.map(|index| GenericFrameIdx::new(index as u32))
			.filter(|&frame| !self.params(frame).is_empty())
	}

	/// `frame`'s own parameters. A declaration without generics has no frame
	/// of its own and stores `ROOT`, which declares none.
	#[inline]
	pub fn params(&self, frame: GenericFrameIdx) -> &[GenericParamDecl] {
		match self.frames[usize::from(frame)] {
			GenericFrame::Item {
				len, params_start, ..
			} => &self.params[params_start as usize..][..len as usize],
			GenericFrame::Root => &[],
		}
	}

	/// The kind of `frame`'s own parameter `index`.
	#[inline]
	pub fn param_kind(&self, frame: GenericFrameIdx, index: u32) -> ParamKind {
		self.params(frame)[index as usize].kind
	}

	/// Gives `frame`'s own constant parameter `index` its declared type, once
	/// it is resolved in the frame, right after the frame is pushed.
	/// The parameter's own type is interned again with it, before any frame
	/// nested inside copies it.
	pub(super) fn resolve_const_kind(
		&mut self,
		types: &mut TypeInterner,
		frame: GenericFrameIdx,
		index: u32,
		ty: TypeIndex,
	) {
		let GenericFrame::Item {
			parent_count,
			params_start,
			types_start,
			..
		} = self.frames[usize::from(frame)]
		else {
			unreachable!("the root frame declares none")
		};
		debug_assert!(
			(usize::from(frame) + 1..self.frames.len()).all(|nested| {
				!self
					.chain(GenericFrameIdx::new(nested as u32))
					.any(|on_chain| on_chain == frame)
			}),
			"a nested frame copied the parameter before its kind was resolved"
		);
		let param = &mut self.params[params_start as usize + index as usize];
		debug_assert!(matches!(param.kind, ParamKind::Const { .. }));
		param.kind = ParamKind::Const { ty };
		let flat = parent_count + index;
		self.types[(types_start + flat) as usize] =
			types.intern(Type::GenericParam {
				index: flat,
				name: param.name.inner,
				kind: param.kind,
			});
	}

	/// The types of `frame`'s own parameters.
	#[inline]
	pub(super) fn param_types(&self, frame: GenericFrameIdx) -> &[TypeIndex] {
		&self.identity_args(frame)[self.parent_count(frame)..]
	}

	/// The arguments that instantiate `frame`'s chain with its own parameters,
	/// each at its flat slot (`flat_slot`).
	#[inline]
	pub fn identity_args(&self, frame: GenericFrameIdx) -> &[TypeIndex] {
		&self.types[self.identity_range(frame)]
	}

	fn identity_range(&self, frame: GenericFrameIdx) -> std::ops::Range<usize> {
		match self.frames[usize::from(frame)] {
			GenericFrame::Item {
				parent_count,
				len,
				types_start,
				..
			} => {
				let start = types_start as usize;
				start..start + (parent_count + len) as usize
			}
			GenericFrame::Root => 0..0,
		}
	}

	#[inline]
	pub fn owner(&self, frame: GenericFrameIdx) -> GenericFrameOwner {
		match &self.frames[usize::from(frame)] {
			GenericFrame::Item { owner, .. } => *owner,
			_ => unreachable!(),
		}
	}

	/// The enclosing lexical frame; Root has no parent.
	pub(super) fn parent(
		&self,
		frame: GenericFrameIdx,
	) -> Option<GenericFrameIdx> {
		match &self.frames[usize::from(frame)] {
			GenericFrame::Root => None,
			GenericFrame::Item { parent, .. } => Some(*parent),
		}
	}

	/// How many parameters the frames above `frame` declare.
	#[inline]
	pub(super) fn parent_count(&self, frame: GenericFrameIdx) -> usize {
		match &self.frames[usize::from(frame)] {
			GenericFrame::Root => 0,
			GenericFrame::Item { parent_count, .. } => *parent_count as usize,
		}
	}

	/// How many arguments instantiating `frame` takes: every parameter on its
	/// chain.
	#[inline]
	pub(super) fn generic_count(&self, frame: GenericFrameIdx) -> usize {
		self.identity_args(frame).len()
	}

	/// Whether `inner` is `outer` or nested inside it.
	pub(super) fn encloses(
		&self,
		outer: GenericFrameIdx,
		inner: GenericFrameIdx,
	) -> bool {
		outer == GenericFrameIdx::ROOT
			|| self.chain(inner).any(|frame| frame == outer)
	}

	/// `frame` and the frames above it, innermost first, without `Root`.
	pub(super) fn chain(
		&self,
		frame: GenericFrameIdx,
	) -> impl Iterator<Item = GenericFrameIdx> + '_ {
		std::iter::successors(Some(frame), |&frame| self.parent(frame))
			.take_while(|&frame| frame != GenericFrameIdx::ROOT)
	}

	/// The slot of `param`, the parameter at `index`, in the flat argument
	/// list of `frame`'s chain, or `None` for a parameter of a frame nested
	/// inside `frame`, which comes after the chain's.
	pub(super) fn flat_slot(
		&self,
		frame: GenericFrameIdx,
		param: TypeIndex,
		index: u32,
	) -> Option<usize> {
		let identity = self.identity_args(frame);
		let slot = index as usize;
		let own = identity.get(slot)?;
		debug_assert_eq!(*own, param, "a parameter is read outside its frame");
		Some(slot)
	}

	/// `frame` if it is owned by `expected`, else `GenericFrameIdx::ROOT`.
	#[inline]
	pub(super) fn own_frame(
		&self,
		frame: GenericFrameIdx,
		expected: GenericFrameOwner,
	) -> GenericFrameIdx {
		if frame != GenericFrameIdx::ROOT && self.owner(frame) == expected {
			frame
		} else {
			GenericFrameIdx::ROOT
		}
	}

	/// The enclosing package frame on `frame`'s chain, if any.
	#[inline]
	pub(super) fn package_frame(
		&self,
		frame: GenericFrameIdx,
	) -> GenericFrameIdx {
		self.chain(frame)
			.find(|&f| matches!(self.owner(f), GenericFrameOwner::Package(_)))
			.unwrap_or(GenericFrameIdx::ROOT)
	}

	/// The flat arguments for a trait's `Self` frame (`[package_args..., self_type]`).
	pub(super) fn trait_args(
		&self,
		trait_frame: GenericFrameIdx,
		self_type: TypeIndex,
	) -> ImplArgs {
		let pkg_frame = self.package_frame(trait_frame);
		let mut args = ImplArgs::from_slice(self.identity_args(pkg_frame));
		args.push(self_type);
		args
	}

	/// The type of the constant parameter at `param_index` in `frame`, if any.
	#[inline]
	pub(super) fn const_param_type_at(
		&self,
		frame: GenericFrameIdx,
		param_index: u32,
	) -> Option<TypeIndex> {
		match self.param_kind(frame, param_index) {
			ParamKind::Const { ty } => Some(ty),
			ParamKind::Type => None,
		}
	}

	/// The impl owning the nearest impl frame on `frame`'s chain, if any.
	pub(super) fn enclosing_impl(
		&self,
		mut frame: GenericFrameIdx,
	) -> Option<ImplKind> {
		while let GenericFrame::Item { owner, parent, .. } =
			&self.frames[usize::from(frame)]
		{
			match *owner {
				GenericFrameOwner::InherentImpl(index) => {
					return Some(ImplKind::Inherent(index));
				}
				GenericFrameOwner::TraitImpl(index) => {
					return Some(ImplKind::Trait(index));
				}
				_ => frame = *parent,
			}
		}
		None
	}

	/// Where `name` is declared, walking from `frame` towards `Root`: the
	/// frame and the parameter's position in it. `None` means no frame in
	/// the chain declares it. Package frames are excluded: package parameters
	/// are resolved through module namespaces so visibility and module scoping
	/// apply.
	pub(super) fn resolve(
		&self,
		frame: GenericFrameIdx,
		name: SymbolU32,
	) -> Option<(GenericFrameIdx, u32)> {
		let mut current = frame;
		loop {
			match &self.frames[usize::from(current)] {
				GenericFrame::Root
				| GenericFrame::Item {
					owner: GenericFrameOwner::Package(_),
					..
				} => return None,
				GenericFrame::Item { parent, .. } => {
					if let Some(index) = self
						.params(current)
						.iter()
						.position(|param| param.name.inner == name)
					{
						return Some((current, u32::try_from(index).unwrap()));
					}
					current = *parent;
				}
			}
		}
	}
}

impl IntrinsicDefs {
	/// `idx`'s real identity as a primitive type, if it has one. `None` for
	/// the common case — an ordinary, non-primitive alias — and `Some` only
	/// for the handful of reserved names (`u8`, `funcref`, ...) that
	/// prescan recognized as one of core's own `#[intrinsic]` type aliases.
	/// Those are bodiless by design, so this pre-interned `TypeIndex` *is*
	/// their identity — nothing else names what they resolve to.
	pub(super) fn identity_of(&self, idx: AliasIdx) -> Option<TypeIndex> {
		[
			(self.u8, TypeIndex::U8),
			(self.i8, TypeIndex::I8),
			(self.u16, TypeIndex::U16),
			(self.i16, TypeIndex::I16),
			(self.u32, TypeIndex::U32),
			(self.i32, TypeIndex::I32),
			(self.u64, TypeIndex::U64),
			(self.i64, TypeIndex::I64),
			(self.f32, TypeIndex::F32),
			(self.f64, TypeIndex::F64),
			(self.funcref, TypeIndex::FUNCREF),
			(self.integer_kind, TypeIndex::CONST_INT),
			(self.float_kind, TypeIndex::CONST_FLOAT),
			(self.char_kind, TypeIndex::CONST_CHAR),
			(self.v128, TypeIndex::V128),
		]
		.into_iter()
		.chain(
			Primitive::ALL.into_iter().map(|lane| {
				(self.vectors[lane as usize], TypeIndex::vector(lane))
			}),
		)
		.find_map(|(slot, ty)| (slot == Some(idx)).then_some(ty))
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::ast::{Keyword, Ownership};
	use crate::diagnostics::{TextOffset, TextSpan};

	#[test]
	fn a_type_has_infer_var_or_error_when_one_is_anywhere_in_it() {
		let mut types = TypeInterner::for_tests();
		let var = types.intern(Type::InferVar(InferVarIdx::new(0)));
		let open = types.intern_tuple(&[var, TypeIndex::U8]);
		let nested = types.intern_tuple(&[open, TypeIndex::U16]);
		let closed = types.intern_tuple(&[TypeIndex::U16, TypeIndex::U8]);
		let broken =
			types.intern_struct(StructIdx::new(0), &[closed, TypeIndex::ERROR]);
		assert!(types.has_infer_var(var));
		assert!(types.has_infer_var(open));
		assert!(types.has_infer_var(nested));
		assert!(!types.has_infer_var(closed));
		assert!(!types.has_infer_var(TypeIndex::UNIT));
		assert!(types.has_error(broken));
		assert!(!types.has_infer_var(broken));
		assert!(!types.has_error(nested));
	}

	/// Literal data's type waits for a memory where it is an expression's
	/// own, or a tuple's element; behind a pointer, or as a nominal type's
	/// argument, it is placed or is no expression's type, so the flag stops.
	#[test]
	fn a_type_has_unplaced_data_only_through_tuples() {
		let mut types = TypeInterner::for_tests();
		let length = types.intern(Type::value(5));
		let array = types.intern(Type::Array {
			of: TypeIndex::U8,
			length,
		});
		let slice = types.intern(Type::Slice { of: TypeIndex::U8 });
		let in_tuple = types.intern_tuple(&[array, TypeIndex::U8]);
		let nested = types.intern_tuple(&[in_tuple, TypeIndex::U16]);
		let memory = types.intern_memory(MemoryIdx::new(0), &[]);
		let pointer = types.intern(Type::Pointer {
			to: array,
			memory,
			ownership: Ownership::Shared,
		});
		let pointers = types.intern_tuple(&[pointer, TypeIndex::U8]);
		let boxed = types.intern_struct(StructIdx::new(0), &[memory, slice]);
		for ty in [array, slice, in_tuple, nested] {
			assert!(types.has_unplaced(ty));
			assert!(types.needs_context(ty));
		}
		for ty in [pointer, pointers, boxed, TypeIndex::U8] {
			assert!(!types.has_unplaced(ty));
			assert!(!types.needs_context(ty));
		}
	}

	/// A parameter is what substitution replaces and a projection is what
	/// normalization reduces; a function type is nominal and has neither of
	/// its own, only what its arguments have.
	#[test]
	fn a_type_has_a_param_or_projection_when_one_is_anywhere_in_it() {
		let mut types = TypeInterner::for_tests();
		let envs = root_frames(&mut types);
		let t = parameter(&envs, GenericFrameIdx::new(1), 0);
		let wrapped = types.intern_struct(StructIdx::new(0), &[t]);
		let projection = |types: &mut TypeInterner, base| {
			types.intern_projection(AliasIdx::new(0), base)
		};
		let abstract_item = projection(&mut types, t);
		let concrete_item = projection(&mut types, TypeIndex::I32);
		let holds_item = types.intern_tuple(&[TypeIndex::U8, concrete_item]);
		let function = types.intern_function(FunctionIdx::new(0), &[t]);
		assert!(types.has_param(t));
		assert!(types.has_param(wrapped));
		assert!(!types.has_projection(wrapped));
		assert!(types.has_param(abstract_item));
		assert!(types.has_projection(abstract_item));
		assert!(!types.has_param(concrete_item));
		assert!(types.has_projection(holds_item));
		assert!(types.has_param(function));
		assert!(!types.has_projection(function));
		let point = types.intern_struct(StructIdx::new(1), &[]);
		let make_point = types.intern_function(FunctionIdx::new(0), &[point]);
		assert!(!types.has_param(make_point));
		assert!(!types.has_projection(make_point));
	}

	/// A root frame, `GenericFrameIdx(1)`, with two parameters, and
	/// `GenericFrameIdx(2)` nested inside it with one of its own.
	fn root_frames(types: &mut TypeInterner) -> GenericFrameArena {
		let mut envs = GenericFrameArena::new();
		let name = Spanned {
			inner: Keyword::SelfPascal.symbol(),
			span: TextSpan::empty_at(TextOffset::ZERO),
		};
		let mut parent = GenericFrameIdx::ROOT;
		for count in [2, 1] {
			parent = envs.push_param_frame(
				types,
				GenericFrameOwner::Function(FunctionIdx::new(0)),
				parent,
				vec![
					GenericParamDecl {
						name,
						kind: ParamKind::Type,
					};
					count
				],
			);
		}
		envs
	}

	fn parameter(
		envs: &GenericFrameArena,
		frame: GenericFrameIdx,
		param_index: usize,
	) -> TypeIndex {
		envs.param_types(frame)[param_index]
	}

	#[test]
	fn substitution_replaces_only_the_targeted_frames_parameters() {
		let mut types = TypeInterner::for_tests();
		let envs = root_frames(&mut types);
		let frame = GenericFrameIdx::new(1);
		let t = parameter(&envs, frame, 0);
		let u = parameter(&envs, frame, 1);
		let other = parameter(&envs, GenericFrameIdx::new(2), 0);
		let original = types.intern_tuple(&[t, u, other]);
		let expected =
			types.intern_tuple(&[TypeIndex::I32, TypeIndex::BOOL, other]);
		let count = types.entries.len();

		let actual = types.substitute(
			original,
			Substitution {
				frames: &envs,
				frame,
				args: &[TypeIndex::I32, TypeIndex::BOOL],
			},
		);

		assert_eq!(actual, expected);
		assert_eq!(types.entries.len(), count, "reuse the interned result");
		assert_eq!(
			original,
			types.intern_tuple(&[t, u, other]),
			"the generic template must remain unchanged"
		);
	}

	/// A function containing every compound type shape. Both the element
	/// and memory are parameters, including beneath chained projections.
	fn nested_signature(
		types: &mut TypeInterner,
		element: TypeIndex,
		memory: TypeIndex,
	) -> TypeIndex {
		let wrapper = types.intern_struct(StructIdx::new(0), &[element]);
		let item = types.intern_projection(AliasIdx::new(0), wrapper);
		let next = types.intern_projection(AliasIdx::new(1), item);
		let pointer = types.intern(Type::Pointer {
			to: next,
			memory,
			ownership: Ownership::Shared,
		});
		let seven = types.intern(Type::value(7));
		let array = types.intern(Type::Array {
			of: pointer,
			length: seven,
		});
		let array = types.intern(Type::Pointer {
			to: array,
			memory,
			ownership: Ownership::Exclusive,
		});
		let slice = types.intern(Type::Slice { of: element });
		let slice = types.intern(Type::Pointer {
			to: slice,
			memory,
			ownership: Ownership::Shared,
		});
		let function_item =
			types.intern_function(FunctionIdx::new(0), &[element, memory]);
		let tuple = types.intern_tuple(&[array, slice, function_item]);
		types.intern(Type::TypedFuncref {
			param: tuple,
			result: next,
		})
	}

	#[test]
	fn substitution_traverses_nested_types_without_normalizing_projections() {
		let mut types = TypeInterner::for_tests();
		let envs = root_frames(&mut types);
		let frame = GenericFrameIdx::new(1);
		let t = parameter(&envs, frame, 0);
		let m = parameter(&envs, frame, 1);
		let memory = types.intern_memory(MemoryIdx::new(0), &[]);
		let original = nested_signature(&mut types, t, m);

		let actual = types.substitute(
			original,
			Substitution {
				frames: &envs,
				frame,
				args: &[TypeIndex::I32, memory],
			},
		);
		let expected = nested_signature(&mut types, TypeIndex::I32, memory);
		assert_eq!(actual, expected);
		assert_ne!(actual, original);
		assert_eq!(nested_signature(&mut types, t, m), original);
	}

	#[test]
	fn unchanged_substitution_preserves_indices_without_growing_the_interner() {
		let mut types = TypeInterner::for_tests();
		let envs = root_frames(&mut types);
		let frame = GenericFrameIdx::new(1);
		let t = parameter(&envs, frame, 0);
		let m = parameter(&envs, frame, 1);
		let original = nested_signature(&mut types, t, m);
		let count = types.entries.len();

		assert_eq!(
			types.substitute(
				original,
				Substitution {
					frames: &envs,
					frame: GenericFrameIdx::ROOT,
					args: &[]
				},
			),
			original
		);
		assert_eq!(
			types.substitute(
				original,
				Substitution {
					frames: &envs,
					frame,
					args: &[t, m]
				}
			),
			original
		);
		assert_eq!(types.entries.len(), count);
	}

	#[test]
	fn substitution_preserves_unchanged_list_elements_around_late_changes() {
		let mut types = TypeInterner::for_tests();
		let envs = root_frames(&mut types);
		let frame = GenericFrameIdx::new(1);
		let t = parameter(&envs, frame, 0);
		let u = parameter(&envs, frame, 1);
		let substitution = Substitution {
			frames: &envs,
			frame,
			args: &[TypeIndex::I32, TypeIndex::U8],
		};
		let cases = [
			(
				[TypeIndex::BOOL, TypeIndex::CHAR, t],
				[TypeIndex::BOOL, TypeIndex::CHAR, TypeIndex::I32],
			),
			(
				[TypeIndex::BOOL, t, TypeIndex::CHAR],
				[TypeIndex::BOOL, TypeIndex::I32, TypeIndex::CHAR],
			),
			(
				[t, TypeIndex::BOOL, u],
				[TypeIndex::I32, TypeIndex::BOOL, TypeIndex::U8],
			),
		];
		for (original, expected) in cases {
			let original = types.intern_tuple(&original);
			let actual = types.substitute(original, substitution);
			assert_eq!(actual, types.intern_tuple(&expected));
		}
	}

	#[test]
	fn substitution_handles_independent_function_parameter_and_result_changes()
	{
		let mut types = TypeInterner::for_tests();
		let envs = root_frames(&mut types);
		let frame = GenericFrameIdx::new(1);
		let t = parameter(&envs, frame, 0);
		let substitution = Substitution {
			frames: &envs,
			frame,
			args: &[TypeIndex::I32],
		};
		let cases = [
			(
				Type::TypedFuncref {
					param: TypeIndex::BOOL,
					result: t,
				},
				Type::TypedFuncref {
					param: TypeIndex::BOOL,
					result: TypeIndex::I32,
				},
			),
			(
				Type::TypedFuncref {
					param: t,
					result: TypeIndex::CHAR,
				},
				Type::TypedFuncref {
					param: TypeIndex::I32,
					result: TypeIndex::CHAR,
				},
			),
			(
				Type::TypedFuncref {
					param: TypeIndex::UNIT,
					result: t,
				},
				Type::TypedFuncref {
					param: TypeIndex::UNIT,
					result: TypeIndex::I32,
				},
			),
		];
		for (original, expected) in cases {
			let original = types.intern(original);
			let actual = types.substitute(original, substitution);
			assert_eq!(types.resolve(actual), &expected);
		}
	}

	#[test]
	fn substitution_inserts_replacements_without_substituting_them_again() {
		let mut types = TypeInterner::for_tests();
		let envs = root_frames(&mut types);
		let frame = GenericFrameIdx::new(1);
		let t = parameter(&envs, frame, 0);
		let u = parameter(&envs, frame, 1);
		let original = types.intern_tuple(&[t, u]);
		let replacement = types.intern_tuple(&[t, t]);
		let expected = types.intern_tuple(&[u, replacement]);

		assert_eq!(
			types.substitute(
				original,
				Substitution {
					frames: &envs,
					frame,
					args: &[u, replacement]
				}
			),
			expected,
			"T -> U and U -> (T, T) are simultaneous replacements"
		);
	}

	#[test]
	fn substitution_preserves_a_projection_with_an_error_receiver() {
		let mut types = TypeInterner::for_tests();
		let envs = root_frames(&mut types);
		let frame = GenericFrameIdx::new(1);
		let subject = parameter(&envs, frame, 0);
		let projection = types.intern_projection(AliasIdx::new(0), subject);
		let result = types.substitute(
			projection,
			Substitution {
				frames: &envs,
				frame,
				args: &[TypeIndex::ERROR],
			},
		);
		assert_eq!(
			types.projection(result),
			Some(Projection {
				declaration: AliasIdx::new(0),
				base: TypeIndex::ERROR,
			})
		);
	}

	#[test]
	fn unit_is_the_empty_tuple() {
		let mut types = TypeInterner::for_tests();
		let unit = types.intern_tuple(&[]);
		assert_eq!(unit, TypeIndex::UNIT);
	}

	#[test]
	fn substitution_preserves_leaf_types() {
		let mut types = TypeInterner::for_tests();
		let envs = root_frames(&mut types);
		let leaves = [
			Type::Error,
			Type::Never,
			Type::ConstInt,
			Type::ConstFloat,
			Type::U8,
			Type::I8,
			Type::U16,
			Type::I16,
			Type::U32,
			Type::I32,
			Type::U64,
			Type::I64,
			Type::F32,
			Type::F64,
			Type::Funcref,
			Type::Enum {
				enum_index: EnumIdx::new(0),
				type_args: TypeList::EMPTY,
			},
			Type::Memory {
				memory_index: MemoryIdx::new(0),
				type_args: TypeList::EMPTY,
			},
			Type::Global {
				global_index: GlobalIdx::new(0),
				type_args: TypeList::EMPTY,
			},
			Type::Struct {
				struct_index: StructIdx::new(0),
				type_args: TypeList::EMPTY,
			},
			Type::Function {
				func_index: FunctionIdx::new(0),
				type_args: TypeList::EMPTY,
			},
		];
		for leaf in leaves {
			let ty = types.intern(leaf);
			let count = types.entries.len();
			assert_eq!(
				types.substitute(
					ty,
					Substitution {
						frames: &envs,
						frame: GenericFrameIdx::new(1),
						args: &[]
					}
				),
				ty
			);
			assert_eq!(types.entries.len(), count);
		}
	}

	/// The enum, memory and global constructors are nominal and now carry the
	/// captured package arguments: equal arguments intern once, different ones
	/// distinguish applications, and substitution rewrites the arguments
	/// without touching the constructor.
	#[test]
	fn enum_memory_and_global_carry_and_substitute_arguments() {
		let mut types = TypeInterner::for_tests();
		let envs = root_frames(&mut types);
		let frame = GenericFrameIdx::new(1);
		let t = parameter(&envs, frame, 0);
		let u = parameter(&envs, frame, 1);

		let enum_ = types.intern_enum(EnumIdx::new(0), &[t]);
		assert_eq!(
			enum_,
			types.intern_enum(EnumIdx::new(0), &[t]),
			"equal arguments intern once"
		);
		assert_ne!(
			enum_,
			types.intern_enum(EnumIdx::new(0), &[u]),
			"arguments distinguish applications"
		);

		let memory = types.intern_memory(MemoryIdx::new(0), &[t]);
		let global = types.intern_global(GlobalIdx::new(0), &[t]);
		let substitution = Substitution {
			frames: &envs,
			frame,
			args: &[TypeIndex::I32, TypeIndex::U8],
		};
		assert_eq!(
			types.substitute(enum_, substitution),
			types.intern_enum(EnumIdx::new(0), &[TypeIndex::I32])
		);
		assert_eq!(
			types.substitute(memory, substitution),
			types.intern_memory(MemoryIdx::new(0), &[TypeIndex::I32])
		);
		assert_eq!(
			types.substitute(global, substitution),
			types.intern_global(GlobalIdx::new(0), &[TypeIndex::I32])
		);
	}

	#[test]
	fn substitution_keeps_error_and_inference_arguments_as_supplied() {
		let mut types = TypeInterner::for_tests();
		let envs = root_frames(&mut types);
		let frame = GenericFrameIdx::new(1);
		let t = parameter(&envs, frame, 0);
		let var = types.intern(Type::InferVar(InferVarIdx::new(0)));
		for replacement in [TypeIndex::ERROR, var] {
			assert_eq!(
				types.substitute(
					t,
					Substitution {
						frames: &envs,
						frame,
						args: &[replacement]
					}
				),
				replacement
			);
		}
	}

	#[test]
	#[should_panic(
		expected = "substitution is missing an argument for its parameter chain"
	)]
	fn substitution_rejects_missing_arguments_for_the_targeted_frame() {
		let mut types = TypeInterner::for_tests();
		let envs = root_frames(&mut types);
		let frame = GenericFrameIdx::new(1);
		let u = parameter(&envs, frame, 1);
		types.substitute(
			u,
			Substitution {
				frames: &envs,
				frame,
				args: &[TypeIndex::I32],
			},
		);
	}

	/// Equal lists share one handle, so a list held on its own, as a trait
	/// clause holds its trait's arguments, compares by its contents.
	#[test]
	fn equal_lists_share_one_handle() {
		let mut types = TypeInterner::for_tests();
		let first = types.push_list(&[TypeIndex::U8, TypeIndex::U32]);
		let second = types.push_list(&[TypeIndex::U8, TypeIndex::U32]);
		let swapped = types.push_list(&[TypeIndex::U32, TypeIndex::U8]);
		assert_eq!(first, second);
		assert_ne!(first, swapped);
	}
}
