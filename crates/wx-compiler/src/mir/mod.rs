//! Backend form of a checked program: monomorphic functions over Wasm-shaped
//! values, each function's expressions stored as an arena (`body.rs`,
//! `notes/mir-arena.md`).

use smallvec::SmallVec;
use string_interner::symbol::SymbolU32;

use crate::index::index_newtype;

pub mod body;
pub mod references;
mod signatures;

pub use body::{
	BinaryOp, Body, Case, CaseList, CompareOp, ConvertOp, ExprId, ExprKind,
	ExprList, LabelId, LaneRead, LoadAccess, Shape, SimdBinaryOp, SimdUnaryOp,
	StoreAccess, TargetList, UnaryOp,
};
pub use signatures::Signatures;

index_newtype!(
	/// Backend identity of one MIR function *instance*: its index in
	/// [`MIR::functions`] and [`MIR::function_flags`].
	///
	/// This is neither a source `FunctionIdx` nor a Wasm function index. A
	/// monomorphized generic gets its own `FunctionId`, and codegen assigns
	/// Wasm indices from scratch (imports first). Lowering owns the mapping
	/// from source identity to this ID.
	FunctionId
);
index_newtype!(
	/// Backend identity of one MIR global instance, independent of its source
	/// `GlobalIdx` and of its Wasm global index.
	GlobalId
);
index_newtype!(
	/// Backend identity of one linear memory. Pointers are typed by the memory
	/// they address, so this distinguishes a `u32` address in memory A from
	/// the same bits in memory B.
	MemoryId
);
index_newtype!(
	/// Index into [`MIR::static_data`].
	StaticEntryId
);
index_newtype!(
	/// Flat, function-wide index into `Function::locals`, distinct from
	/// `tir::LocalIndex` (which is per-scope).
	LocalIndex
);
index_newtype!(
	/// Index into [`MIR::codes`].
	CodeId
);
index_newtype!(
	/// Index into [`MIR::imports`].
	ImportIdx
);
index_newtype!(
	/// Index into [`MIR::signatures`]: a function's signature, a
	/// multi-result type, or a loop's.
	SignatureIndex
);

impl SignatureIndex {
	/// `[] -> []`, every table's first entry: the type of a loop without
	/// parameters.
	pub const EMPTY: Self = Self::new(0);
}

/// One Wasm scalar value type — what a MIR local holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub enum ScalarType {
	I32,
	I64,
	F32,
	F64,
	V128,
}

impl ScalarType {
	pub fn is_float(self) -> bool {
		matches!(self, Self::F32 | Self::F64)
	}

	pub fn is_integer(self) -> bool {
		matches!(self, Self::I32 | Self::I64)
	}

	#[inline]
	pub const fn as_value_type(self) -> ValueType {
		match self {
			Self::I32 => ValueType::I32,
			Self::I64 => ValueType::I64,
			Self::F32 => ValueType::F32,
			Self::F64 => ValueType::F64,
			Self::V128 => ValueType::V128,
		}
	}
}

impl From<ScalarType> for ValueType {
	#[inline]
	fn from(scalar: ScalarType) -> Self {
		scalar.as_value_type()
	}
}

impl TryFrom<ValueType> for ScalarType {
	type Error = ();

	#[inline]
	fn try_from(ty: ValueType) -> Result<Self, ()> {
		Ok(match ty {
			ValueType::I32 => Self::I32,
			ValueType::I64 => Self::I64,
			ValueType::F32 => Self::F32,
			ValueType::F64 => Self::F64,
			ValueType::V128 => Self::V128,
			_ => return Err(()),
		})
	}
}

// `Debug` is gated on `debug_assertions` as well as `test`, so that panics in
// a debug build can name the offending type and a release test build can
// still `assert_eq!` on it. It must *not* also appear in the `test` derive
// below: two `derive(Debug)` would be conflicting impls.
/// A value's type, Wasm's: what a source type meant (signedness, width in
/// memory, `Bool`, an address) is each operation's, chosen by lowering
/// (`notes/mir-pipeline.md`, "MIR's vocabulary").
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum ValueType {
	I32,
	I64,
	F32,
	F64,
	/// 128 bits, which each SIMD operation reads in its own `Shape`.
	V128,
	Unit,
	Never,
	/// Several scalars as one value: the results of a signature with no
	/// parameters, two or more of them.
	Aggregate {
		signature: SignatureIndex,
	},
}

impl ValueType {
	/// One Wasm value.
	pub fn is_scalar(self) -> bool {
		matches!(
			self,
			Self::I32 | Self::I64 | Self::F32 | Self::F64 | Self::V128
		)
	}

	pub fn is_integer(self) -> bool {
		matches!(self, Self::I32 | Self::I64)
	}

	pub fn is_float(self) -> bool {
		matches!(self, Self::F32 | Self::F64)
	}
}

/// A memory's index type, lowered from TIR's `TypeIndex::U32`/`U64` (see
/// `tir::Memory::kind`) once and for all here — MIR and codegen branch on
/// this constantly (instruction selection, pointer size), so it's kept as
/// an exhaustively-matchable enum instead of repeated `TypeIndex` equality
/// checks. TIR itself never needs the distinction as its own enum: it only
/// validates the `Size` binding is one of the two and passes the
/// `TypeIndex` straight through.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum MemoryKind {
	Memory32,
	Memory64,
}

impl MemoryKind {
	/// The type of an address into such a memory.
	#[inline]
	pub fn address_type(self) -> ValueType {
		match self {
			MemoryKind::Memory32 => ValueType::I32,
			MemoryKind::Memory64 => ValueType::I64,
		}
	}

	#[inline]
	pub fn pointer_size(self) -> u32 {
		match self {
			MemoryKind::Memory32 => 4,
			MemoryKind::Memory64 => 8,
		}
	}
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct MemoryInfo {
	pub id: MemoryId,
	pub kind: MemoryKind,
	/// Counts of 64 KiB pages, as `#[memory_limits]` writes them (checked);
	/// `None` for a bound left out, and both for an imported memory.
	/// Codegen raises the minimum to the pages the static data takes.
	pub min_pages: Option<u64>,
	pub max_pages: Option<u64>,
	/// An imported memory has nothing a defined one lacks: its kind and
	/// limits are both.
	pub origin: Origin<()>,
}

/// Read-only bytes placed in a memory's data segment: a literal's, or data
/// a constant or a global points into. Stored as flat slices inside
/// [`StaticData`]; codegen lays out the entries something reaches and gives
/// each its address.
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct StaticEntry {
	pub align: u32,
	/// The memory whose data segment this entry is placed in.
	pub memory: MemoryId,
	bytes_start: u32,
	bytes_len: u32,
	relocs_start: u32,
	relocs_len: u32,
}

/// Every static data entry's bytes and relocations, packed into two contiguous
/// buffers so each entry needs no heap allocation of its own.
#[derive(Default)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct StaticData {
	entries: Vec<StaticEntry>,
	bytes: Vec<u8>,
	relocations: Vec<Relocation>,
}

impl StaticData {
	pub fn len(&self) -> usize {
		self.entries.len()
	}

	pub fn is_empty(&self) -> bool {
		self.entries.is_empty()
	}

	pub fn entry(&self, id: StaticEntryId) -> StaticEntry {
		self.entries[usize::from(id)]
	}

	pub fn entry_mut(&mut self, id: StaticEntryId) -> &mut StaticEntry {
		&mut self.entries[usize::from(id)]
	}

	pub fn bytes(&self, id: StaticEntryId) -> &[u8] {
		let entry = self.entries[usize::from(id)];
		let start = entry.bytes_start as usize;
		&self.bytes[start..start + entry.bytes_len as usize]
	}

	pub fn relocations(&self, id: StaticEntryId) -> &[Relocation] {
		let entry = self.entries[usize::from(id)];
		let start = entry.relocs_start as usize;
		&self.relocations[start..start + entry.relocs_len as usize]
	}

	pub fn relocations_mut(&mut self, id: StaticEntryId) -> &mut [Relocation] {
		let entry = self.entries[usize::from(id)];
		let start = entry.relocs_start as usize;
		&mut self.relocations[start..start + entry.relocs_len as usize]
	}

	pub fn push(
		&mut self,
		memory: MemoryId,
		align: u32,
		bytes: impl IntoIterator<Item = u8>,
		relocations: impl IntoIterator<Item = Relocation>,
	) -> StaticEntryId {
		let id = StaticEntryId::new(u32::try_from(self.entries.len()).unwrap());
		let bytes_start = u32::try_from(self.bytes.len()).unwrap();
		self.bytes.extend(bytes);
		let bytes_len = u32::try_from(self.bytes.len()).unwrap() - bytes_start;
		let relocs_start = u32::try_from(self.relocations.len()).unwrap();
		self.relocations.extend(relocations);
		let relocs_len =
			u32::try_from(self.relocations.len()).unwrap() - relocs_start;
		self.entries.push(StaticEntry {
			align,
			memory,
			bytes_start,
			bytes_len,
			relocs_start,
			relocs_len,
		});
		id
	}
}

/// An address inside a static entry's bytes. The bytes at `offset`, as
/// wide as the addresses of the memory `target` is in, hold an offset from
/// it; codegen adds `target`'s address to them.
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Relocation {
	pub offset: u32,
	pub target: AddressTarget,
}

/// What an address codegen resolves points at.
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum AddressTarget {
	/// A static entry, in its memory.
	Entry(StaticEntryId),
	/// The address right after a memory's static data (`Memory::DATA_END`).
	DataEnd(MemoryId),
}

/// A checked program lowered to backend form.
///
/// Identity is backend-local: [`FunctionId`], [`GlobalId`] and [`MemoryId`] are
/// assigned by lowering and are neither source indices nor Wasm indices. The
/// maps from checked source identity (`FunctionIdx`, `GlobalIdx`, …) to these
/// IDs, and the monomorphization worklist that mints them, belong to the
/// lowerer — MIR only ever stores the result. Codegen re-derives Wasm indices
/// from these IDs, imports first.
pub struct MIR {
	/// Indexed by [`FunctionId`].
	pub functions: Vec<Function>,
	/// Bodies of defined functions, indexed by [`CodeId`]. Kept out of
	/// [`Function`] so imported functions do not carry empty body headers.
	pub codes: Vec<Code>,
	/// What callers and the backend may do with each function, beside its
	/// body; indexed by [`FunctionId`], as `functions` is.
	pub function_flags: Vec<FunctionFlags>,
	/// Every function's signature and every multi-result type.
	pub signatures: Signatures,
	pub globals: Vec<Global>,
	pub exports: Vec<Export>,
	/// What the host provides, one entry per imported item; indexed by
	/// [`ImportIdx`].
	pub imports: Vec<Import>,
	pub memories: Vec<MemoryInfo>,
	pub static_data: StaticData,
	/// The synthetic start function that assigns all user-defined globals at
	/// module instantiation time, if any globals are declared.
	pub start_function: Option<FunctionId>,
}

/// Attributes of a function that its callers and the backend read, a byte
/// per function in [`MIR::function_flags`].
#[derive(Clone, Copy, PartialEq, Eq, Default)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct FunctionFlags(u8);

impl FunctionFlags {
	/// `#[inline]`: callers take its body in place of a call.
	pub const INLINE: Self = Self(1 << 0);

	pub const fn empty() -> Self {
		Self(0)
	}

	pub const fn contains(self, other: Self) -> bool {
		self.0 & other.0 == other.0
	}

	pub fn insert(&mut self, other: Self) {
		self.0 |= other.0;
	}
}

/// A module-level item an import or an export names.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum Item {
	Function(FunctionId),
	Global(GlobalId),
	Memory(MemoryId),
}

/// One item the host provides, under `module`.`name`.
///
/// Wasm does not require import names to be unique, and neither does MIR:
/// two imports may share both names, and even their external type. Each is
/// its own item here; codegen gives entries with the same names and external
/// type one Wasm import.
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct Import {
	pub module: SymbolU32,
	pub name: SymbolU32,
	/// The item this entry provides, whose `origin` is `Imported` of this
	/// entry.
	pub item: Item,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct Export {
	pub name: SymbolU32,
	pub item: Item,
}

/// Whether an item is provided by the host or defined by the module, and what
/// a definition has that an import does not.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub enum Origin<D> {
	/// Its entry in [`MIR::imports`], which names the item back.
	Imported(ImportIdx),
	Defined(D),
}

impl<D> Origin<D> {
	pub fn import(&self) -> Option<ImportIdx> {
		match self {
			Self::Imported(import) => Some(*import),
			Self::Defined(_) => None,
		}
	}

	pub fn defined(&self) -> Option<&D> {
		match self {
			Self::Defined(definition) => Some(definition),
			Self::Imported(_) => None,
		}
	}
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
#[derive(Clone, Copy)]
pub enum Mutability {
	Mutable,
	Immutable,
}

#[derive(Clone, Copy)]
pub struct Function {
	/// Its parameters' and results' scalars.
	pub signature: SignatureIndex,
	pub origin: Origin<CodeId>,
}

impl Function {
	/// Whether the module defines this function (as opposed to importing it).
	pub fn is_defined(&self) -> bool {
		self.origin.defined().is_some()
	}

	/// The function's code slot in [`MIR::codes`], if the module defines it.
	pub fn code_id(&self) -> Option<CodeId> {
		self.origin.defined().copied()
	}
}

/// What a defined function has that an imported one does not.
#[derive(Clone)]
pub struct Code {
	/// Every local the function owns, in one flat, function-wide space, its
	/// parameters first; temporaries are appended like any other local.
	pub locals: SmallVec<[ScalarType; 16]>,
	/// How many labels the body uses; every [`LabelId`] is below it.
	pub label_count: u32,
	pub body: Body,
	pub root: ExprId,
}

impl Code {
	/// The static data entries (`MIR::static_entries`) the body points at.
	pub fn static_data(&self) -> impl Iterator<Item = StaticEntryId> + '_ {
		self.body.kinds().iter().filter_map(|kind| match *kind {
			ExprKind::StaticPointer { entry, .. } => Some(entry),
			_ => None,
		})
	}

	/// The functions the body calls directly, once per call.
	pub fn callees(&self) -> impl Iterator<Item = FunctionId> + '_ {
		self.body.kinds().iter().filter_map(|kind| match *kind {
			ExprKind::Call { function, .. } => Some(function),
			_ => None,
		})
	}
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
#[derive(Clone, Copy)]
pub enum ConstInit {
	Int(i64),
	Float(f64),
	/// The address `offset` bytes into a static entry.
	Static {
		entry: StaticEntryId,
		offset: u32,
	},
	/// The address right after a memory's static data.
	DataEnd {
		memory: MemoryId,
	},
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct Global {
	pub id: GlobalId,
	pub ty: ValueType,
	pub mutability: Mutability,
	/// A defined global's init expression. Mutable globals use zero here and
	/// are assigned at runtime by the start function. Immutable globals carry
	/// their literal value directly.
	pub origin: Origin<ConstInit>,
}

impl MIR {
	pub fn function(&self, id: FunctionId) -> &Function {
		&self.functions[usize::from(id)]
	}

	/// `id`'s code, if the module defines it.
	pub fn code_opt(&self, id: FunctionId) -> Option<&Code> {
		self.function(id)
			.code_id()
			.map(|code| &self.codes[usize::from(code)])
	}

	/// `id`'s code. Panics on an imported function: only a pass that already
	/// knows it reads a definition asks this way.
	pub fn code(&self, id: FunctionId) -> &Code {
		self.code_opt(id).expect("an imported function has no code")
	}

	/// `id`'s code mutably, if the module defines it.
	pub fn code_mut(&mut self, id: FunctionId) -> Option<&mut Code> {
		let code = self.function(id).code_id()?;
		Some(&mut self.codes[usize::from(code)])
	}

	/// Append `code` to [`Self::codes`] and return its [`CodeId`].
	pub fn push_code(&mut self, code: Code) -> CodeId {
		let id = CodeId::new(u32::try_from(self.codes.len()).unwrap());
		self.codes.push(code);
		id
	}

	pub fn global(&self, id: GlobalId) -> &Global {
		let global = &self.globals[usize::from(id)];
		debug_assert!(global.id == id, "a global's id is its index");
		global
	}

	pub fn memory(&self, id: MemoryId) -> &MemoryInfo {
		let memory = &self.memories[usize::from(id)];
		debug_assert!(memory.id == id, "a memory's id is its index");
		memory
	}

	/// The import entry providing `item`, if the host provides it.
	pub fn import_of(&self, item: Item) -> Option<ImportIdx> {
		match item {
			Item::Function(id) => self.function(id).origin.import(),
			Item::Global(id) => self.global(id).origin.import(),
			Item::Memory(id) => self.memory(id).origin.import(),
		}
	}

	/// Check that the import table and the items agree: every entry's item
	/// is `Imported` of that entry, and every `Imported` item's entry names
	/// it. Returns the first entry that does not.
	pub fn verify_imports(&self) -> Result<(), ImportIdx> {
		for (index, import) in self.imports.iter().enumerate() {
			let index = ImportIdx::new(index as u32);
			if self.import_of(import.item) != Some(index) {
				return Err(index);
			}
		}
		let items = (self
			.functions_with_ids()
			.map(|(id, _)| Item::Function(id)))
		.chain(self.globals.iter().map(|global| Item::Global(global.id)))
		.chain(self.memories.iter().map(|memory| Item::Memory(memory.id)));
		for item in items {
			if let Some(import) = self.import_of(item)
				&& self
					.imports
					.get(usize::from(import))
					.is_none_or(|entry| entry.item != item)
			{
				return Err(import);
			}
		}
		Ok(())
	}

	pub fn flags(&self, id: FunctionId) -> FunctionFlags {
		self.function_flags[usize::from(id)]
	}

	/// The functions with their ids, in id order.
	pub fn functions_with_ids(
		&self,
	) -> impl Iterator<Item = (FunctionId, &Function)> {
		self.functions
			.iter()
			.enumerate()
			.map(|(index, function)| (FunctionId::new(index as u32), function))
	}
}
