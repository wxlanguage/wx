use std::collections::HashMap;

use string_interner::symbol::SymbolU32;

use leb128fmt;

use crate::wasm::{self, ScalarType};

#[cfg(test)]
mod checks;
mod linearize;
use crate::mir::references::Reference;
use crate::opt::Reachability;
use crate::{ast, mir};
pub use linearize::uses_br_table;

#[derive(Debug, Clone, Copy, serde::Serialize)]
pub struct FuncIndex(pub u32);

#[derive(Debug, Clone, Copy, serde::Serialize)]
pub struct GlobalIndex(pub u32);

#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct FunctionSignature {
	pub param_count: usize,
	pub param_results: Box<[ScalarType]>,
}

impl FunctionSignature {
	pub fn params(&self) -> &[ScalarType] {
		self.param_results.get(..self.param_count).unwrap_or(&[])
	}

	pub fn results(&self) -> &[ScalarType] {
		self.param_results.get(self.param_count..).unwrap_or(&[])
	}
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct TypeSection {
	signatures: Box<[FunctionSignature]>,
}

#[derive(
	Debug,
	Clone,
	Copy,
	PartialEq,
	PartialOrd,
	Eq,
	Ord,
	Hash,
	serde::Serialize
)]
pub struct SignatureIndex(pub u32);

#[derive(Debug, Clone, Copy, serde::Serialize)]
pub struct TableIndex(pub u32);

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct FunctionSection {
	types: Box<[SignatureIndex]>,
}

#[derive(Debug, Clone, serde::Serialize)]
pub enum ExportItem {
	Function {
		name: String,
		func_index: FuncIndex,
	},
	Global {
		name: String,
		global_index: GlobalIndex,
	},
	// Table,
	Memory {
		name: String,
		memory_index: u32,
	},
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct ExportSection {
	items: Box<[ExportItem]>,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct FunctionBody {
	locals: Box<[wasm::Local]>,
	expressions: Box<[u8]>,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct CodeSection {
	functions: Box<[FunctionBody]>,
}

#[derive(Debug, Clone, Copy, serde::Serialize)]
pub enum RefType {
	FuncRef,
	ExternRef,
}

#[derive(Debug, Clone, serde::Serialize)]
pub enum ResizableLimits {
	Initial(u32),
	InitialAndMax { initial: u32, maximum: u32 },
}

#[derive(Debug, Clone, serde::Serialize)]
pub struct TableType {
	ty: RefType,
	limits: ResizableLimits,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct TableSection {
	tables: Box<[TableType]>,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct ElementSegment {
	table_index: TableIndex,
	offset: u32,
	indices: Box<[FuncIndex]>,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct ElementSection {
	segments: Box<[ElementSegment]>,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct GlobalSection {
	globals: Box<[Global]>,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Mutability {
	Immutable,
	Mutable,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
struct Global {
	ty: ScalarType,
	mutability: Mutability,
	/// Only the four `*Const` variants of `wasm::Instruction` are valid WASM
	/// global init expressions; anything else is a construction bug upstream.
	value: wasm::Instruction,
}

#[derive(Clone, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub enum ImportDesc {
	Function {
		signature_index: SignatureIndex,
	},
	Global {
		ty: ScalarType,
		mutability: Mutability,
	},
	Memory {
		memory: Memory,
	},
}

#[derive(Clone)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct Import {
	pub module: String,
	pub name: String,
	pub desc: ImportDesc,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct ImportSection {
	imports: Box<[Import]>,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
struct StartSection {
	func_index: u32,
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct WasmModule {
	types: TypeSection,
	imports: ImportSection,
	functions: FunctionSection,
	tables: TableSection,
	memory: MemorySection,
	globals: GlobalSection,
	exports: ExportSection,
	start: Option<StartSection>,
	elements: ElementSection,
	code: CodeSection,
	data: DataSection,
}

struct MemoryEntry {
	wasm_index: u32,
	kind: mir::MemoryKind,
}

/// The static data codegen lays out: each memory's segment bytes, each live
/// entry's address in its memory, and where each memory's data ends.
struct StaticLayout {
	segments: HashMap<mir::MemoryId, Vec<u8>>,
	addresses: HashMap<mir::StaticEntryId, u32>,
}

/// How `Memory::DATA_END` is aligned: past the static data, at an address
/// any value's alignment divides, so an allocator can start there.
const DATA_END_ALIGN: u32 = 16;

impl StaticLayout {
	/// The address right after `memory`'s static data (`Memory::DATA_END`).
	fn data_end(&self, memory: mir::MemoryId) -> u32 {
		let size = self.segments.get(&memory).map_or(0, Vec::len);
		u32::try_from(size)
			.unwrap()
			.next_multiple_of(DATA_END_ALIGN)
	}

	fn address(&self, target: mir::AddressTarget) -> u32 {
		match target {
			mir::AddressTarget::Entry(entry) => self.addresses[&entry],
			mir::AddressTarget::DataEnd(memory) => self.data_end(memory),
		}
	}
}

/// The memory an address into `target` belongs to.
fn target_memory(mir: &mir::MIR, target: mir::AddressTarget) -> mir::MemoryId {
	match target {
		mir::AddressTarget::Entry(entry) => {
			mir.static_entries[usize::from(entry)].memory
		}
		mir::AddressTarget::DataEnd(memory) => memory,
	}
}

/// Place selected entries by decreasing alignment, then ID for deterministic
/// output. Patch relocations only after every selected address is known.
fn lay_out_static_data(
	mir: &mir::MIR,
	mut order: Vec<mir::StaticEntryId>,
) -> StaticLayout {
	order.sort_by_key(|&entry| {
		(
			std::cmp::Reverse(mir.static_entries[usize::from(entry)].align),
			usize::from(entry),
		)
	});

	let mut layout = StaticLayout {
		segments: HashMap::new(),
		addresses: HashMap::new(),
	};
	for &entry in &order {
		let data = &mir.static_entries[usize::from(entry)];
		let bytes = layout.segments.entry(data.memory).or_default();
		bytes.resize(bytes.len().next_multiple_of(data.align as usize), 0);
		layout
			.addresses
			.insert(entry, u32::try_from(bytes.len()).unwrap());
		bytes.extend_from_slice(&data.bytes);
	}
	let mut patches = Vec::new();
	for &entry in &order {
		let data = &mir.static_entries[usize::from(entry)];
		let base = layout.addresses[&entry] as usize;
		for relocation in &data.relocations {
			let memory = target_memory(mir, relocation.target);
			let width = mir.memory(memory).kind.pointer_size() as usize;
			patches.push((
				data.memory,
				base + relocation.offset as usize,
				width,
				layout.address(relocation.target),
			));
		}
	}
	for (memory, at, width, address) in patches {
		let bytes = layout.segments.get_mut(&memory).unwrap();
		let at = &mut bytes[at..][..width];
		let mut number = [0; 8];
		number[..width].copy_from_slice(at);
		let patched = u64::from_le_bytes(number) + u64::from(address);
		at.copy_from_slice(&patched.to_le_bytes()[..width]);
	}
	layout
}

pub struct Builder {
	table: Vec<FuncIndex>,
	/// The address of each live static entry in its memory.
	statics: StaticLayout,
	/// Maps each retained function DefId (imported or defined) to its wasm function
	/// index. Imported functions occupy indices 0..import_func_count;
	/// defined functions follow.
	func_wasm_index: HashMap<mir::FunctionId, u32>,
	/// Maps each retained global DefId (imported or defined) to its wasm global index.
	/// Imported globals occupy indices 0..import_global_count; defined globals
	/// follow.
	global_wasm_index: HashMap<mir::GlobalId, u32>,
	/// Maps each retained memory DefId (imported or defined) to its wasm index and kind.
	/// Imported memories occupy indices 0..import_memory_count; defined follow.
	memories: HashMap<mir::MemoryId, MemoryEntry>,
	/// Deduplicated function-type entries for the wasm type section.
	/// Shared between function signatures and multi-value block types.
	signatures: HashMap<FunctionSignature, SignatureIndex>,
}

impl Builder {
	/// The module's type index for MIR's signature `signature`, given
	/// on first use: only the types the module's functions and blocks use
	/// are written.
	fn register_signature(
		&mut self,
		signatures: &mir::Signatures,
		signature: mir::SignatureIndex,
	) -> SignatureIndex {
		let scalar = |&ty| ScalarType::try_from(ty).expect("a scalar");
		let params = signatures.params(signature);
		let param_count = params.len();
		let param_results: Vec<ScalarType> = params
			.iter()
			.chain(signatures.results(signature))
			.map(scalar)
			.collect();
		let signature = FunctionSignature {
			param_count,
			param_results: param_results.into_boxed_slice(),
		};
		let next = SignatureIndex(self.signatures.len() as u32);
		*self.signatures.entry(signature).or_insert(next)
	}

	/// Emit optimized MIR using current reachability marks, keeping MIR IDs intact.
	pub fn build(
		mir: &mir::MIR,
		interner: &ast::StringInterner,
		reached: &Reachability,
	) -> Result<WasmModule, ()> {
		Self::build_with(mir, interner, reached, |mir, id| {
			linearize::linearize(mir, mir.code(id))
		})
	}

	/// Direct original-MIR reference for execution checks, without optimization.
	#[cfg(test)]
	pub(crate) fn build_linearized(
		mir: &mir::MIR,
		interner: &ast::StringInterner,
	) -> Result<WasmModule, ()> {
		let reached = Reachability::collect_for_tests(mir);
		Self::build(mir, interner, &reached)
	}

	fn build_with(
		mir: &mir::MIR,
		interner: &ast::StringInterner,
		reached: &Reachability,
		schedule: fn(&mir::MIR, mir::FunctionId) -> wasm::Function,
	) -> Result<WasmModule, ()> {
		let retains = |item| reached.is_reachable(Reference::Item(item));
		let data = (0..mir.static_entries.len())
			.map(|index| mir::StaticEntryId::new(index as u32))
			.filter(|&id| reached.is_reachable(Reference::Data(id)))
			.collect();
		let statics = lay_out_static_data(mir, data);

		let mut builder = Builder {
			table: Vec::new(),
			statics,
			func_wasm_index: HashMap::new(),
			global_wasm_index: HashMap::new(),
			memories: HashMap::new(),
			signatures: HashMap::new(),
		};

		// Every index space numbers its imports first. One pass over the
		// import table gives each entry the next index of its kind, or the
		// index of an earlier entry with the same names and external type:
		// the host provides both from the same names, so they are one import
		// to it. Defined items follow, in id order.
		let mut imports = Vec::<Import>::new();
		let mut merged: HashMap<(SymbolU32, SymbolU32, ImportDesc), u32> =
			HashMap::new();
		let mut next_func_idx: u32 = 0;
		let mut next_global_idx: u32 = 0;
		let mut next_memory_idx: u32 = 0;
		for import in &mir.imports {
			if !retains(import.item) {
				continue;
			}
			let desc = match import.item {
				mir::Item::Function(id) => ImportDesc::Function {
					signature_index: builder.register_signature(
						&mir.signatures,
						mir.function(id).signature,
					),
				},
				mir::Item::Global(id) => {
					let global = mir.global(id);
					ImportDesc::Global {
						ty: ScalarType::try_from(global.ty).unwrap(),
						mutability: match global.mutability {
							mir::Mutability::Mutable => Mutability::Mutable,
							mir::Mutability::Immutable => Mutability::Immutable,
						},
					}
				}
				mir::Item::Memory(id) => ImportDesc::Memory {
					memory: memory_type(mir.memory(id), 0),
				},
			};
			let next = match import.item {
				mir::Item::Function(_) => &mut next_func_idx,
				mir::Item::Global(_) => &mut next_global_idx,
				mir::Item::Memory(_) => &mut next_memory_idx,
			};
			let index = *merged
				.entry((import.module, import.name, desc.clone()))
				.or_insert_with(|| {
					imports.push(Import {
						module: interner.resolve(import.module).unwrap().into(),
						name: interner.resolve(import.name).unwrap().into(),
						desc,
					});
					*next += 1;
					*next - 1
				});
			match import.item {
				mir::Item::Function(id) => {
					builder.func_wasm_index.insert(id, index);
				}
				mir::Item::Global(id) => {
					builder.global_wasm_index.insert(id, index);
				}
				mir::Item::Memory(id) => {
					builder.memories.insert(
						id,
						MemoryEntry {
							wasm_index: index,
							kind: mir.memory(id).kind,
						},
					);
				}
			}
		}
		let import_function_count = next_func_idx;
		for (id, function) in mir.functions_with_ids() {
			if retains(mir::Item::Function(id)) && function.code().is_some() {
				builder.func_wasm_index.insert(id, next_func_idx);
				next_func_idx += 1;
			}
		}
		for global in &mir.globals {
			if retains(mir::Item::Global(global.id))
				&& global.origin.defined().is_some()
			{
				builder.global_wasm_index.insert(global.id, next_global_idx);
				next_global_idx += 1;
			}
		}
		for memory in &mir.memories {
			if retains(mir::Item::Memory(memory.id))
				&& memory.origin.defined().is_some()
			{
				builder.memories.insert(
					memory.id,
					MemoryEntry {
						wasm_index: next_memory_idx,
						kind: memory.kind,
					},
				);
				next_memory_idx += 1;
			}
		}

		let defined_function_count =
			(next_func_idx - import_function_count) as usize;
		let mut function_signatures =
			Vec::<SignatureIndex>::with_capacity(defined_function_count);
		let exports: Box<_> = mir
			.exports
			.iter()
			.map(|export| {
				let name = interner.resolve(export.name).unwrap().to_string();
				match export.item {
					mir::Item::Global(id) => ExportItem::Global {
						name,
						global_index: GlobalIndex(
							builder.global_wasm_index[&id],
						),
					},
					mir::Item::Function(id) => ExportItem::Function {
						name,
						func_index: FuncIndex(builder.func_wasm_index[&id]),
					},
					mir::Item::Memory(id) => ExportItem::Memory {
						name,
						memory_index: builder.memories[&id].wasm_index,
					},
				}
			})
			.collect();

		let mut functions =
			Vec::<FunctionBody>::with_capacity(defined_function_count);
		for (id, func) in mir.functions_with_ids() {
			if !retains(mir::Item::Function(id)) || func.code().is_none() {
				continue;
			}
			let signature_index =
				builder.register_signature(&mir.signatures, func.signature);
			function_signatures.push(signature_index);

			let scheduled = schedule(mir, id);
			let body = builder.encode_scheduled(&scheduled, mir);

			functions.push(body);
		}

		let globals = GlobalSection {
			globals: mir
				.globals
				.iter()
				.filter(|global| retains(mir::Item::Global(global.id)))
				.filter_map(|global| {
					let &const_init = global.origin.defined()?;
					if let mir::ConstInit::DataEnd { memory } = const_init {
						assert!(
							builder.memories.contains_key(&memory),
							"DATA_END requires a retained memory"
						);
					}
					let init_value = match (
						const_init,
						ScalarType::try_from(global.ty).unwrap(),
					) {
						(mir::ConstInit::Int(v), ScalarType::I32) => {
							wasm::Instruction::I32Const(v as i32)
						}
						(mir::ConstInit::Int(v), ScalarType::I64) => {
							wasm::Instruction::I64Const(v)
						}
						(mir::ConstInit::Float(v), ScalarType::F32) => {
							wasm::Instruction::F32Const(v as f32)
						}
						(mir::ConstInit::Float(v), ScalarType::F64) => {
							wasm::Instruction::F64Const(v)
						}
						(
							mir::ConstInit::Static { entry, offset },
							ScalarType::I32,
						) => wasm::Instruction::I32Const(
							(builder.statics.addresses[&entry] + offset) as i32,
						),
						(
							mir::ConstInit::Static { entry, offset },
							ScalarType::I64,
						) => wasm::Instruction::I64Const(i64::from(
							builder.statics.addresses[&entry] + offset,
						)),
						(
							mir::ConstInit::DataEnd { memory },
							ScalarType::I32,
						) => wasm::Instruction::I32Const(
							builder.statics.data_end(memory) as i32,
						),
						(
							mir::ConstInit::DataEnd { memory },
							ScalarType::I64,
						) => wasm::Instruction::I64Const(i64::from(
							builder.statics.data_end(memory),
						)),
						_ => unreachable!(),
					};
					Some(Global {
						ty: ScalarType::try_from(global.ty).unwrap(),
						mutability: match global.mutability {
							mir::Mutability::Mutable => Mutability::Mutable,
							mir::Mutability::Immutable => Mutability::Immutable,
						},
						value: init_value,
					})
				})
				.collect::<Box<_>>(),
		};

		let start = mir.start_function.map(|id| StartSection {
			func_index: builder.func_wasm_index[&id],
		});

		// A defined memory must be large enough for its own static data; an
		// imported memory's size is the host's business.
		let memories = mir
			.memories
			.iter()
			.filter(|info| {
				retains(mir::Item::Memory(info.id))
					&& info.origin.defined().is_some()
			})
			.map(|info| {
				memory_type(
					info,
					builder.statics.data_end(info.id).div_ceil(65536),
				)
			})
			.collect();

		Ok(WasmModule {
			types: TypeSection {
				signatures: {
					let mut sorted_types: Vec<_> =
						builder.signatures.drain().collect();
					sorted_types.sort_by_key(|&(_, index)| index);
					sorted_types
						.into_iter()
						.map(|(ty, _)| ty)
						.collect::<Box<_>>()
				},
			},
			imports: ImportSection {
				imports: imports.into_boxed_slice(),
			},
			data: DataSection {
				segments: {
					let mut segments: Vec<DataSegment> =
						std::mem::take(&mut builder.statics.segments)
							.into_iter()
							.filter(|(_, bytes)| !bytes.is_empty())
							.map(|(id, bytes)| DataSegment {
								memory_index: builder.memories[&id].wasm_index,
								offset: 0,
								memory_kind: builder.memories[&id].kind,
								bytes: bytes.into_boxed_slice(),
							})
							.collect();
					segments.sort_by_key(|s| s.memory_index);
					segments.into_boxed_slice()
				},
			},
			memory: MemorySection { memories },
			globals,
			tables: TableSection {
				tables: match builder.table.len() {
					0 => Box::new([]),
					_ => Box::new([TableType {
						ty: RefType::FuncRef,
						limits: ResizableLimits::Initial(
							builder.table.len() as u32
						),
					}]),
				},
			},
			elements: ElementSection {
				segments: match builder.table.len() {
					0 => Box::new([]),
					_ => Box::new([ElementSegment {
						table_index: TableIndex(0),
						offset: 0,
						indices: builder.table.into_boxed_slice(),
					}]),
				},
			},
			functions: FunctionSection {
				types: function_signatures.into_boxed_slice(),
			},
			exports: ExportSection { items: exports },
			start,
			code: CodeSection {
				functions: functions.into_boxed_slice(),
			},
		})
	}

	/// Encode a [`wasm::Function`] into a [`FunctionBody`].
	///
	/// All index resolution (function WASM indices, global WASM indices, string
	/// byte offsets, data section end) is performed here using the maps and
	/// pools already built on `self`.
	fn encode_scheduled(
		&mut self,
		scheduled: &wasm::Function,
		mir: &mir::MIR,
	) -> FunctionBody {
		let locals: Box<[wasm::Local]> =
			scheduled.locals.iter().copied().collect();

		let mut sink = Vec::new();
		for instr in scheduled.body.iter().copied() {
			self.encode_scheduled_instr(
				instr,
				mir,
				&scheduled.br_table_depths,
				&mut sink,
			);
		}

		FunctionBody {
			locals,
			expressions: sink.into_boxed_slice(),
		}
	}

	fn encode_scheduled_instr(
		&mut self,
		instr: wasm::Instruction,
		mir: &mir::MIR,
		br_table_depths: &[u32],
		sink: &mut Vec<u8>,
	) {
		use wasm::Instruction as SI;
		match instr {
			SI::I32Const(v) => {
				sink.push(Opcode::I32Const as u8);
				v.encode(sink);
			}
			SI::I64Const(v) => {
				sink.push(Opcode::I64Const as u8);
				v.encode(sink);
			}
			SI::F32Const(v) => {
				sink.push(Opcode::F32Const as u8);
				v.encode(sink);
			}
			SI::F64Const(v) => {
				sink.push(Opcode::F64Const as u8);
				v.encode(sink);
			}
			SI::LocalGet(i) => {
				sink.push(Opcode::LocalGet as u8);
				i.encode(sink);
			}
			SI::LocalSet(i) => {
				sink.push(Opcode::LocalSet as u8);
				i.encode(sink);
			}
			SI::LocalTee(i) => {
				sink.push(Opcode::LocalTee as u8);
				i.encode(sink);
			}
			SI::GlobalGet(id) => {
				let wasm_idx = self.global_wasm_index[&id];
				sink.push(Opcode::GlobalGet as u8);
				wasm_idx.encode(sink);
			}
			SI::GlobalSet(id) => {
				let wasm_idx = self.global_wasm_index[&id];
				sink.push(Opcode::GlobalSet as u8);
				wasm_idx.encode(sink);
			}
			SI::Unary(op, ty) => sink.push(unary_opcode(op, ty) as u8),
			SI::Binary(op, ty) => sink.push(binary_opcode(op, ty) as u8),
			SI::Compare(op, ty) => sink.push(compare_opcode(op, ty) as u8),
			SI::Convert {
				op: op @ (mir::ConvertOp::TruncSatS | mir::ConvertOp::TruncSatU),
				from,
				to,
			} => {
				sink.push(Opcode::MiscPrefix as u8);
				trunc_sat_opcode(op, from, to).encode(sink);
			}
			SI::Convert { op, from, to } => {
				sink.push(convert_opcode(op, from, to) as u8)
			}
			SI::Load(mir::LoadAccess::V128 { .. }, m) => {
				encode_simd(simd::V128_LOAD, sink);
				encode_memarg(
					m.align,
					m.offset,
					self.memories[&m.memory].wasm_index,
					sink,
				);
			}
			SI::Store(mir::StoreAccess::V128 { .. }, m) => {
				encode_simd(simd::V128_STORE, sink);
				encode_memarg(
					m.align,
					m.offset,
					self.memories[&m.memory].wasm_index,
					sink,
				);
			}
			SI::Load(access, m) => encode_memory_access(
				load_opcode(access),
				m.align,
				m.offset,
				self.memories[&m.memory].wasm_index,
				sink,
			),
			SI::Store(access, m) => encode_memory_access(
				store_opcode(access),
				m.align,
				m.offset,
				self.memories[&m.memory].wasm_index,
				sink,
			),
			SI::V128Const(bytes) => {
				encode_simd(simd::V128_CONST, sink);
				sink.extend_from_slice(&bytes);
			}
			SI::SimdUnary(op) => encode_simd(simd::unary(op), sink),
			SI::SimdBinary(op) => encode_simd(simd::binary(op), sink),
			SI::Splat(shape) => encode_simd(simd::splat(shape), sink),
			SI::ExtractLane(read, lane) => {
				encode_simd(simd::extract_lane(read), sink);
				sink.push(lane);
			}
			SI::ReplaceLane(shape, lane) => {
				encode_simd(simd::replace_lane(shape), sink);
				sink.push(lane);
			}
			SI::Block { ty } => {
				sink.push(Opcode::Block as u8);
				self.encode_block_type(ty, mir, sink);
			}
			SI::Loop { ty } => {
				sink.push(Opcode::Loop as u8);
				self.encode_block_type(ty, mir, sink);
			}
			SI::If { ty } => {
				sink.push(Opcode::If as u8);
				self.encode_block_type(ty, mir, sink);
			}
			SI::Else => sink.push(Opcode::Else as u8),
			SI::End => sink.push(Opcode::End as u8),
			SI::Br(depth) => {
				sink.push(Opcode::Br as u8);
				depth.encode(sink);
			}
			SI::BrIf(depth) => {
				sink.push(Opcode::BrIf as u8);
				depth.encode(sink);
			}
			SI::BrTable { start, len } => {
				sink.push(Opcode::BrTable as u8);
				// WASM's `br_table` encodes as `vec(labelidx) labelidx` — a
				// table of length `depths.len() - 1` followed by the
				// default depth as a separate trailing immediate. The
				// scheduler folds both into one `[start, start+len)` range
				// into `br_table_depths` (its trailing element *is* the
				// default) since both stages need the same split.
				let depths =
					&br_table_depths[start as usize..(start + len) as usize];
				let (default_depth, table) =
					depths.split_last().expect("BrTable is never empty");
				(table.len() as u32).encode(sink);
				for depth in table {
					depth.encode(sink);
				}
				default_depth.encode(sink);
			}
			SI::Return => sink.push(Opcode::Return as u8),
			SI::Unreachable => sink.push(Opcode::Unreachable as u8),
			SI::Drop => sink.push(Opcode::Drop as u8),
			SI::Call(id) => {
				let wasm_idx = self.func_wasm_index[&id];
				sink.push(Opcode::Call as u8);
				wasm_idx.encode(sink);
			}
			SI::CallIndirectSym { mir_sig_index } => {
				let type_index =
					self.register_signature(&mir.signatures, mir_sig_index);
				sink.push(Opcode::CallIndirect as u8);
				type_index.0.encode(sink);
				0u32.encode(sink); // table index 0 (single function table)
			}
			SI::MemorySize(id) => {
				let mi = self.memories[&id].wasm_index;
				sink.push(Opcode::MemorySize as u8);
				mi.encode(sink);
			}
			SI::MemoryGrow(id) => {
				let mi = self.memories[&id].wasm_index;
				sink.push(Opcode::MemoryGrow as u8);
				mi.encode(sink);
			}
			SI::MemoryFill(id) => {
				let mi = self.memories[&id].wasm_index;
				sink.push(Opcode::MiscPrefix as u8);
				0x0Bu32.encode(sink); // memory.fill secondary opcode
				mi.encode(sink);
			}
			SI::MemoryCopy { dst, src } => {
				let dst_mi = self.memories[&dst].wasm_index;
				let src_mi = self.memories[&src].wasm_index;
				sink.push(Opcode::MiscPrefix as u8);
				0x0Au32.encode(sink); // memory.copy secondary opcode
				dst_mi.encode(sink);
				src_mi.encode(sink);
			}
			SI::MemoryIndex { memory } => {
				let mi = self.memories[&memory].wasm_index as i32;
				sink.push(Opcode::I32Const as u8);
				mi.encode(sink);
			}
			SI::Nop => sink.push(Opcode::Nop as u8),
			SI::FunctionPointer(id) => {
				let wasm_idx = self.func_wasm_index[&id];
				let table_idx = self.table.len() as i32;
				self.table.push(FuncIndex(wasm_idx));
				sink.push(Opcode::I32Const as u8);
				table_idx.encode(sink);
			}
			SI::StaticDataPointer { entry, offset, ty } => {
				let offset = self.statics.addresses[&entry] + offset;
				match ty {
					ScalarType::I64 => {
						sink.push(Opcode::I64Const as u8);
						(offset as i64).encode(sink);
					}
					_ => {
						sink.push(Opcode::I32Const as u8);
						(offset as i32).encode(sink);
					}
				}
			}
			SI::DataEnd { memory } => {
				let entry = &self.memories[&memory];
				match entry.kind {
					mir::MemoryKind::Memory32 => {
						sink.push(Opcode::I32Const as u8);
						(self.statics.data_end(memory) as i32).encode(sink);
					}
					mir::MemoryKind::Memory64 => {
						sink.push(Opcode::I64Const as u8);
						(i64::from(self.statics.data_end(memory))).encode(sink);
					}
				}
			}
		}
	}

	fn encode_block_type(
		&mut self,
		ty: wasm::BlockType,
		mir: &mir::MIR,
		sink: &mut Vec<u8>,
	) {
		match ty {
			wasm::BlockType::Empty => sink.push(0x40),
			wasm::BlockType::Value(vt) => vt.encode(sink),
			// A type index, as a positive `s33`.
			wasm::BlockType::Signature(signature) => {
				let index = self.register_signature(&mir.signatures, signature);
				i64::from(index.0).encode(sink);
			}
		}
	}
}

#[allow(unused)]
#[repr(u8)]
enum SectionId {
	Custom = 0,
	Type = 1,
	Import = 2,
	Function = 3,
	Table = 4,
	Memory = 5,
	Global = 6,
	Export = 7,
	Start = 8,
	Element = 9,
	Code = 10,
	Data = 11,
}

#[allow(unused)]
#[derive(Clone, Copy)]
#[repr(u8)]
enum Opcode {
	Unreachable = 0x00,
	Nop = 0x01,
	Block = 0x02,
	Loop = 0x03,
	If = 0x04,
	Else = 0x05,
	// Try = 0x06,
	// Catch = 0x07,
	// Throw = 0x08,
	// Rethrow = 0x09,
	// ThrowRef = 0x0A,
	End = 0x0B,
	Br = 0x0C,
	BrIf = 0x0D,
	BrTable = 0x0E,
	Return = 0x0F,
	Call = 0x10,
	CallIndirect = 0x11,
	// ReturnCall = 0x12,
	// ReturnCallIndirect = 0x13,
	// CallRef = 0x14,
	// ReturnCallRef = 0x15,
	// 0x16 (reserved)
	// 0x17 (reserved)
	// Delegate = 0x18,
	// CatchAll = 0x19,
	Drop = 0x1A,
	Select = 0x1B,
	// SelectT = 0x1C,
	// 0x1D (reserved)
	// 0x1E (reserved)
	// TryTable = 0x1F,
	LocalGet = 0x20,
	LocalSet = 0x21,
	LocalTee = 0x22,
	GlobalGet = 0x23,
	GlobalSet = 0x24,
	// TableGet = 0x25,
	// TableSet = 0x26,
	// 0x27 (reserved)
	// - Load instructions
	I32Load = 0x28,
	I64Load = 0x29,
	F32Load = 0x2A,
	F64Load = 0x2B,
	I32Load8S = 0x2C,
	I32Load8U = 0x2D,
	I32Load16S = 0x2E,
	I32Load16U = 0x2F,
	I64Load8S = 0x30,
	I64Load8U = 0x31,
	I64Load16S = 0x32,
	I64Load16U = 0x33,
	I64Load32S = 0x34,
	I64Load32U = 0x35,
	// - Store instructions
	I32Store = 0x36,
	I64Store = 0x37,
	F32Store = 0x38,
	F64Store = 0x39,
	I32Store8 = 0x3A,
	I32Store16 = 0x3B,
	I64Store8 = 0x3C,
	I64Store16 = 0x3D,
	I64Store32 = 0x3E,
	// - Memory instructions
	MemorySize = 0x3F,
	MemoryGrow = 0x40,
	// - Constant instructions
	I32Const = 0x41,
	I64Const = 0x42,
	F32Const = 0x43,
	F64Const = 0x44,
	// I32 logical and comparison
	I32Eqz = 0x45,
	I32Eq = 0x46,
	I32Ne = 0x47,
	I32LtS = 0x48,
	I32LtU = 0x49,
	I32GtS = 0x4A,
	I32GtU = 0x4B,
	I32LeS = 0x4C,
	I32LeU = 0x4D,
	I32GeS = 0x4E,
	I32GeU = 0x4F,
	// I64 logical and comparison
	I64Eqz = 0x50,
	I64Eq = 0x51,
	I64Ne = 0x52,
	I64LtS = 0x53,
	I64LtU = 0x54,
	I64GtS = 0x55,
	I64GtU = 0x56,
	I64LeS = 0x57,
	I64LeU = 0x58,
	I64GeS = 0x59,
	I64GeU = 0x5A,
	// F32 comparison
	F32Eq = 0x5B,
	F32Ne = 0x5C,
	F32Lt = 0x5D,
	F32Gt = 0x5E,
	F32Le = 0x5F,
	F32Ge = 0x60,
	// F64 comparison
	F64Eq = 0x61,
	F64Ne = 0x62,
	F64Lt = 0x63,
	F64Gt = 0x64,
	F64Le = 0x65,
	F64Ge = 0x66,
	// - I32 arithmetic and bitwise operations
	I32Clz = 0x67,
	I32Ctz = 0x68,
	I32Popcnt = 0x69,
	I32Add = 0x6A,
	I32Sub = 0x6B,
	I32Mul = 0x6C,
	I32DivS = 0x6D,
	I32DivU = 0x6E,
	I32RemS = 0x6F,
	I32RemU = 0x70,
	I32And = 0x71,
	I32Or = 0x72,
	I32Xor = 0x73,
	I32Shl = 0x74,
	I32ShrS = 0x75,
	I32ShrU = 0x76,
	I32Rotl = 0x77,
	I32Rotr = 0x78,
	// - I64 arithmetic and bitwise operations
	I64Clz = 0x79,
	I64Ctz = 0x7A,
	I64Popcnt = 0x7B,
	I64Add = 0x7C,
	I64Sub = 0x7D,
	I64Mul = 0x7E,
	I64DivS = 0x7F,
	I64DivU = 0x80,
	I64RemS = 0x81,
	I64RemU = 0x82,
	I64And = 0x83,
	I64Or = 0x84,
	I64Xor = 0x85,
	I64Shl = 0x86,
	I64ShrS = 0x87,
	I64ShrU = 0x88,
	I64Rotl = 0x89,
	I64Rotr = 0x8A,
	// - F32 arithmetic operations
	F32Abs = 0x8B,
	F32Neg = 0x8C,
	F32Ceil = 0x8D,
	F32Floor = 0x8E,
	F32Trunc = 0x8F,
	F32Nearest = 0x90,
	F32Sqrt = 0x91,
	F32Add = 0x92,
	F32Sub = 0x93,
	F32Mul = 0x94,
	F32Div = 0x95,
	F32Min = 0x96,
	F32Max = 0x97,
	F32Copysign = 0x98,
	// - F64 arithmetic operations
	F64Abs = 0x99,
	F64Neg = 0x9A,
	F64Ceil = 0x9B,
	F64Floor = 0x9C,
	F64Trunc = 0x9D,
	F64Nearest = 0x9E,
	F64Sqrt = 0x9F,
	F64Add = 0xA0,
	F64Sub = 0xA1,
	F64Mul = 0xA2,
	F64Div = 0xA3,
	F64Min = 0xA4,
	F64Max = 0xA5,
	F64Copysign = 0xA6,
	// - Conversion instructions
	I32WrapI64 = 0xA7,
	I32TruncF32S = 0xA8,
	I32TruncF32U = 0xA9,
	I32TruncF64S = 0xAA,
	I32TruncF64U = 0xAB,
	I64ExtendI32S = 0xAC,
	I64ExtendI32U = 0xAD,
	I64TruncF32S = 0xAE,
	I64TruncF32U = 0xAF,
	I64TruncF64S = 0xB0,
	I64TruncF64U = 0xB1,
	F32ConvertI32S = 0xB2,
	F32ConvertI32U = 0xB3,
	F32ConvertI64S = 0xB4,
	F32ConvertI64U = 0xB5,
	F32DemoteF64 = 0xB6,
	F64ConvertI32S = 0xB7,
	F64ConvertI32U = 0xB8,
	F64ConvertI64S = 0xB9,
	F64ConvertI64U = 0xBA,
	F64PromoteF32 = 0xBB,
	I32ReinterpretF32 = 0xBC,
	I64ReinterpretF64 = 0xBD,
	F32ReinterpretI32 = 0xBE,
	F64ReinterpretI64 = 0xBF,
	// - Sign extension
	I32Extend8S = 0xC0,
	I32Extend16S = 0xC1,
	I64Extend8S = 0xC2,
	I64Extend16S = 0xC3,
	I64Extend32S = 0xC4,
	// The prefix of bulk memory (memory.copy, memory.fill) and saturating
	// truncation; the secondary opcode, a LEB128 u32, follows it.
	MiscPrefix = 0xFC,
	SimdPrefix = 0xFD,
}

trait Encode {
	fn encode(&self, sink: &mut Vec<u8>);
}

/// A `memarg`: the alignment, then the offset. Memory 0 is implied; any
/// other is written between them, flagged by bit 6 of the alignment
/// (multi-memory).
fn encode_memarg(
	align: u32,
	offset: u32,
	memory_index: u32,
	sink: &mut Vec<u8>,
) {
	if memory_index == 0 {
		align.encode(sink);
	} else {
		(align | 0x40).encode(sink);
		memory_index.encode(sink);
	}
	offset.encode(sink);
}

/// A SIMD instruction's opcode: the `0xFD` prefix, then its number.
fn encode_simd(opcode: u32, sink: &mut Vec<u8>) {
	sink.push(Opcode::SimdPrefix as u8);
	opcode.encode(sink);
}

/// The numbers of the `0xFD`-prefixed instructions, one per MIR operation.
mod simd {
	use crate::mir::{LaneRead, Shape, SimdBinaryOp, SimdUnaryOp};

	pub(super) const V128_LOAD: u32 = 0x00;
	pub(super) const V128_STORE: u32 = 0x0B;
	pub(super) const V128_CONST: u32 = 0x0C;

	/// A row's entry for `shape`, in `Shape` order.
	fn column(shape: Shape) -> usize {
		match shape {
			Shape::I8x16 => 0,
			Shape::I16x8 => 1,
			Shape::I32x4 => 2,
			Shape::I64x2 => 3,
			Shape::F32x4 => 4,
			Shape::F64x2 => 5,
		}
	}

	/// `None` where the shape has no such instruction, which lowering never
	/// asks for (`SimdUnaryOp::is_instruction`).
	fn of(row: [Option<u32>; 6], shape: Shape) -> u32 {
		row[column(shape)].expect("a SIMD instruction of a shape it has")
	}

	pub(super) fn splat(shape: Shape) -> u32 {
		0x0F + column(shape) as u32
	}

	pub(super) fn extract_lane(read: LaneRead) -> u32 {
		match read {
			LaneRead::I8x16S => 0x15,
			LaneRead::I8x16U => 0x16,
			LaneRead::I16x8S => 0x18,
			LaneRead::I16x8U => 0x19,
			LaneRead::I32x4 => 0x1B,
			LaneRead::I64x2 => 0x1D,
			LaneRead::F32x4 => 0x1F,
			LaneRead::F64x2 => 0x21,
		}
	}

	pub(super) fn replace_lane(shape: Shape) -> u32 {
		of(
			[
				Some(0x17),
				Some(0x1A),
				Some(0x1C),
				Some(0x1E),
				Some(0x20),
				Some(0x22),
			],
			shape,
		)
	}

	pub(super) fn unary(op: SimdUnaryOp) -> u32 {
		match op {
			SimdUnaryOp::Not => 0x4D,
			SimdUnaryOp::Abs(shape) => of(
				[
					Some(0x60),
					Some(0x80),
					Some(0xA0),
					Some(0xC0),
					Some(0xE0),
					Some(0xEC),
				],
				shape,
			),
			SimdUnaryOp::Neg(shape) => of(
				[
					Some(0x61),
					Some(0x81),
					Some(0xA1),
					Some(0xC1),
					Some(0xE1),
					Some(0xED),
				],
				shape,
			),
			SimdUnaryOp::Sqrt(shape) => {
				of([None, None, None, None, Some(0xE3), Some(0xEF)], shape)
			}
		}
	}

	pub(super) fn binary(op: SimdBinaryOp) -> u32 {
		match op {
			SimdBinaryOp::And => 0x4E,
			SimdBinaryOp::Or => 0x50,
			SimdBinaryOp::Xor => 0x51,
			SimdBinaryOp::Add(shape) => of(
				[
					Some(0x6E),
					Some(0x8E),
					Some(0xAE),
					Some(0xCE),
					Some(0xE4),
					Some(0xF0),
				],
				shape,
			),
			SimdBinaryOp::Sub(shape) => of(
				[
					Some(0x71),
					Some(0x91),
					Some(0xB1),
					Some(0xD1),
					Some(0xE5),
					Some(0xF1),
				],
				shape,
			),
			SimdBinaryOp::Mul(shape) => of(
				[
					None,
					Some(0x95),
					Some(0xB5),
					Some(0xD5),
					Some(0xE6),
					Some(0xF2),
				],
				shape,
			),
			SimdBinaryOp::Div(shape) => {
				of([None, None, None, None, Some(0xE7), Some(0xF3)], shape)
			}
			SimdBinaryOp::Min(shape) => {
				of([None, None, None, None, Some(0xE8), Some(0xF4)], shape)
			}
			SimdBinaryOp::Max(shape) => {
				of([None, None, None, None, Some(0xE9), Some(0xF5)], shape)
			}
		}
	}
}

/// A memory instruction: its opcode, then its `memarg`.
fn encode_memory_access(
	opcode: Opcode,
	align: u32,
	offset: u32,
	memory_index: u32,
	sink: &mut Vec<u8>,
) {
	sink.push(opcode as u8);
	encode_memarg(align, offset, memory_index, sink);
}

/// An operation's opcode at `ty`, from its row: one entry per scalar type,
/// in `ScalarType` order, `None` where the instruction does not exist.
/// MIR admits an operation only where it exists (`exists_at`).
fn scalar_opcode(row: [Option<Opcode>; 4], ty: ScalarType) -> Opcode {
	let column = match ty {
		ScalarType::I32 => 0,
		ScalarType::I64 => 1,
		ScalarType::F32 => 2,
		ScalarType::F64 => 3,
		ScalarType::V128 => unreachable!("a scalar operation on a vector"),
	};
	row[column].expect("an operation at a type it exists at")
}

fn unary_opcode(op: mir::UnaryOp, ty: ScalarType) -> Opcode {
	use Opcode::*;
	use mir::UnaryOp as U;
	let row = match op {
		U::Eqz => [Some(I32Eqz), Some(I64Eqz), None, None],
		U::Clz => [Some(I32Clz), Some(I64Clz), None, None],
		U::Ctz => [Some(I32Ctz), Some(I64Ctz), None, None],
		U::Popcnt => [Some(I32Popcnt), Some(I64Popcnt), None, None],
		U::SignExtend8 => [Some(I32Extend8S), Some(I64Extend8S), None, None],
		U::SignExtend16 => [Some(I32Extend16S), Some(I64Extend16S), None, None],
		U::SignExtend32 => [None, Some(I64Extend32S), None, None],
		U::Neg => [None, None, Some(F32Neg), Some(F64Neg)],
		U::Abs => [None, None, Some(F32Abs), Some(F64Abs)],
		U::Sqrt => [None, None, Some(F32Sqrt), Some(F64Sqrt)],
		U::Floor => [None, None, Some(F32Floor), Some(F64Floor)],
		U::Ceil => [None, None, Some(F32Ceil), Some(F64Ceil)],
		U::Trunc => [None, None, Some(F32Trunc), Some(F64Trunc)],
		U::Nearest => [None, None, Some(F32Nearest), Some(F64Nearest)],
	};
	scalar_opcode(row, ty)
}

fn binary_opcode(op: mir::BinaryOp, ty: ScalarType) -> Opcode {
	use Opcode::*;
	use mir::BinaryOp as B;
	let row = match op {
		B::Add => [Some(I32Add), Some(I64Add), Some(F32Add), Some(F64Add)],
		B::Sub => [Some(I32Sub), Some(I64Sub), Some(F32Sub), Some(F64Sub)],
		B::Mul => [Some(I32Mul), Some(I64Mul), Some(F32Mul), Some(F64Mul)],
		B::And => [Some(I32And), Some(I64And), None, None],
		B::Or => [Some(I32Or), Some(I64Or), None, None],
		B::Xor => [Some(I32Xor), Some(I64Xor), None, None],
		B::Shl => [Some(I32Shl), Some(I64Shl), None, None],
		B::ShrS => [Some(I32ShrS), Some(I64ShrS), None, None],
		B::ShrU => [Some(I32ShrU), Some(I64ShrU), None, None],
		B::Rotl => [Some(I32Rotl), Some(I64Rotl), None, None],
		B::Rotr => [Some(I32Rotr), Some(I64Rotr), None, None],
		B::DivS => [Some(I32DivS), Some(I64DivS), None, None],
		B::DivU => [Some(I32DivU), Some(I64DivU), None, None],
		B::RemS => [Some(I32RemS), Some(I64RemS), None, None],
		B::RemU => [Some(I32RemU), Some(I64RemU), None, None],
		B::Div => [None, None, Some(F32Div), Some(F64Div)],
		B::Min => [None, None, Some(F32Min), Some(F64Min)],
		B::Max => [None, None, Some(F32Max), Some(F64Max)],
		B::Copysign => [None, None, Some(F32Copysign), Some(F64Copysign)],
	};
	scalar_opcode(row, ty)
}

fn compare_opcode(op: mir::CompareOp, ty: ScalarType) -> Opcode {
	use Opcode::*;
	use mir::CompareOp as C;
	let row = match op {
		C::Eq => [Some(I32Eq), Some(I64Eq), Some(F32Eq), Some(F64Eq)],
		C::Ne => [Some(I32Ne), Some(I64Ne), Some(F32Ne), Some(F64Ne)],
		C::LtS => [Some(I32LtS), Some(I64LtS), None, None],
		C::LtU => [Some(I32LtU), Some(I64LtU), None, None],
		C::LeS => [Some(I32LeS), Some(I64LeS), None, None],
		C::LeU => [Some(I32LeU), Some(I64LeU), None, None],
		C::GtS => [Some(I32GtS), Some(I64GtS), None, None],
		C::GtU => [Some(I32GtU), Some(I64GtU), None, None],
		C::GeS => [Some(I32GeS), Some(I64GeS), None, None],
		C::GeU => [Some(I32GeU), Some(I64GeU), None, None],
		C::Lt => [None, None, Some(F32Lt), Some(F64Lt)],
		C::Le => [None, None, Some(F32Le), Some(F64Le)],
		C::Gt => [None, None, Some(F32Gt), Some(F64Gt)],
		C::Ge => [None, None, Some(F32Ge), Some(F64Ge)],
	};
	scalar_opcode(row, ty)
}

fn convert_opcode(
	op: mir::ConvertOp,
	from: ScalarType,
	to: ScalarType,
) -> Opcode {
	use Opcode::*;
	use ScalarType::{F32, F64, I32, I64};
	use mir::ConvertOp as V;
	match (op, from, to) {
		(V::ExtendS, I32, I64) => I64ExtendI32S,
		(V::ExtendU, I32, I64) => I64ExtendI32U,
		(V::Wrap, I64, I32) => I32WrapI64,
		(V::TruncS, F32, I32) => I32TruncF32S,
		(V::TruncU, F32, I32) => I32TruncF32U,
		(V::TruncS, F64, I32) => I32TruncF64S,
		(V::TruncU, F64, I32) => I32TruncF64U,
		(V::TruncS, F32, I64) => I64TruncF32S,
		(V::TruncU, F32, I64) => I64TruncF32U,
		(V::TruncS, F64, I64) => I64TruncF64S,
		(V::TruncU, F64, I64) => I64TruncF64U,
		(V::ConvertS, I32, F32) => F32ConvertI32S,
		(V::ConvertU, I32, F32) => F32ConvertI32U,
		(V::ConvertS, I64, F32) => F32ConvertI64S,
		(V::ConvertU, I64, F32) => F32ConvertI64U,
		(V::ConvertS, I32, F64) => F64ConvertI32S,
		(V::ConvertU, I32, F64) => F64ConvertI32U,
		(V::ConvertS, I64, F64) => F64ConvertI64S,
		(V::ConvertU, I64, F64) => F64ConvertI64U,
		(V::Promote, F32, F64) => F64PromoteF32,
		(V::Demote, F64, F32) => F32DemoteF64,
		(V::Reinterpret, F32, I32) => I32ReinterpretF32,
		(V::Reinterpret, I32, F32) => F32ReinterpretI32,
		(V::Reinterpret, F64, I64) => I64ReinterpretF64,
		(V::Reinterpret, I64, F64) => F64ReinterpretI64,
		_ => unreachable!("a conversion between types it does not convert"),
	}
}

/// A saturating truncation's secondary opcode, after the `0xFC` prefix.
fn trunc_sat_opcode(
	op: mir::ConvertOp,
	from: ScalarType,
	to: ScalarType,
) -> u32 {
	use ScalarType::{F32, F64, I32, I64};
	use mir::ConvertOp::{TruncSatS, TruncSatU};
	match (op, from, to) {
		(TruncSatS, F32, I32) => 0x00,
		(TruncSatU, F32, I32) => 0x01,
		(TruncSatS, F64, I32) => 0x02,
		(TruncSatU, F64, I32) => 0x03,
		(TruncSatS, F32, I64) => 0x04,
		(TruncSatU, F32, I64) => 0x05,
		(TruncSatS, F64, I64) => 0x06,
		(TruncSatU, F64, I64) => 0x07,
		_ => unreachable!("a saturating truncation from a float to an integer"),
	}
}

fn load_opcode(access: mir::LoadAccess) -> Opcode {
	use mir::LoadAccess as L;
	match access {
		L::I8S => Opcode::I32Load8S,
		L::I8U => Opcode::I32Load8U,
		L::I16S => Opcode::I32Load16S,
		L::I16U => Opcode::I32Load16U,
		L::I32 => Opcode::I32Load,
		L::I64 => Opcode::I64Load,
		L::F32 => Opcode::F32Load,
		L::F64 => Opcode::F64Load,
		L::V128 { .. } => unreachable!("a `v128.load` has a prefixed opcode"),
	}
}

fn store_opcode(access: mir::StoreAccess) -> Opcode {
	use mir::StoreAccess as S;
	match access {
		S::I8 => Opcode::I32Store8,
		S::I16 => Opcode::I32Store16,
		S::I32 => Opcode::I32Store,
		S::I64 => Opcode::I64Store,
		S::F32 => Opcode::F32Store,
		S::F64 => Opcode::F64Store,
		S::V128 { .. } => {
			unreachable!("a `v128.store` has a prefixed opcode")
		}
	}
}

impl Encode for i32 {
	fn encode(&self, sink: &mut Vec<u8>) {
		let (value, pos) = leb128fmt::encode_s32(*self).unwrap();
		sink.extend_from_slice(&value[..pos]);
	}
}

impl Encode for i64 {
	fn encode(&self, sink: &mut Vec<u8>) {
		let (value, pos) = leb128fmt::encode_s64(*self).unwrap();
		sink.extend_from_slice(&value[..pos]);
	}
}

impl Encode for f32 {
	fn encode(&self, sink: &mut Vec<u8>) {
		sink.extend_from_slice(&self.to_le_bytes());
	}
}

impl Encode for f64 {
	fn encode(&self, sink: &mut Vec<u8>) {
		sink.extend_from_slice(&self.to_le_bytes());
	}
}

impl Encode for u32 {
	fn encode(&self, sink: &mut Vec<u8>) {
		let (value, pos) = leb128fmt::encode_u32(*self).unwrap();
		sink.extend_from_slice(&value[..pos]);
	}
}

impl Encode for u64 {
	fn encode(&self, sink: &mut Vec<u8>) {
		let (value, pos) = leb128fmt::encode_u64(*self).unwrap();
		sink.extend_from_slice(&value[..pos]);
	}
}

impl Encode for ScalarType {
	fn encode(&self, sink: &mut Vec<u8>) {
		let opcode = match self {
			ScalarType::I32 => 0x7F,
			ScalarType::I64 => 0x7E,
			ScalarType::F32 => 0x7D,
			ScalarType::F64 => 0x7C,
			ScalarType::V128 => 0x7B,
		};

		sink.push(opcode);
	}
}

impl Encode for FunctionSignature {
	fn encode(&self, sink: &mut Vec<u8>) {
		sink.push(0x60); // Function type

		let param_count = self.param_count as u32;
		param_count.encode(sink);
		for param in self.params() {
			param.encode(sink);
		}

		let result_count = (self.param_results.len() - self.param_count) as u32;
		result_count.encode(sink);
		for result in self.results().iter() {
			result.encode(sink);
		}
	}
}

impl Encode for TypeSection {
	fn encode(&self, sink: &mut Vec<u8>) {
		sink.push(SectionId::Type as u8);

		let mut section_sink: Vec<u8> = Vec::new();
		(self.signatures.len() as u32).encode(&mut section_sink);
		for signature in &self.signatures {
			signature.encode(&mut section_sink);
		}

		(section_sink.len() as u32).encode(sink);
		sink.extend_from_slice(&section_sink);
	}
}

impl Encode for ImportSection {
	fn encode(&self, sink: &mut Vec<u8>) {
		sink.push(SectionId::Import as u8);

		let mut section_sink: Vec<u8> = Vec::new();
		(self.imports.len() as u32).encode(&mut section_sink);
		for import in &self.imports {
			// Module name
			(import.module.len() as u32).encode(&mut section_sink);
			section_sink.extend_from_slice(import.module.as_bytes());

			// Import name
			(import.name.len() as u32).encode(&mut section_sink);
			section_sink.extend_from_slice(import.name.as_bytes());

			// Import description
			match &import.desc {
				ImportDesc::Function { signature_index } => {
					section_sink.push(0x00); // Function import kind
					signature_index.0.encode(&mut section_sink);
				}
				ImportDesc::Global { ty, mutability } => {
					section_sink.push(0x03); // Global import kind
					ty.encode(&mut section_sink);
					match mutability {
						Mutability::Immutable => section_sink.push(0x00),
						Mutability::Mutable => section_sink.push(0x01),
					}
				}
				ImportDesc::Memory { memory } => {
					section_sink.push(0x02); // Memory import kind
					memory.encode(&mut section_sink);
				}
			}
		}

		(section_sink.len() as u32).encode(sink);
		sink.extend_from_slice(&section_sink);
	}
}

impl Encode for FunctionSection {
	fn encode(&self, sink: &mut Vec<u8>) {
		sink.push(SectionId::Function as u8);

		let mut section_sink: Vec<u8> = Vec::new();
		let size = self.types.len() as u32;
		size.encode(&mut section_sink);
		for type_index in &self.types {
			type_index.0.encode(&mut section_sink);
		}

		let section_size = section_sink.len() as u32;
		section_size.encode(sink);
		sink.extend_from_slice(&section_sink);
	}
}

#[repr(u8)]
enum ExportKind {
	Function = 0x00,
	_Table = 0x01,
	Memory = 0x02,
	Global = 0x03,
}

impl Encode for ExportItem {
	fn encode(&self, sink: &mut Vec<u8>) {
		match self {
			ExportItem::Function { name, func_index } => {
				(name.len() as u32).encode(sink);
				sink.extend_from_slice(name.as_bytes());
				sink.push(ExportKind::Function as u8);
				func_index.0.encode(sink);
			}
			ExportItem::Global { name, global_index } => {
				(name.len() as u32).encode(sink);
				sink.extend_from_slice(name.as_bytes());
				sink.push(ExportKind::Global as u8);
				global_index.0.encode(sink);
			}
			ExportItem::Memory { name, memory_index } => {
				(name.len() as u32).encode(sink);
				sink.extend_from_slice(name.as_bytes());
				sink.push(ExportKind::Memory as u8);
				memory_index.encode(sink);
			}
		}
	}
}

impl Encode for ExportSection {
	fn encode(&self, sink: &mut Vec<u8>) {
		sink.push(SectionId::Export as u8);

		let mut section_sink: Vec<u8> = Vec::new();
		let export_count = self.items.len() as u32;
		export_count.encode(&mut section_sink);
		for item in &self.items {
			item.encode(&mut section_sink);
		}

		let section_size = section_sink.len() as u32;
		section_size.encode(sink);
		sink.extend_from_slice(&section_sink);
	}
}

impl Encode for Global {
	fn encode(&self, sink: &mut Vec<u8>) {
		self.ty.encode(sink);
		sink.push(match self.mutability {
			Mutability::Immutable => 0x00,
			Mutability::Mutable => 0x01,
		});

		match self.value {
			wasm::Instruction::I32Const(value) => {
				sink.push(Opcode::I32Const as u8);
				value.encode(sink);
			}
			wasm::Instruction::F32Const(value) => {
				sink.push(Opcode::F32Const as u8);
				value.encode(sink);
			}
			wasm::Instruction::I64Const(value) => {
				sink.push(Opcode::I64Const as u8);
				value.encode(sink);
			}
			wasm::Instruction::F64Const(value) => {
				sink.push(Opcode::F64Const as u8);
				value.encode(sink);
			}
			_ => unreachable!(),
		}
		sink.push(Opcode::End as u8);
	}
}

impl Encode for GlobalSection {
	fn encode(&self, sink: &mut Vec<u8>) {
		sink.push(SectionId::Global as u8);

		let mut section_sink: Vec<u8> = Vec::new();
		let global_count = self.globals.len() as u32;
		global_count.encode(&mut section_sink);
		for global in &self.globals {
			global.encode(&mut section_sink);
		}

		let section_size = section_sink.len() as u32;
		section_size.encode(sink);
		sink.extend_from_slice(&section_sink);
	}
}

impl Encode for StartSection {
	fn encode(&self, sink: &mut Vec<u8>) {
		// TODO: maybe encode it without intermediate vec?
		sink.push(SectionId::Start as u8);
		let mut section_sink: Vec<u8> = Vec::new();
		self.func_index.encode(&mut section_sink);
		(section_sink.len() as u32).encode(sink);
		sink.extend_from_slice(&section_sink);
	}
}

impl FunctionBody {
	fn encode(
		&self,
		sink: &mut Vec<u8>,
		module: &WasmModule,
		func_index: FuncIndex,
	) {
		let type_index = module.functions.types[func_index.0 as usize];
		let param_count =
			module.types.signatures[type_index.0 as usize].param_count;
		let locals = &self.locals[param_count..];
		let groups = || locals.chunk_by(|a, b| a.ty == b.ty);
		let encoded_size = |value| leb128fmt::encode_u32(value).unwrap().1;
		let mut group_count = 0u32;
		let mut declarations_size = 0;
		for group in groups() {
			group_count += 1;
			// A local group is a LEB128 count and one scalar-type byte.
			declarations_size += encoded_size(group.len() as u32) + 1;
		}
		// Compute the prefix before writing, instead of assembling and
		// copying a temporary body. Instructions are already encoded.
		let body_size = encoded_size(group_count)
			+ declarations_size
			+ self.expressions.len()
			+ 1; // final `end`
		(body_size as u32).encode(sink);
		group_count.encode(sink);
		for group in groups() {
			(group.len() as u32).encode(sink);
			group[0].ty.encode(sink);
		}
		sink.extend_from_slice(&self.expressions);
		sink.push(Opcode::End as u8);
	}
}

trait ContextEncode {
	fn encode(&self, sink: &mut Vec<u8>, module: &WasmModule);
}

impl ContextEncode for CodeSection {
	fn encode(&self, sink: &mut Vec<u8>, module: &WasmModule) {
		sink.push(SectionId::Code as u8);

		let mut section_sink: Vec<u8> = Vec::new();
		let function_count = self.functions.len() as u32;
		function_count.encode(&mut section_sink);
		for (index, func) in self.functions.iter().enumerate() {
			func.encode(&mut section_sink, module, FuncIndex(index as u32));
		}

		let section_size = section_sink.len() as u32;
		section_size.encode(sink);
		sink.extend_from_slice(&section_sink);
	}
}

impl Encode for RefType {
	fn encode(&self, sink: &mut Vec<u8>) {
		let ref_type = match self {
			RefType::FuncRef => 0x70,
			RefType::ExternRef => 0x6F,
		};
		sink.push(ref_type);
	}
}

impl Encode for ResizableLimits {
	fn encode(&self, sink: &mut Vec<u8>) {
		match self {
			ResizableLimits::Initial(initial) => {
				sink.push(0x00);
				initial.encode(sink);
			}
			ResizableLimits::InitialAndMax { initial, maximum } => {
				sink.push(0x01);
				initial.encode(sink);
				maximum.encode(sink);
			}
		}
	}
}

impl Encode for TableType {
	fn encode(&self, sink: &mut Vec<u8>) {
		self.ty.encode(sink);
		self.limits.encode(sink);
	}
}

impl Encode for TableSection {
	fn encode(&self, sink: &mut Vec<u8>) {
		sink.push(SectionId::Table as u8);

		let mut section_sink: Vec<u8> = Vec::new();
		let table_count = self.tables.len() as u32;
		table_count.encode(&mut section_sink);
		for table in &self.tables {
			table.encode(&mut section_sink);
		}

		let section_size = section_sink.len() as u32;
		section_size.encode(sink);
		sink.extend_from_slice(&section_sink);
	}
}

impl Encode for ElementSegment {
	fn encode(&self, sink: &mut Vec<u8>) {
		self.table_index.0.encode(sink);
		sink.push(Opcode::I32Const as u8);
		self.offset.encode(sink);
		sink.push(Opcode::End as u8);

		let indicies_count = self.indices.len() as u32;
		indicies_count.encode(sink);
		for index in self.indices.iter().copied() {
			index.0.encode(sink);
		}
	}
}

impl Encode for ElementSection {
	fn encode(&self, sink: &mut Vec<u8>) {
		sink.push(SectionId::Element as u8);

		let mut section_sink: Vec<u8> = Vec::new();
		let segment_count = self.segments.len() as u32;
		segment_count.encode(&mut section_sink);
		for segment in &self.segments {
			segment.encode(&mut section_sink);
		}

		let section_size = section_sink.len() as u32;
		section_size.encode(sink);
		sink.extend_from_slice(&section_sink);
	}
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct DataSection {
	pub segments: Box<[DataSegment]>,
}

impl Encode for DataSection {
	fn encode(&self, sink: &mut Vec<u8>) {
		sink.push(SectionId::Data as u8);

		let mut content = Vec::new();
		(self.segments.len() as u32).encode(&mut content);
		for segment in self.segments.iter() {
			segment.encode(&mut content);
		}

		(content.len() as u32).encode(sink);
		sink.extend_from_slice(&content);
	}
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct DataSegment {
	pub memory_index: u32,
	pub offset: u32,
	/// Width of the target memory: the offset init expression must be an
	/// `i64.const` for a 64-bit memory, `i32.const` otherwise.
	pub memory_kind: mir::MemoryKind,
	pub bytes: Box<[u8]>,
}

impl Encode for DataSegment {
	fn encode(&self, sink: &mut Vec<u8>) {
		// Segment flags: 0 = active in memory 0; 2 = active with an
		// explicit memory index (multi-memory). Never emit flags 2 for
		// memory 0 so single-memory modules stay extension-free.
		if self.memory_index == 0 {
			0u32.encode(sink);
		} else {
			2u32.encode(sink);
			self.memory_index.encode(sink);
		}
		// offset is encoded as a const init expr followed by end opcode
		match self.memory_kind {
			mir::MemoryKind::Memory32 => {
				sink.push(Opcode::I32Const as u8);
				(self.offset as i32).encode(sink);
			}
			mir::MemoryKind::Memory64 => {
				sink.push(Opcode::I64Const as u8);
				(self.offset as i64).encode(sink);
			}
		}
		sink.push(Opcode::End as u8);
		(self.bytes.len() as u32).encode(sink);
		sink.extend_from_slice(&self.bytes);
	}
}

#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct MemorySection {
	pub memories: Box<[Memory]>,
}

#[derive(Clone, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct Memory {
	pub limits: MemoryLimits,
	pub kind: mir::MemoryKind,
}

#[derive(Clone, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub enum MemoryLimits {
	Unbounded { initial_pages: u64 },
	Bounded { initial_pages: u64, max_pages: u64 },
}

/// `info`'s Wasm memory type, at least `required_pages` large.
///
/// `min_pages`/`max_pages` are hints, not obligations: just like `initial`
/// gets bumped above a too-small `min_pages`, `max_pages` gets bumped above
/// `initial` when it would otherwise be violated, rather than emitting an
/// `initial > max` module (invalid per spec).
fn memory_type(info: &mir::MemoryInfo, required_pages: u32) -> Memory {
	let initial = info.min_pages.unwrap_or(0).max(u64::from(required_pages));
	Memory {
		limits: match info.max_pages {
			Some(max) => MemoryLimits::Bounded {
				initial_pages: initial,
				max_pages: max.max(initial),
			},
			None => MemoryLimits::Unbounded {
				initial_pages: initial,
			},
		},
		kind: info.kind,
	}
}

impl Encode for MemorySection {
	fn encode(&self, sink: &mut Vec<u8>) {
		sink.push(SectionId::Memory as u8);

		let mut content = Vec::new();
		(self.memories.len() as u32).encode(&mut content);
		for memory in self.memories.iter() {
			memory.encode(&mut content);
		}

		(content.len() as u32).encode(sink);
		sink.extend_from_slice(&content);
	}
}

impl Encode for Memory {
	fn encode(&self, sink: &mut Vec<u8>) {
		// Limits flags byte: bit 0 = has max, bit 2 = 64-bit address space.
		let memory64 = match self.kind {
			mir::MemoryKind::Memory32 => 0x00,
			mir::MemoryKind::Memory64 => 0x04,
		};
		match &self.limits {
			MemoryLimits::Unbounded { initial_pages } => {
				sink.push(memory64);
				initial_pages.encode(sink);
			}
			MemoryLimits::Bounded {
				initial_pages,
				max_pages,
			} => {
				sink.push(0x01 | memory64);
				initial_pages.encode(sink);
				max_pages.encode(sink);
			}
		}
	}
}

impl WasmModule {
	pub fn encode(&self) -> Vec<u8> {
		let mut sink = [
			0x00, 0x61, 0x73, 0x6D, // Magic
			0x01, 0x00, 0x00, 0x00, // Version
		]
		.to_vec();

		if !self.types.signatures.is_empty() {
			self.types.encode(&mut sink);
		}
		if !self.imports.imports.is_empty() {
			self.imports.encode(&mut sink);
		}
		if !self.functions.types.is_empty() {
			self.functions.encode(&mut sink);
		}
		if !self.tables.tables.is_empty() {
			self.tables.encode(&mut sink);
		}
		if !self.memory.memories.is_empty() {
			self.memory.encode(&mut sink);
		}
		if !self.globals.globals.is_empty() {
			self.globals.encode(&mut sink);
		}
		if !self.exports.items.is_empty() {
			self.exports.encode(&mut sink);
		}
		if let Some(ref start) = self.start {
			start.encode(&mut sink);
		}
		if !self.elements.segments.is_empty() {
			self.elements.encode(&mut sink);
		}
		if !self.code.functions.is_empty() {
			self.code.encode(&mut sink, self);
		}
		if !self.data.segments.is_empty() {
			self.data.encode(&mut sink);
		}

		sink
	}
}

// Disconnected from the module graph: `tests.rs` still calls the removed
// `tir::TIR::build` and is kept on disk as a reference corpus for new tests.
// #[cfg(test)]
// mod tests;
