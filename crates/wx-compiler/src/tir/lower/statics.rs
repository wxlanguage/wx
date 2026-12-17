//! Static data: the evaluator's allocations (`Solver::allocations`) as MIR's
//! static entries. An allocation becomes an entry the first time a value
//! lowered here points into it, together with every allocation its
//! relocations reach; entries with the same contents in the same memory are
//! one. Addresses are codegen's, which lays out only the entries something
//! reaches.

use std::hash::BuildHasher;

use hashbrown::HashTable;
use rustc_hash::{FxBuildHasher, FxHashMap};
use smallvec::SmallVec;

use super::{ExprIdx, FunctionState, Lowerer, mir};
use crate::tir::eval::{AddressTarget, AllocIdx};

/// The entries lowering has made, indexed by `StaticEntryId`.
#[derive(Default)]
pub(super) struct StaticData {
	data: mir::StaticData,
	/// Each entry once, by contents.
	lookup: HashTable<mir::StaticEntryId>,
	hasher: FxBuildHasher,
	/// The entry each converted allocation became.
	of_allocation: FxHashMap<AllocIdx, mir::StaticEntryId>,
}

impl StaticData {
	/// `entry`'s id: an existing entry's if one has the same contents.
	fn intern(
		&mut self,
		memory: mir::MemoryId,
		align: u32,
		bytes: &[u8],
		relocations: &[mir::Relocation],
	) -> mir::StaticEntryId {
		let key = (memory, align, bytes, relocations);
		let hash = self.hasher.hash_one(key);
		let data = &self.data;
		if let Some(&id) = self.lookup.find(hash, |&id| {
			let existing = data.entry(id);
			(
				existing.memory,
				existing.align,
				data.bytes(id),
				data.relocations(id),
			) == key
		}) {
			return id;
		}
		let id = self.data.push(
			memory,
			align,
			bytes.iter().copied(),
			relocations.iter().copied(),
		);
		let (data, hasher) = (&self.data, &self.hasher);
		self.lookup.insert_unique(hash, id, |&id| {
			let entry = data.entry(id);
			hasher.hash_one((
				entry.memory,
				entry.align,
				data.bytes(id),
				data.relocations(id),
			))
		});
		id
	}

	pub(super) fn finish(self) -> mir::StaticData {
		self.data
	}
}

impl Lowerer<'_> {
	/// A piece of static data in `state`'s body (a literal, or a constant
	/// holding data, placed): its value for the instance, a pointer to its
	/// data. Its evaluation's failure is reported by the query.
	pub(super) fn lower_static(
		&mut self,
		state: &mut FunctionState,
		expr: ExprIdx,
		ty: mir::ValueType,
	) -> Result<mir::ExprId, ()> {
		let value = (self.sema)
			.static_value(
				self.strings,
				state.instance.function,
				&state.args,
				expr,
			)
			.ok_or(())?
			.to_vec();
		Ok(self.materialize_constant(state, ty, &value))
	}

	/// The static entry `alloc` is, converted with every allocation its
	/// relocations point into. An allocation only points into ones made
	/// before it, so this recursion ends.
	pub(super) fn static_entry(
		&mut self,
		alloc: AllocIdx,
	) -> mir::StaticEntryId {
		if let Some(&id) = self.statics.of_allocation.get(&alloc) {
			return id;
		}
		let (memory, align, targets) = {
			let allocation = &self.sema.solver.allocations[usize::from(alloc)];
			(
				allocation.memory,
				allocation.align,
				allocation.relocations.clone(),
			)
		};
		let relocations: SmallVec<[mir::Relocation; 4]> = (targets.iter())
			.map(|&(offset, target)| mir::Relocation {
				offset,
				target: match target {
					AddressTarget::Allocation(alloc) => {
						mir::AddressTarget::Entry(self.static_entry(alloc))
					}
					AddressTarget::DataEnd(memory) => {
						mir::AddressTarget::DataEnd(self.memory(memory))
					}
				},
			})
			.collect();
		let memory = self.memory(memory);
		let bytes = &self.sema.solver.allocations[usize::from(alloc)].bytes;
		let id = self.statics.intern(memory, align, bytes, &relocations);
		self.statics.of_allocation.insert(alloc, id);
		id
	}
}
