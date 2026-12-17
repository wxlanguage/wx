//! Interprocedural dead parameter/return-slot elimination and uniform constant
//! argument/return propagation for internal defined functions.
//!
//! Because MIR currently has only direct `Call` nodes (no indirect calls or
//! function tables), every call site of a non-exported, non-start defined
//! function is statically known. Each round runs four explicit stages:
//!
//! 1. [`ModuleGraph::build`]: classify functions, build graphs for reachable
//!    definitions, and index call sites and returns in flat CSR tables.
//! 2. [`Demand::collect`]: module-wide least fixed point of live nodes,
//!    parameters, and return slots (its worklist expires as soon as it returns).
//! 3. [`SignaturePlan::refine_constants`] + [`SignaturePlan::pack`]: upgrade
//!    uniform constant parameters/returns and assign dense kept indices.
//! 4. [`apply_plan`]: intern narrowed signatures, rewrite dirty graphs, and
//!    re-optimize functions that received substituted constants.

use super::function::replace_from_graph;
use super::{Effect, EffectId, Function, NodeId, NodeKind, Reachability, Run};
use crate::mir::references::Reference;
use crate::mir::{FunctionId, Item, MIR, ValueType};
use crate::wasm::ScalarType;

pub fn run(mir: &mut MIR, mut reached: Reachability) -> Reachability {
	let mut cache = GraphCache::new(mir.functions.len());
	let mut any_changed = false;

	while let Some(module) = ModuleGraph::build(mir, &reached, &mut cache) {
		let mut plan = Demand::collect(&module);
		plan.refine_constants(&module);
		if !plan.pack(&module) {
			break;
		}
		let index = module.into_index();
		any_changed = true;
		let any_substituted = apply_plan(mir, &mut cache, &index, &plan);
		if !any_substituted {
			break;
		}
		reached = Reachability::collect(mir);
	}

	for (id, graph) in cache.dirty() {
		replace_from_graph(mir, id, graph);
	}
	if any_changed {
		Reachability::collect(mir)
	} else {
		reached
	}
}

/// Lifecycle of one function's entry in [`GraphCache`].
#[derive(Clone, Copy)]
enum GraphSlot {
	/// Not built yet, or inactive in the current round.
	Empty,
	/// Matches `mir.code(id)` as currently stored; payload indexes
	/// `GraphCache::graphs`.
	Clean(u32),
	/// Rewritten in place (slots pruned); `mir.code(id)` still holds the
	/// previous body and must be emitted before returning.
	Dirty(u32),
}

impl GraphSlot {
	fn index(self) -> Option<usize> {
		match self {
			Self::Empty => None,
			Self::Clean(index) | Self::Dirty(index) => Some(index as usize),
		}
	}
}

/// Dense cache of built function graphs paired with a compact per-function
/// state table, keeping state scans cache-friendly and avoiding `Empty` holes
/// in the [`Function`] array.
struct GraphCache {
	slots: Vec<GraphSlot>,
	graphs: Vec<Function>,
}

impl GraphCache {
	fn new(function_count: usize) -> Self {
		Self {
			slots: vec![GraphSlot::Empty; function_count],
			graphs: Vec::new(),
		}
	}

	fn contains(&self, id: FunctionId) -> bool {
		!matches!(self.slots[usize::from(id)], GraphSlot::Empty)
	}

	fn reserve_exact(&mut self, additional: usize) {
		self.graphs.reserve_exact(additional);
	}

	fn get(&self, id: FunctionId) -> Option<&Function> {
		self.slots[usize::from(id)]
			.index()
			.map(|index| &self.graphs[index])
	}

	fn get_mut(&mut self, id: FunctionId) -> Option<&mut Function> {
		self.slots[usize::from(id)]
			.index()
			.map(|index| &mut self.graphs[index])
	}

	fn get_or_insert_clean(
		&mut self,
		id: FunctionId,
		build: impl FnOnce() -> Function,
	) -> &Function {
		let slot = &mut self.slots[usize::from(id)];
		let index = match slot.index() {
			Some(index) => index,
			None => {
				let index = self.graphs.len();
				self.graphs.push(build());
				*slot = GraphSlot::Clean(u32::try_from(index).unwrap());
				index
			}
		};
		&self.graphs[index]
	}

	fn clear(&mut self, id: FunctionId) {
		self.slots[usize::from(id)] = GraphSlot::Empty;
	}

	fn replace_clean(&mut self, id: FunctionId, graph: Function) {
		let slot = &mut self.slots[usize::from(id)];
		match slot.index() {
			Some(index) => {
				self.graphs[index] = graph;
				*slot = GraphSlot::Clean(index as u32);
			}
			None => {
				let index = self.graphs.len();
				self.graphs.push(graph);
				*slot = GraphSlot::Clean(u32::try_from(index).unwrap());
			}
		}
	}

	fn mark_dirty(&mut self, id: FunctionId) {
		let slot = &mut self.slots[usize::from(id)];
		if let GraphSlot::Clean(index) = *slot {
			*slot = GraphSlot::Dirty(index);
		}
	}

	fn iter(&self) -> impl Iterator<Item = (FunctionId, &Function)> {
		self.slots.iter().enumerate().filter_map(|(fn_idx, slot)| {
			let index = slot.index()?;
			Some((FunctionId::new(fn_idx as u32), &self.graphs[index]))
		})
	}

	fn dirty(&self) -> impl Iterator<Item = (FunctionId, &Function)> {
		self.slots.iter().enumerate().filter_map(|(fn_idx, slot)| {
			let GraphSlot::Dirty(index) = *slot else {
				return None;
			};
			Some((FunctionId::new(fn_idx as u32), &self.graphs[index as usize]))
		})
	}
}

/// A function's role in one pruning round.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
	/// Unreachable or imported: no graph is built.
	Inactive,
	/// Reachable and defined, but its signature cannot change (export or start).
	Fixed,
	/// Reachable, defined, and internal: its signature may narrow.
	Prunable,
}

#[derive(Clone, Copy)]
struct CallSite {
	caller: FunctionId,
	effect: EffectId,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Constant {
	kind: NodeKind,
	ty: ScalarType,
}

fn merge_constant(
	acc: &mut Option<Constant>,
	constant: Constant,
) -> Option<()> {
	match *acc {
		None => {
			*acc = Some(constant);
			Some(())
		}
		Some(existing) if existing == constant => Some(()),
		Some(_) => None,
	}
}

/// The fate of one scalar parameter or return slot of a prunable function.
#[derive(Clone, Copy, PartialEq, Eq)]
enum SlotPlan {
	/// Never read anywhere; dropped from the signature.
	Dead,
	/// Uniform constant at every call site (param) or return (result); dropped
	/// from the signature and substituted in place.
	Constant(Constant),
	/// Retained in the narrowed signature at this new index.
	Keep(u32),
}

impl SlotPlan {
	fn is_kept(self) -> bool {
		matches!(self, Self::Keep(_))
	}
}

#[derive(Clone, Copy, Default)]
struct FunctionChanges {
	params: bool,
	results: bool,
	/// At least one callee called by this function changed its signature.
	calls: bool,
}

impl FunctionChanges {
	fn signature_changed(self) -> bool {
		self.params || self.results
	}

	fn needs_rewrite(self) -> bool {
		self.params || self.results || self.calls
	}
}

/// Per-function slice bounds into [`ModuleGraph`] and [`SignaturePlan`] flat
/// tables.
#[derive(Clone, Copy)]
struct FunctionMeta {
	role: Role,
	params: Run,
	results: Run,
	calls: Run,
	returns: Run,
	nodes: Run,
}

impl FunctionMeta {
	const EMPTY: Self = Self {
		role: Role::Inactive,
		params: Run::EMPTY,
		results: Run::EMPTY,
		calls: Run::EMPTY,
		returns: Run::EMPTY,
		nodes: Run::EMPTY,
	};
}

/// Lightweight per-round CSR index over the active function graphs.
struct ModuleIndex {
	meta: Vec<FunctionMeta>,
	callee_calls: Vec<CallSite>,
	return_effects: Vec<EffectId>,
	total_params: usize,
	total_results: usize,
	total_nodes: usize,
}

impl ModuleIndex {
	fn function_count(&self) -> usize {
		self.meta.len()
	}

	fn meta(&self, id: FunctionId) -> FunctionMeta {
		self.meta[usize::from(id)]
	}

	fn is_prunable(&self, id: FunctionId) -> bool {
		self.meta(id).role == Role::Prunable
	}

	fn call_sites(&self, callee: FunctionId) -> &[CallSite] {
		&self.callee_calls[self.meta(callee).calls.range()]
	}

	fn return_effects(&self, id: FunctionId) -> &[EffectId] {
		&self.return_effects[self.meta(id).returns.range()]
	}

	fn active_ids(&self) -> impl Iterator<Item = FunctionId> + '_ {
		self.meta.iter().enumerate().filter_map(|(index, entry)| {
			(entry.role != Role::Inactive)
				.then_some(FunctionId::new(index as u32))
		})
	}

	fn prunable_ids(&self) -> impl Iterator<Item = FunctionId> + '_ {
		self.meta.iter().enumerate().filter_map(|(index, entry)| {
			(entry.role == Role::Prunable)
				.then_some(FunctionId::new(index as u32))
		})
	}
}

/// Immutable structural view of the reachable defined functions for one round,
/// borrowing the cached graphs owned by [`run`] alongside a fresh [`ModuleIndex`].
struct ModuleGraph<'a> {
	cache: &'a GraphCache,
	index: ModuleIndex,
}

impl<'a> ModuleGraph<'a> {
	fn build(
		mir: &MIR,
		reached: &Reachability,
		cache: &'a mut GraphCache,
	) -> Option<Self> {
		let count = mir.functions.len();
		let mut meta = vec![FunctionMeta::EMPTY; count];

		for (index, entry) in meta.iter_mut().enumerate() {
			let id = FunctionId::new(index as u32);
			if reached.is_reachable(Reference::Item(Item::Function(id)))
				&& mir.function(id).is_defined()
			{
				entry.role = Role::Prunable;
			}
		}
		for export in &mir.exports {
			if let Item::Function(id) = export.item
				&& meta[usize::from(id)].role == Role::Prunable
			{
				meta[usize::from(id)].role = Role::Fixed;
			}
		}
		if let Some(start) = mir.start_function
			&& meta[usize::from(start)].role == Role::Prunable
		{
			meta[usize::from(start)].role = Role::Fixed;
		}
		if !meta.iter().any(|entry| entry.role == Role::Prunable) {
			return None;
		}
		// A `Fixed` function that calls no `Prunable` function cannot affect
		// or be affected by pruning, so skip building its graph.
		for index in 0..count {
			if meta[index].role != Role::Fixed {
				continue;
			}
			let id = FunctionId::new(index as u32);
			let calls_prunable = match cache.get(id) {
				Some(graph) => graph.effects.iter().any(|effect| {
					matches!(
						*effect,
						Effect::Call { function, .. }
							if meta[usize::from(function)].role == Role::Prunable
					)
				}),
				None => mir.code(id).callees().any(|callee| {
					meta[usize::from(callee)].role == Role::Prunable
				}),
			};
			if !calls_prunable {
				meta[index].role = Role::Inactive;
			}
		}

		let missing = meta
			.iter()
			.enumerate()
			.filter(|&(index, entry)| {
				entry.role != Role::Inactive
					&& !cache.contains(FunctionId::new(index as u32))
			})
			.count();
		cache.reserve_exact(missing);

		let mut total_params = 0usize;
		let mut total_results = 0usize;
		let mut total_nodes = 0usize;

		for (index, entry) in meta.iter_mut().enumerate() {
			let id = FunctionId::new(index as u32);
			if entry.role == Role::Inactive {
				cache.clear(id);
				continue;
			}
			let graph = cache.get_or_insert_clean(id, || super::build(mir, id));
			let node_end = total_nodes + graph.kinds.len();
			entry.nodes = Run::of(total_nodes, node_end);
			total_nodes = node_end;

			if entry.role == Role::Prunable {
				let sig = mir.functions[index].signature;
				let param_end = total_params + mir.signatures.params(sig).len();
				entry.params = Run::of(total_params, param_end);
				total_params = param_end;

				let result_end =
					total_results + mir.signatures.results(sig).len();
				entry.results = Run::of(total_results, result_end);
				total_results = result_end;
			}
		}

		// Index return effects per prunable function and count call sites per
		// prunable callee in one linear scan.
		let mut call_counts = vec![0usize; count];
		let mut return_effects = Vec::new();
		for index in 0..count {
			let ret_start = return_effects.len();
			if let Some(graph) = cache.get(FunctionId::new(index as u32)) {
				let track_returns = meta[index].role == Role::Prunable;
				for (effect_idx, effect) in graph.effects.iter().enumerate() {
					match *effect {
						Effect::Call { function, .. }
							if meta[usize::from(function)].role
								== Role::Prunable =>
						{
							call_counts[usize::from(function)] += 1;
						}
						Effect::Return { .. } if track_returns => {
							return_effects
								.push(EffectId::new(effect_idx as u32));
						}
						_ => {}
					}
				}
			}
			meta[index].returns = Run::of(ret_start, return_effects.len());
		}

		let mut total_calls = 0usize;
		let mut cursors = Vec::with_capacity(count);
		for (entry, &calls) in meta.iter_mut().zip(&call_counts) {
			cursors.push(total_calls);
			let end = total_calls + calls;
			entry.calls = Run::of(total_calls, end);
			total_calls = end;
		}

		let mut callee_calls = vec![
			CallSite {
				caller: FunctionId::new(0),
				effect: EffectId::new(0),
			};
			total_calls
		];
		for (caller, graph) in cache.iter() {
			for (effect_idx, effect) in graph.effects.iter().enumerate() {
				if let Effect::Call { function, .. } = *effect
					&& meta[usize::from(function)].role == Role::Prunable
				{
					let callee = usize::from(function);
					let slot = cursors[callee];
					cursors[callee] += 1;
					callee_calls[slot] = CallSite {
						caller,
						effect: EffectId::new(effect_idx as u32),
					};
				}
			}
		}

		Some(Self {
			cache,
			index: ModuleIndex {
				meta,
				callee_calls,
				return_effects,
				total_params,
				total_results,
				total_nodes,
			},
		})
	}

	fn into_index(self) -> ModuleIndex {
		self.index
	}

	fn function_count(&self) -> usize {
		self.index.function_count()
	}

	fn meta(&self, id: FunctionId) -> FunctionMeta {
		self.index.meta(id)
	}

	fn is_prunable(&self, id: FunctionId) -> bool {
		self.index.is_prunable(id)
	}

	fn graph(&self, id: FunctionId) -> &Function {
		self.cache.get(id).expect("active function has a graph")
	}

	fn call_sites(&self, callee: FunctionId) -> &[CallSite] {
		self.index.call_sites(callee)
	}

	fn return_effects(&self, id: FunctionId) -> &[EffectId] {
		self.index.return_effects(id)
	}

	fn call_arg(&self, site: CallSite, param_idx: usize) -> NodeId {
		let caller = self.graph(site.caller);
		let Effect::Call { args, .. } =
			caller.effects[usize::from(site.effect)]
		else {
			unreachable!("call site must be a Call effect")
		};
		caller.operands[args.start as usize + param_idx]
	}

	fn return_value(
		&self,
		id: FunctionId,
		effect: EffectId,
		res_idx: usize,
	) -> NodeId {
		let graph = self.graph(id);
		let Effect::Return { values } = graph.effects[usize::from(effect)]
		else {
			unreachable!("return index must be a Return effect")
		};
		graph.operands[values.start as usize + res_idx]
	}

	fn active_ids(&self) -> impl Iterator<Item = FunctionId> + '_ {
		self.index.active_ids()
	}

	fn prunable_ids(&self) -> impl Iterator<Item = FunctionId> + '_ {
		self.index.prunable_ids()
	}
}

/// Short-lived interprocedural demand pass. Its per-node liveness bitset and
/// worklist expire as soon as [`Demand::collect`] returns a [`SignaturePlan`].
struct Demand<'a> {
	module: &'a ModuleGraph<'a>,
	live_nodes: Vec<bool>,
	worklist: Vec<(FunctionId, NodeId)>,
	params: Vec<SlotPlan>,
	results: Vec<SlotPlan>,
}

impl<'a> Demand<'a> {
	fn collect(module: &'a ModuleGraph<'a>) -> SignaturePlan {
		let mut demand = Self {
			module,
			live_nodes: vec![false; module.index.total_nodes],
			worklist: Vec::new(),
			params: vec![SlotPlan::Dead; module.index.total_params],
			results: vec![SlotPlan::Dead; module.index.total_results],
		};
		demand.seed();
		demand.propagate();
		SignaturePlan {
			params: demand.params,
			results: demand.results,
			changes: vec![FunctionChanges::default(); module.function_count()],
		}
	}

	fn mark(&mut self, function: FunctionId, node: NodeId) {
		let resolved = self.module.graph(function).resolve(node);
		let slot = self.module.meta(function).nodes.start as usize
			+ usize::from(resolved);
		if !self.live_nodes[slot] {
			self.live_nodes[slot] = true;
			self.worklist.push((function, resolved));
		}
	}

	/// Seed every effect whose operands are unconditionally demanded. Calls to
	/// prunable callees and returns of prunable functions demand their slots
	/// lazily as callees demand params / callers demand results.
	fn seed(&mut self) {
		for id in self.module.active_ids() {
			let graph = self.module.graph(id);
			let fixed_returns = !self.module.is_prunable(id);
			for (effect_idx, &effect) in graph.effects.iter().enumerate() {
				let effect_id = EffectId::new(effect_idx as u32);
				match effect {
					Effect::Call { function, args } => {
						if !self.module.is_prunable(function) {
							for &arg in &graph.operands[args.range()] {
								self.mark(id, arg);
							}
						}
					}
					Effect::Return { values } => {
						if fixed_returns {
							for &val in &graph.operands[values.range()] {
								self.mark(id, val);
							}
						}
					}
					_ => {
						graph.operands(effect_id, |node| self.mark(id, node));
					}
				}
			}
		}
	}

	fn propagate(&mut self) {
		while let Some((id, node)) = self.worklist.pop() {
			let graph = self.module.graph(id);
			graph.inputs(node, |input, _| self.mark(id, input));

			match graph.kind(node) {
				NodeKind::Param(param_idx) if self.module.is_prunable(id) => {
					let slot = self.module.meta(id).params.start as usize
						+ param_idx as usize;
					if !self.params[slot].is_kept() {
						self.params[slot] = SlotPlan::Keep(u32::MAX);
						for &site in self.module.call_sites(id) {
							let arg =
								self.module.call_arg(site, param_idx as usize);
							self.mark(site.caller, arg);
						}
					}
				}
				NodeKind::Result { effect, index } => {
					if let Effect::Call {
						function: callee, ..
					} = graph.effects[usize::from(effect)]
						&& self.module.is_prunable(callee)
					{
						let slot = self.module.meta(callee).results.start
							as usize
							+ index as usize;
						if !self.results[slot].is_kept() {
							self.results[slot] = SlotPlan::Keep(u32::MAX);
							for &ret_effect in
								self.module.return_effects(callee)
							{
								let val = self.module.return_value(
									callee,
									ret_effect,
									index as usize,
								);
								self.mark(callee, val);
							}
						}
					}
				}
				_ => {}
			}
		}
	}
}

/// Planned per-slot actions for every prunable function in one round.
struct SignaturePlan {
	params: Vec<SlotPlan>,
	results: Vec<SlotPlan>,
	changes: Vec<FunctionChanges>,
}

impl SignaturePlan {
	fn param_plans(&self, index: &ModuleIndex, id: FunctionId) -> &[SlotPlan] {
		&self.params[index.meta(id).params.range()]
	}

	fn result_plans(&self, index: &ModuleIndex, id: FunctionId) -> &[SlotPlan] {
		&self.results[index.meta(id).results.range()]
	}

	fn changes(&self, id: FunctionId) -> FunctionChanges {
		self.changes[usize::from(id)]
	}

	/// Upgrade live parameters whose call sites all pass one identical constant
	/// and live return slots whose returns all produce one identical constant.
	fn refine_constants(&mut self, module: &ModuleGraph) {
		let mut phi_stack = Vec::new();
		let mut seen_phis = Vec::new();

		for id in module.prunable_ids() {
			let meta = module.meta(id);

			for (param_idx, slot) in meta.params.range().enumerate() {
				if !self.params[slot].is_kept() {
					continue;
				}
				if let Some(constant) =
					uniform_param_constant(module, id, param_idx)
				{
					self.params[slot] = SlotPlan::Constant(constant);
				}
			}

			for (res_idx, slot) in meta.results.range().enumerate() {
				if !self.results[slot].is_kept() {
					continue;
				}
				if let Some(constant) = uniform_return_constant(
					module,
					id,
					res_idx,
					&mut phi_stack,
					&mut seen_phis,
				) {
					self.results[slot] = SlotPlan::Constant(constant);
				}
			}
		}
	}

	/// Assign dense sequential indices to kept slots and record which functions
	/// shrank. Returns `true` if at least one signature changed.
	fn pack(&mut self, module: &ModuleGraph) -> bool {
		let mut any_changed = false;
		for id in module.prunable_ids() {
			let meta = module.meta(id);
			let params_changed =
				pack_slots(&mut self.params[meta.params.range()]);
			let results_changed =
				pack_slots(&mut self.results[meta.results.range()]);
			let changes = FunctionChanges {
				params: params_changed,
				results: results_changed,
				calls: self.changes[usize::from(id)].calls,
			};
			self.changes[usize::from(id)] = changes;
			if changes.signature_changed() {
				any_changed = true;
				for &site in module.call_sites(id) {
					self.changes[usize::from(site.caller)].calls = true;
				}
			}
		}
		any_changed
	}
}

fn pack_slots(slots: &mut [SlotPlan]) -> bool {
	let mut next = 0u32;
	for slot in slots.iter_mut() {
		if slot.is_kept() {
			*slot = SlotPlan::Keep(next);
			next += 1;
		}
	}
	(next as usize) < slots.len()
}

/// If every call site of `callee` passes the same constant for `param_idx`
/// (ignoring self-forwarding recursive calls `callee(..., Param(param_idx))`),
/// return that constant.
fn uniform_param_constant(
	module: &ModuleGraph,
	callee: FunctionId,
	param_idx: usize,
) -> Option<Constant> {
	let mut found = None;
	for &site in module.call_sites(callee) {
		let caller_graph = module.graph(site.caller);
		let arg = caller_graph.resolve(module.call_arg(site, param_idx));
		if site.caller == callee
			&& caller_graph.kind(arg) == NodeKind::Param(param_idx as u32)
		{
			continue;
		}
		merge_constant(&mut found, as_constant(caller_graph, arg)?)?;
	}
	found
}

/// If every return path of `callee` produces the same constant in `res_idx`
/// (walking through `Phi` merges and ignoring self-forwarding recursive
/// results), return that constant.
fn uniform_return_constant(
	module: &ModuleGraph,
	callee: FunctionId,
	res_idx: usize,
	phi_stack: &mut Vec<NodeId>,
	seen_phis: &mut Vec<NodeId>,
) -> Option<Constant> {
	let graph = module.graph(callee);
	let mut found = None;
	phi_stack.clear();
	seen_phis.clear();

	for &ret_effect in module.return_effects(callee) {
		phi_stack.push(module.return_value(callee, ret_effect, res_idx));
	}
	while let Some(raw) = phi_stack.pop() {
		let val = graph.resolve(raw);
		match graph.kind(val) {
			NodeKind::Phi { join, column } => {
				if !seen_phis.contains(&val) {
					seen_phis.push(val);
					for row in 0..graph.edges(join) {
						phi_stack.push(graph.row(join, row)[column as usize]);
					}
				}
			}
			NodeKind::Result {
				effect,
				index: slot_idx,
			} if slot_idx as usize == res_idx
				&& matches!(
					graph.effects[usize::from(effect)],
					Effect::Call { function, .. } if function == callee
				) => {}
			_ => merge_constant(&mut found, as_constant(graph, val)?)?,
		}
	}
	found
}

/// Apply `plan` to `mir`, returning `true` if any constant was substituted.
///
/// Functions whose graphs only had slots filtered stay in `cache` as
/// [`GraphSlot::Dirty`] and are emitted once after the fixpoint finishes.
/// Functions that received a substituted constant are emitted, rebuilt (to fold
/// new constants), and re-emitted so the next round's reachability sees folded
/// branches, while keeping the folded graph cached as [`GraphSlot::Clean`].
fn apply_plan(
	mir: &mut MIR,
	cache: &mut GraphCache,
	index: &ModuleIndex,
	plan: &SignaturePlan,
) -> bool {
	update_signatures(mir, index, plan);

	let mut any_substituted = false;
	let mut filtered = Vec::new();
	for fn_idx in 0..index.function_count() {
		let id = FunctionId::new(fn_idx as u32);
		if !plan.changes(id).needs_rewrite() {
			continue;
		}
		let graph = cache.get_mut(id).expect("dirty function has a graph");
		let substituted =
			rewrite_function(graph, id, index, plan, &mut filtered);
		if substituted {
			any_substituted = true;
			replace_from_graph(mir, id, graph);
			let folded = super::build(mir, id);
			replace_from_graph(mir, id, &folded);
			cache.replace_clean(id, folded);
		} else {
			cache.mark_dirty(id);
		}
	}
	any_substituted
}

fn update_signatures(mir: &mut MIR, index: &ModuleIndex, plan: &SignaturePlan) {
	let mut new_params: Vec<ValueType> = Vec::new();
	let mut new_results: Vec<ValueType> = Vec::new();

	for id in index.prunable_ids() {
		if !plan.changes(id).signature_changed() {
			continue;
		}
		let old_sig = mir.function(id).signature;
		new_params.clear();
		for (&ty, &slot) in mir
			.signatures
			.params(old_sig)
			.iter()
			.zip(plan.param_plans(index, id))
		{
			if slot.is_kept() {
				new_params.push(ty);
			}
		}
		new_results.clear();
		for (&ty, &slot) in mir
			.signatures
			.results(old_sig)
			.iter()
			.zip(plan.result_plans(index, id))
		{
			if slot.is_kept() {
				new_results.push(ty);
			}
		}
		mir.functions[usize::from(id)].signature =
			mir.signatures.intern(&new_params, &new_results);
	}
}

/// Rewrite one dirty function's effects and nodes according to `plan`.
/// Returns `true` if any constant was substituted into `graph`.
fn rewrite_function(
	graph: &mut Function,
	id: FunctionId,
	index: &ModuleIndex,
	plan: &SignaturePlan,
	filtered: &mut Vec<NodeId>,
) -> bool {
	let own_changes = plan.changes(id);

	for effect_idx in 0..graph.effects.len() {
		match graph.effects[effect_idx] {
			Effect::Return { values } if own_changes.results => {
				let new_values = filter_operands(
					graph,
					values,
					plan.result_plans(index, id),
					filtered,
				);
				graph.effects[effect_idx] =
					Effect::Return { values: new_values };
			}
			Effect::Call { function, args }
				if plan.changes(function).params =>
			{
				let new_args = filter_operands(
					graph,
					args,
					plan.param_plans(index, function),
					filtered,
				);
				graph.effects[effect_idx] = Effect::Call {
					function,
					args: new_args,
				};
			}
			_ => {}
		}
	}

	let mut substituted = false;
	for node_idx in 0..graph.kinds.len() {
		match graph.kinds[node_idx] {
			NodeKind::Param(param_idx) if own_changes.params => {
				let slot = plan.param_plans(index, id)[param_idx as usize];
				graph.kinds[node_idx] = match slot {
					SlotPlan::Keep(new_idx) => {
						debug_assert_ne!(new_idx, u32::MAX, "unpacked slot");
						NodeKind::Param(new_idx)
					}
					SlotPlan::Constant(constant) => {
						debug_assert_eq!(graph.types[node_idx], constant.ty);
						substituted = true;
						constant.kind
					}
					SlotPlan::Dead => {
						let ty = graph.types[node_idx];
						dead_placeholder(graph, ty)
					}
				};
			}
			NodeKind::Result {
				effect,
				index: res_idx,
			} => {
				if let Effect::Call { function, .. } =
					graph.effects[usize::from(effect)]
					&& plan.changes(function).results
				{
					let slot =
						plan.result_plans(index, function)[res_idx as usize];
					graph.kinds[node_idx] = match slot {
						SlotPlan::Keep(new_idx) => {
							debug_assert_ne!(
								new_idx,
								u32::MAX,
								"unpacked slot"
							);
							NodeKind::Result {
								effect,
								index: new_idx,
							}
						}
						SlotPlan::Constant(constant) => {
							debug_assert_eq!(
								graph.types[node_idx],
								constant.ty
							);
							substituted = true;
							constant.kind
						}
						SlotPlan::Dead => {
							let ty = graph.types[node_idx];
							dead_placeholder(graph, ty)
						}
					};
				}
			}
			_ => {}
		}
	}

	substituted
}

fn filter_operands(
	graph: &mut Function,
	run: Run,
	plans: &[SlotPlan],
	scratch: &mut Vec<NodeId>,
) -> Run {
	scratch.clear();
	for (&operand, &slot) in graph.operands[run.range()].iter().zip(plans) {
		if slot.is_kept() {
			scratch.push(operand);
		}
	}
	graph.push_operands(scratch)
}

fn as_constant(graph: &Function, node: NodeId) -> Option<Constant> {
	let ty = graph.ty(node);
	let kind = match graph.kind(node) {
		NodeKind::Int(v) => {
			if ty == ScalarType::I32 {
				NodeKind::Int(i64::from(v as i32))
			} else {
				NodeKind::Int(v)
			}
		}
		kind @ (NodeKind::Float(_)
		| NodeKind::DataEnd(_)
		| NodeKind::MemoryIndex(_)
		| NodeKind::StaticPointer { .. }) => kind,
		_ => return None,
	};
	Some(Constant { kind, ty })
}

fn dead_placeholder(graph: &mut Function, ty: ScalarType) -> NodeKind {
	match ty {
		ScalarType::I32 | ScalarType::I64 => NodeKind::Int(0),
		ScalarType::F32 | ScalarType::F64 => NodeKind::Float(0),
		// No leaf is a vector: zero splatted.
		ScalarType::V128 => {
			let zero = graph.node(NodeKind::Int(0), ScalarType::I32);
			NodeKind::Splat(crate::mir::Shape::I32x4, zero)
		}
	}
}

#[cfg(test)]
mod tests {
	use crate::backend;
	use crate::mir::{self, FunctionId, Item, MIR, ValueType};
	use crate::testing::DiagnosticView;
	use crate::vfs;

	fn lower_source(source: &str) -> (MIR, crate::ast::StringInterner) {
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
		let unit = builder.build(root);
		let mut sema = crate::tir::check(&unit, &mut strings);
		let mir = crate::tir::lower(&mut sema, &strings).ok();
		DiagnosticView::new("tir", sema.diagnostics(), &unit.files)
			.assert_no_errors();
		(mir.expect("the source lowers"), strings)
	}

	fn exported_id(
		mir: &MIR,
		strings: &crate::ast::StringInterner,
		name: &str,
	) -> FunctionId {
		mir.exports
			.iter()
			.find_map(|export| match export.item {
				Item::Function(id)
					if strings.resolve(export.name) == Some(name) =>
				{
					Some(id)
				}
				_ => None,
			})
			.expect("export exists")
	}

	fn internal_defined_signatures(
		mir: &MIR,
	) -> Vec<(Vec<ValueType>, Vec<ValueType>)> {
		mir.functions_with_ids()
			.filter(|(id, func)| {
				func.is_defined()
					&& !mir
						.exports
						.iter()
						.any(|e| e.item == Item::Function(*id))
					&& mir.start_function != Some(*id)
			})
			.map(|(_, func)| {
				(
					mir.signatures.params(func.signature).to_vec(),
					mir.signatures.results(func.signature).to_vec(),
				)
			})
			.collect()
	}

	#[test]
	fn prunes_dead_params_and_return_slots_through_call_chain() {
		let (mut mir, strings) = lower_source(
			r#"
				struct Big(a: i32, b: i32, c: f32, d: i64);
				struct Triple(x: i32, y: i32, z: i64);

				func leaf(big: Big) -> Triple {
					Triple{ x = big.b + 1, y = big.a * 3, z = big.d + 5 }
				}
				func mid(big: Big) -> Triple {
					leaf(big)
				}
				func entry(a: i32, b: i32, c: f32, d: i64) -> i32 {
					local t = mid(Big{ a, b, c, d });
					t.x
				}
				export { entry as "entry" }
			"#,
		);
		let bytes = backend::emit(&mut mir, &strings, None)
			.expect("backend emits")
			.encode();

		// Both `leaf` and `mid` shrink from (i32, i32, f32, i64) -> (i32, i32, i64)
		// down to (i32) -> (i32).
		let sigs = internal_defined_signatures(&mir);
		assert_eq!(sigs.len(), 2);
		for (params, results) in sigs {
			assert_eq!(params, vec![ValueType::I32]);
			assert_eq!(results, vec![ValueType::I32]);
		}
		// Exported signature is preserved verbatim.
		let entry = exported_id(&mir, &strings, "entry");
		assert_eq!(
			mir.signatures.params(mir.function(entry).signature),
			&[
				ValueType::I32,
				ValueType::I32,
				ValueType::F32,
				ValueType::I64
			]
		);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		let f = instance
			.get_typed_func::<(i32, i32, f32, i64), i32>(&mut store, "entry")
			.unwrap();
		assert_eq!(f.call(&mut store, (10, 41, 1.5, 99)).unwrap(), 42);
	}

	#[test]
	fn prunes_all_return_slots_to_unit_while_keeping_side_effects() {
		let (mut mir, strings) = lower_source(
			r#"
				struct Pair(a: i32, b: i32);
				global mut counter: i32 = 0;

				func bump_and_pair(delta: i32, unused: i32) -> Pair {
					counter.set(counter.get() + delta);
					Pair{ a = counter.get(), b = unused + 1 }
				}
				func run(x: i32) -> i32 {
					_ = bump_and_pair(x, x * 2);
					counter.get()
				}
				export { run as "run" }
			"#,
		);
		let bytes = backend::emit(&mut mir, &strings, None)
			.expect("backend emits")
			.encode();

		// `bump_and_pair` shrank from (i32, i32) -> (i32, i32) to (i32) -> ().
		let run_id = exported_id(&mir, &strings, "run");
		let bump_id = mir
			.code(run_id)
			.callees()
			.next()
			.expect("run calls bump_and_pair");
		let bump_sig = mir.function(bump_id).signature;
		assert_eq!(mir.signatures.params(bump_sig), &[ValueType::I32]);
		assert_eq!(mir.signatures.results(bump_sig), &[]);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 7).unwrap(), 7);
		assert_eq!(run.call(&mut store, 5).unwrap(), 12);
	}

	#[test]
	fn preserves_side_effects_and_traps_of_dropped_call_arguments() {
		let (mut mir, strings) = lower_source(
			r#"
				global mut log: i32 = 0;

				func record(tag: i32) -> i32 {
					log.set(log.get() * 10 + tag);
					tag
				}
				func keep_first(a: i32, b: i32) -> i32 {
					a
				}
				func run(d: i32) -> i32 {
					local kept = keep_first(record(1), record(2) + (10 / d));
					log.get() * 100 + kept
				}
				export { run as "run" }
			"#,
		);
		let bytes = backend::emit(&mut mir, &strings, None)
			.expect("backend emits")
			.encode();

		// `keep_first` drops its second parameter, while `record(2)` and `10 / d`
		// remain side-effecting / trapping effects in `run`.
		let sigs = internal_defined_signatures(&mir);
		assert!(
			sigs.contains(&(vec![ValueType::I32], vec![ValueType::I32])),
			"expected keep_first to shrink to (i32) -> (i32), got {sigs:?}"
		);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		// Both record(1) and record(2) ran in order: log == 12, kept == 1.
		assert_eq!(run.call(&mut store, 2).unwrap(), 1201);
		// Division by zero in the dropped argument must still trap.
		assert!(run.call(&mut store, 0).is_err());
	}

	#[test]
	fn eliminates_cyclic_dead_params_and_returns_in_mutual_recursion() {
		let (mut mir, strings) = lower_source(
			r#"
				struct Out(val: i32, dead: i32);

				func even(n: i32, dead: i32) -> Out {
					if (n == 0) {
						Out{ val = 1, dead = dead }
					} else {
						odd(n - 1, dead + 1)
					}
				}
				func odd(n: i32, dead: i32) -> Out {
					if (n == 0) {
						Out{ val = 0, dead = dead }
					} else {
						even(n - 1, dead + 2)
					}
				}
				func is_even(n: i32) -> i32 {
					even(n, 99).val
				}
				export { is_even as "is_even" }
			"#,
		);
		let bytes = backend::emit(&mut mir, &strings, None)
			.expect("backend emits")
			.encode();

		let sigs = internal_defined_signatures(&mir);
		assert_eq!(
			sigs,
			vec![
				(vec![ValueType::I32], vec![ValueType::I32]),
				(vec![ValueType::I32], vec![ValueType::I32]),
			]
		);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		let f = instance
			.get_typed_func::<i32, i32>(&mut store, "is_even")
			.unwrap();
		assert_eq!(f.call(&mut store, 6).unwrap(), 1);
		assert_eq!(f.call(&mut store, 7).unwrap(), 0);
	}

	#[test]
	fn exported_callee_signature_is_never_pruned_even_when_called_internally() {
		let (mut mir, strings) = lower_source(
			r#"
				func helper(used: i32, unused: i32) -> i32 {
					used + 1
				}
				func caller(x: i32) -> i32 {
					helper(x, 0)
				}
				export { helper as "helper", caller as "caller" }
			"#,
		);
		let bytes = backend::emit(&mut mir, &strings, None)
			.expect("backend emits")
			.encode();

		let helper = exported_id(&mir, &strings, "helper");
		assert_eq!(
			mir.signatures.params(mir.function(helper).signature),
			&[ValueType::I32, ValueType::I32]
		);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		let h = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "helper")
			.unwrap();
		let c = instance
			.get_typed_func::<i32, i32>(&mut store, "caller")
			.unwrap();
		assert_eq!(h.call(&mut store, (4, 99)).unwrap(), 5);
		assert_eq!(c.call(&mut store, 4).unwrap(), 5);
	}

	#[test]
	fn dropping_unused_slice_param_allows_reachability_to_drop_static_data() {
		let (mut mir, strings) = lower_source(
			r#"
				memory mem: u32;
				const UNUSED_MSG: mem::*[u8] = "dead_static_payload";

				func ignore_slice(&s: mem::*[u8], x: i32) -> i32 {
					x + 1
				}
				func run(x: i32) -> i32 {
					ignore_slice(UNUSED_MSG, x)
				}
				export { run as "run" }
			"#,
		);
		let bytes = backend::emit(&mut mir, &strings, None)
			.expect("backend emits")
			.encode();

		assert!(
			!bytes
				.windows(b"dead_static_payload".len())
				.any(|w| w == b"dead_static_payload"),
			"pruned static string should not appear in emitted Wasm"
		);
		// Ensure MIR IDs stayed stable while the signature shrank.
		let sigs = internal_defined_signatures(&mir);
		assert_eq!(sigs, vec![(vec![ValueType::I32], vec![ValueType::I32])]);
		let _ = mir::Item::Function(exported_id(&mir, &strings, "run"));
	}

	#[test]
	fn propagates_uniform_constant_params_and_folds_dead_branches() {
		let (mut mir, strings) = lower_source(
			r#"
				memory mem: u32;
				const DEAD_BRANCH_MSG: mem::*[u8] = "folded_away_branch";

				func scale(x: u8, mode: u32, factor: u8) -> u8 {
					if (mode == 1) {
						x * factor
					} else {
						DEAD_BRANCH_MSG[0]
					}
				}
				func run(a: u8, b: u8) -> u8 {
					scale(a, 1, 4) + scale(b, 1, 4)
				}
				export { run as "run" }
			"#,
		);
		let bytes = backend::emit(&mut mir, &strings, None)
			.expect("backend emits")
			.encode();

		// Both uniform constant params (`mode = 1`, `factor = 4`) are dropped,
		// and folding `mode == 1` drops the dead `else` branch and its string.
		let sigs = internal_defined_signatures(&mir);
		assert_eq!(sigs, vec![(vec![ValueType::I32], vec![ValueType::I32])]);
		assert!(
			!bytes
				.windows(b"folded_away_branch".len())
				.any(|w| w == b"folded_away_branch"),
			"dead branch string should be eliminated after constant propagation"
		);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		let run = instance
			.get_typed_func::<(u32, u32), u32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (3, 7)).unwrap(), 40);
	}

	#[test]
	fn cascades_uniform_constant_returns_into_downstream_params() {
		let (mut mir, strings) = lower_source(
			r#"
				struct Buf(ptr: i32, len: i32);

				func make_buf(base: i32) -> Buf {
					Buf{ ptr = base + 16, len = 64 }
				}
				func use_buf(buf: Buf) -> i32 {
					if (buf.len > 32) {
						buf.ptr + buf.len
					} else {
						0
					}
				}
				func run(base: i32) -> i32 {
					use_buf(make_buf(base))
				}
				export { run as "run" }
			"#,
		);
		let bytes = backend::emit(&mut mir, &strings, None)
			.expect("backend emits")
			.encode();

		// Round 1 drops `len = 64` from `make_buf`'s returns;
		// Round 2 drops `len = 64` from `use_buf`'s params and folds `64 > 32`.
		let sigs = internal_defined_signatures(&mir);
		assert_eq!(
			sigs,
			vec![
				(vec![ValueType::I32], vec![ValueType::I32]),
				(vec![ValueType::I32], vec![ValueType::I32]),
			]
		);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 100).unwrap(), 180);
	}

	#[test]
	fn propagates_uniform_constants_through_self_recursion() {
		let (mut mir, strings) = lower_source(
			r#"
				struct Res(steps: i32, tag: i32);

				func countdown(n: i32, stride: i32) -> Res {
					if (n <= 0) {
						Res{ steps = 0, tag = 77 }
					} else {
						local next = countdown(n - stride, stride);
						Res{ steps = next.steps + 1, tag = next.tag }
					}
				}
				func run(n: i32) -> i32 {
					local r = countdown(n, 2);
					r.steps * 100 + r.tag
				}
				export { run as "run" }
			"#,
		);
		let bytes = backend::emit(&mut mir, &strings, None)
			.expect("backend emits")
			.encode();

		// `stride = 2` is forwarded unchanged in the recursive call, and
		// `tag = 77` is forwarded unchanged in the recursive return.
		let sigs = internal_defined_signatures(&mir);
		assert_eq!(sigs, vec![(vec![ValueType::I32], vec![ValueType::I32])]);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 6).unwrap(), 377);
	}

	#[test]
	fn varying_constants_are_not_propagated() {
		let (mut mir, strings) = lower_source(
			r#"
				func pick(x: i32, k: i32) -> i32 {
					if (x > 0) { k } else { k + 1 }
				}
				func run(x: i32) -> i32 {
					pick(x, 10) + pick(x, 20)
				}
				export { run as "run" }
			"#,
		);
		let bytes = backend::emit(&mut mir, &strings, None)
			.expect("backend emits")
			.encode();

		let sigs = internal_defined_signatures(&mir);
		assert_eq!(
			sigs,
			vec![(vec![ValueType::I32, ValueType::I32], vec![ValueType::I32])]
		);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 1).unwrap(), 30);
		assert_eq!(run.call(&mut store, 0).unwrap(), 32);
	}
}
