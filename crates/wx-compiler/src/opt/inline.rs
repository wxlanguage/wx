//! Graph-level inlining schedule and policy.
//!
//! Build the call graph and per-function columns, order callees first through
//! strongly connected components, then build and optimize each function's
//! graph with on-the-fly inlining (`opt::build_with_inlining`). MIR item IDs
//! stay stable; the optimizer's reachability worklist decides output retention
//! later. All temporary columns expire at the end of this pass.

use crate::mir::{FunctionFlags, FunctionId, Item, MIR};

/// Which calls the pass inlines beyond those it must.
#[derive(Clone, Copy)]
pub struct Policy {
	/// Whether the compiler chooses calls of its own: a callee no bigger than
	/// the call to it (with `slack`), and a callee with one call site that
	/// nothing outside the call graph refers to. Without it, only
	/// `#[inline]` callees are inlined.
	pub automatic: bool,
	/// How much bigger than a call a callee may be and still count as small,
	/// in [`ExprKind::cost`] units.
	pub slack: u32,
}

impl Policy {
	pub const DEFAULT: Self = Self {
		automatic: true,
		slack: 4,
	};
	/// `#[inline]` callees only.
	pub const ATTRIBUTE_ONLY: Self = Self {
		automatic: false,
		slack: 0,
	};
}

/// What calling a function costs at a call site: `call` and its index.
const CALL_COST: u32 = 2;

/// Inline what `policy` accepts in bottom-up SCC order, building and
/// optimizing each defined function's graph directly (with on-the-fly
/// inlining and constant-argument specialization) before measuring its cost
/// for its own callers.
pub fn run_and_optimize(mir: &mut MIR, policy: Policy) {
	let graph = CallGraph::build(mir);
	let order = Components::of(&graph);
	let mut columns = Columns::build(mir, &graph);
	let mut write_sets = super::WriteSetCache::new(mir.functions.len());

	for &caller in &order.order {
		if mir.functions[usize::from(caller)].code().is_none() {
			continue;
		}
		let graph = super::build_with_inlining(
			mir,
			caller,
			&order,
			&columns,
			policy,
			&mut write_sets,
		);
		super::function::replace_from_graph(mir, caller, &graph);
		columns.cost[usize::from(caller)] = mir.code(caller).body.cost();
	}
}

/// The functions each function calls, once per call node, in node order:
/// `callees[starts[f]..starts[f + 1]]` (a compressed sparse row).
struct CallGraph {
	starts: Vec<u32>,
	callees: Vec<FunctionId>,
}

impl CallGraph {
	fn build(mir: &MIR) -> Self {
		let mut starts = Vec::with_capacity(mir.functions.len() + 1);
		let mut callees = Vec::new();
		for function in &mir.functions {
			starts.push(callees.len() as u32);
			if let Some(code) = function.code() {
				callees.extend(code.callees());
			}
		}
		starts.push(callees.len() as u32);
		Self { starts, callees }
	}

	fn len(&self) -> usize {
		self.starts.len() - 1
	}

	fn callees(&self, function: usize) -> &[FunctionId] {
		&self.callees
			[self.starts[function] as usize..self.starts[function + 1] as usize]
	}
}

/// How `opt::build` should handle a call to `callee` from `caller`.
#[derive(Clone, Copy)]
pub(super) enum InlineDecision {
	/// Inline unconditionally (`#[inline]`, small cost, or single-caller private).
	Always,
	/// Too big as-is, but `policy.automatic` is enabled and not recursive:
	/// try inlining if a call-site argument is constant, rolling back if the
	/// folded graph exceeds `budget`.
	Speculate { budget: u32 },
	/// Do not inline.
	Never,
}

/// What the policy reads about each function, indexed by `FunctionId`.
pub(super) struct Columns {
	/// The weighted size of the function's code: as lowered until the
	/// function is processed, after its own inlining from then on.
	cost: Vec<u32>,
	/// Call nodes naming the function across the program, as lowered. A
	/// call is decided before any copy of it exists (callees first), so the
	/// count is never stale where it is read.
	call_sites: Vec<u32>,
	/// Whether something outside the call graph refers to the function: an
	/// export or the start function.
	rooted: Vec<bool>,
}

impl Columns {
	fn build(mir: &MIR, graph: &CallGraph) -> Self {
		let cost = (mir.functions.iter())
			.map(|function| {
				function.code().map_or(CALL_COST, |code| code.body.cost())
			})
			.collect();
		let mut call_sites = vec![0; graph.len()];
		for &callee in &graph.callees {
			call_sites[usize::from(callee)] += 1;
		}
		Self {
			cost,
			call_sites,
			rooted: roots(mir),
		}
	}

	pub(super) fn decide(
		&self,
		mir: &MIR,
		order: &Components,
		policy: Policy,
		caller: FunctionId,
		callee: FunctionId,
	) -> InlineDecision {
		let index = usize::from(callee);
		if mir.function(callee).code().is_none() {
			return InlineDecision::Never;
		}
		let component = order.component[index];
		if component == order.component[usize::from(caller)]
			&& order.recursive[component as usize]
		{
			return InlineDecision::Never;
		}
		if mir.flags(callee).contains(FunctionFlags::INLINE) {
			return InlineDecision::Always;
		}
		if !policy.automatic {
			return InlineDecision::Never;
		}
		let sig = mir.function(callee).signature;
		let arity = (mir.signatures.params(sig).len()
			+ mir.signatures.results(sig).len()) as u32;
		// Calling costs `call` plus marshaling each parameter/result scalar
		// across the boundary, matching the `LocalGet`/`SetLocals` cost (2 per
		// scalar) that small multi-value wrappers pay in their own bodies.
		let call_cost = CALL_COST + 2 * arity;
		let budget = call_cost + policy.slack;
		if self.cost[index] <= budget
			|| (self.call_sites[index] == 1 && !self.rooted[index])
		{
			InlineDecision::Always
		} else {
			InlineDecision::Speculate { budget }
		}
	}
}

/// The functions something outside the call graph refers to.
fn roots(mir: &MIR) -> Vec<bool> {
	let mut rooted = vec![false; mir.functions.len()];
	for export in &mir.exports {
		if let Item::Function(id) = export.item {
			rooted[usize::from(id)] = true;
		}
	}
	if let Some(start) = mir.start_function {
		rooted[usize::from(start)] = true;
	}
	rooted
}

/// The call graph's strongly connected components, by Tarjan's algorithm.
pub(super) struct Components {
	/// Every function, callees first: a component comes after every
	/// component it calls into. Depends only on the program.
	order: Vec<FunctionId>,
	/// Each function's component.
	component: Vec<u32>,
	/// Per component: whether it is a cycle, several functions or one that
	/// calls itself.
	recursive: Vec<bool>,
}

impl Components {
	fn of(graph: &CallGraph) -> Self {
		let count = graph.len();
		let mut walk = Walk {
			index: vec![UNVISITED; count],
			low: vec![0; count],
			on_stack: vec![false; count],
			stack: Vec::new(),
			frames: Vec::new(),
			next_index: 0,
		};
		let mut this = Self {
			order: Vec::with_capacity(count),
			component: vec![0; count],
			recursive: Vec::new(),
		};
		for root in 0..count {
			if walk.index[root] != UNVISITED {
				continue;
			}
			walk.enter(root);
			while let Some(&mut (function, ref mut next)) =
				walk.frames.last_mut()
			{
				if let Some(&callee) = graph.callees(function).get(*next) {
					*next += 1;
					let callee = usize::from(callee);
					if walk.index[callee] == UNVISITED {
						walk.enter(callee);
					} else if walk.on_stack[callee] {
						walk.low[function] =
							walk.low[function].min(walk.index[callee]);
					}
					continue;
				}
				walk.frames.pop();
				if let Some(&(parent, _)) = walk.frames.last() {
					walk.low[parent] = walk.low[parent].min(walk.low[function]);
				}
				if walk.low[function] != walk.index[function] {
					continue;
				}
				// `function` is its component's root: the component is it and
				// everything above it on the stack.
				let component = this.recursive.len() as u32;
				let first = this.order.len();
				loop {
					let member = walk.stack.pop().unwrap();
					walk.on_stack[member] = false;
					this.component[member] = component;
					this.order.push(FunctionId::new(member as u32));
					if member == function {
						break;
					}
				}
				let recursive = this.order.len() - first > 1
					|| graph
						.callees(function)
						.contains(&FunctionId::new(function as u32));
				this.recursive.push(recursive);
			}
		}
		this
	}
}

const UNVISITED: u32 = u32::MAX;

/// Tarjan's walk. `frames` is the depth-first walk's own stack, so a deep
/// chain of calls cannot overflow the compiler's: a function and how many of
/// its callees it has entered.
struct Walk {
	index: Vec<u32>,
	low: Vec<u32>,
	on_stack: Vec<bool>,
	stack: Vec<usize>,
	frames: Vec<(usize, usize)>,
	next_index: u32,
}

impl Walk {
	fn enter(&mut self, function: usize) {
		self.index[function] = self.next_index;
		self.low[function] = self.next_index;
		self.next_index += 1;
		self.stack.push(function);
		self.on_stack[function] = true;
		self.frames.push((function, 0));
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::mir::body::ExprKind;
	use crate::symbols::{Keyword, StringInterner};
	use crate::testing::DiagnosticView;
	use crate::vfs;

	fn source_graph(
		source: &str,
		strings: &mut StringInterner,
	) -> vfs::CompilationUnit {
		let mut builder = vfs::CompilationUnitBuilder::new(strings);
		builder.load_core();
		let root_id = builder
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
		let graph = builder.build(root_id);
		DiagnosticView::new(
			"parse",
			&graph.collect_diagnostics(),
			&graph.files,
		)
		.assert_no_errors();
		graph
	}

	/// `source` checked, lowered and inlined under `policy`.
	fn inlined(source: &str, policy: Policy) -> (StringInterner, MIR) {
		let mut strings = Keyword::create_interner();
		let graph = source_graph(source, &mut strings);
		let mut sema = crate::tir::check(&graph, &mut strings);
		let mir = crate::tir::lower(&mut sema, &strings).ok();
		let diagnostics = sema.diagnostics();
		let Some(mut mir) = mir else {
			panic!(
				"the source must lower: {:?}",
				diagnostics.iter().map(|d| &d.message).collect::<Vec<_>>()
			)
		};
		let function_count = mir.functions.len();
		let flags = mir.function_flags.clone();
		let imports: Vec<_> = mir.imports.iter().map(|i| i.item).collect();
		let exports: Vec<_> = mir.exports.iter().map(|e| e.item).collect();
		let start = mir.start_function;
		run_and_optimize(&mut mir, policy);
		assert_eq!(mir.functions.len(), function_count);
		assert!(mir.function_flags == flags);
		assert_eq!(
			mir.imports.iter().map(|i| i.item).collect::<Vec<_>>(),
			imports
		);
		assert_eq!(
			mir.exports.iter().map(|e| e.item).collect::<Vec<_>>(),
			exports
		);
		assert_eq!(mir.start_function, start);
		assert_dense(&mir);
		(strings, mir)
	}

	fn call_count(mir: &MIR) -> usize {
		(mir.functions.iter())
			.filter_map(|function| function.code())
			.map(|code| code.callees().count())
			.sum()
	}

	/// The export `name` of `mir`, encoded and run on `arg`.
	fn call<A, R>(strings: &StringInterner, mir: &MIR, name: &str, arg: A) -> R
	where
		A: wasmtime::WasmParams,
		R: wasmtime::WasmResults,
	{
		let bytes = crate::codegen::Builder::build_linearized(mir, strings)
			.expect("inlined MIR must encode")
			.encode();
		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes)
			.expect("inlined MIR must be valid Wasm");
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		instance
			.get_typed_func::<A, R>(&mut store, name)
			.unwrap()
			.call(&mut store, arg)
			.unwrap()
	}

	/// Every id the program names is in range and every function's flags
	/// are beside it: a `FunctionId` is still its index.
	fn assert_dense(mir: &MIR) {
		assert_eq!(mir.function_flags.len(), mir.functions.len());
		for function in &mir.functions {
			if let Some(code) = function.code() {
				assert!(
					code.callees()
						.all(|id| usize::from(id) < mir.functions.len())
				);
			}
		}
		for export in &mir.exports {
			if let Item::Function(id) = export.item {
				assert!(usize::from(id) < mir.functions.len());
			}
		}
		mir.verify_imports().unwrap();
	}

	#[test]
	fn an_inline_callee_is_spliced_into_every_caller_with_stable_ids() {
		let source = r#"
			#[inline] func double(x: i32) -> i32 { x + x }
			func run(a: i32) -> i32 { double(a) + double(3) }
			export { run as "run" }
		"#;
		let (strings, mir) = inlined(source, Policy::ATTRIBUTE_ONLY);
		assert_eq!(mir.functions.len(), 2, "both MIR entries keep their IDs");
		assert_eq!(call_count(&mir), 0);
		assert_dense(&mir);
		assert_eq!(call::<i32, i32>(&strings, &mir, "run", 5), 16);
	}

	#[test]
	fn without_the_attribute_nothing_is_inlined_under_attribute_only() {
		let source = r#"
			func small(x: i32) -> i32 { x + 1 }
			func run(a: i32) -> i32 { small(a) + small(2) }
			export { run as "run" }
		"#;
		let (strings, mir) = inlined(source, Policy::ATTRIBUTE_ONLY);
		assert_eq!(mir.functions.len(), 2);
		assert_eq!(call_count(&mir), 2);
		assert_eq!(call::<i32, i32>(&strings, &mir, "run", 5), 9);
	}

	#[test]
	fn a_small_callee_is_inlined_and_a_large_one_with_two_callers_is_not() {
		let source = r#"
			func small(x: i32) -> i32 { x + 1 }
			func large(x: i32) -> i32 {
				(x * 3 + 7) * (x - 2) + (x * x - 5) * (x + 9) + (x - 1) * (x - 4)
			}
			func run(a: i32) -> i32 { small(a) + small(a + 1) + large(a) + large(a + 2) }
			export { run as "run" }
		"#;
		let (strings, mir) = inlined(source, Policy::DEFAULT);
		assert_eq!(
			mir.functions.len(),
			3,
			"`run`, `large` and inlined `small`"
		);
		assert_eq!(call_count(&mir), 2, "both calls of `large`");
		assert_dense(&mir);
		let large = |x: i32| {
			(x * 3 + 7) * (x - 2) + (x * x - 5) * (x + 9) + (x - 1) * (x - 4)
		};
		assert_eq!(
			call::<i32, i32>(&strings, &mir, "run", 5),
			6 + 7 + large(5) + large(7)
		);
	}

	#[test]
	fn a_callee_with_one_call_site_is_inlined_unless_exported() {
		let large = r#"
			func large(x: i32) -> i32 {
				(x * 3 + 7) * (x - 2) + (x * x - 5) * (x + 9) + (x - 1) * (x - 4)
			}
		"#;
		let (strings, mir) = inlined(
			&format!(
				r#"{large} func run(a: i32) -> i32 {{ large(a) }} export {{ run as "run" }}"#
			),
			Policy::DEFAULT,
		);
		assert_eq!(mir.functions.len(), 2);
		assert_eq!(call_count(&mir), 0);
		assert_eq!(call::<i32, i32>(&strings, &mir, "run", 1), -10 + (-4) * 10);

		let (_, mir) = inlined(
			&format!(
				r#"{large} func run(a: i32) -> i32 {{ large(a) + 1 }}
				export {{ run as "run", large as "large" }}"#
			),
			Policy::DEFAULT,
		);
		assert_eq!(mir.functions.len(), 2, "an export is kept");
		assert_eq!(call_count(&mir), 1, "and it is not inlined for one caller");
	}

	#[test]
	fn a_recursive_function_stays_a_call_of_itself() {
		let source = r#"
			#[inline] func count(n: u32) -> u32 { if (n == 0) { 0 } else { count(n - 1) + 1 } }
			func run(n: u32) -> u32 { count(n) }
			export { run as "run" }
		"#;
		let (strings, mir) = inlined(source, Policy::DEFAULT);
		// One level of `count` goes into `run`; its own call stays.
		assert_eq!(mir.functions.len(), 2);
		assert_eq!(call_count(&mir), 2);
		assert_dense(&mir);
		assert_eq!(call::<u32, u32>(&strings, &mir, "run", 5), 5);
	}

	#[test]
	fn mutually_recursive_functions_are_never_spliced_into_each_other() {
		let source = r#"
			func even(n: u32) -> u32 { if (n == 0) { 1 } else { odd(n - 1) } }
			func odd(n: u32) -> u32 { if (n == 0) { 0 } else { even(n - 1) } }
			export { even as "even" }
		"#;
		let (strings, mir) = inlined(source, Policy::DEFAULT);
		assert_eq!(mir.functions.len(), 2);
		assert_eq!(call_count(&mir), 2);
		assert_eq!(call::<u32, u32>(&strings, &mir, "even", 6), 1);
		assert_eq!(call::<u32, u32>(&strings, &mir, "even", 7), 0);
	}

	#[test]
	fn an_inlined_early_return_leaves_the_callers_wrapper() {
		let source = r#"
			#[inline] func clamp(x: i32) -> i32 { if (x < 0) { return 0; } x }
			func run(a: i32) -> i32 { clamp(a) + clamp(a - 10) }
			export { run as "run" }
		"#;
		let (strings, mir) = inlined(source, Policy::ATTRIBUTE_ONLY);
		assert_eq!(mir.functions.len(), 2);
		let run = exported(&strings, &mir, "run");
		assert_eq!(
			(mir.code(run).body.kinds().iter())
				.filter(|kind| matches!(kind, ExprKind::Return { .. }))
				.count(),
			1,
			"only the caller's own return remains; each callee `return` left its wrapper"
		);
		assert_eq!(call::<i32, i32>(&strings, &mir, "run", 5), 5);
		assert_eq!(call::<i32, i32>(&strings, &mir, "run", 20), 30);
		assert_eq!(call::<i32, i32>(&strings, &mir, "run", -3), 0);
	}

	#[test]
	fn two_copies_of_a_loop_get_their_own_labels_and_locals() {
		let source = r#"
			#[inline] func sum_to(n: i32) -> i32 {
				local mut i: i32 = 0;
				local mut acc: i32 = 0;
				loop {
					if (i == n) { break acc; }
					i = i + 1;
					acc = acc + i;
				}
			}
			func run(a: i32) -> i32 { sum_to(a) + sum_to(3) }
			export { run as "run" }
		"#;
		let (strings, mir) = inlined(source, Policy::ATTRIBUTE_ONLY);
		assert_eq!(mir.functions.len(), 2);
		assert_eq!(call::<i32, i32>(&strings, &mir, "run", 4), 16);
	}

	#[test]
	fn inlining_preserves_calls_and_import_ids() {
		let source = r#"
			import "host" as host { func log(value: i32); }
			func helper(x: i32) { host::log(x); host::log(x + 1); }
			func run(a: i32) { helper(a) }
			export { run as "run" }
		"#;
		let (_, mir) = inlined(source, Policy::DEFAULT);
		// `run` 0, `helper` 1, `log` 2 stay at their original IDs.
		assert_eq!(mir.functions.len(), 3);
		assert_dense(&mir);
		let [import] = mir.imports.as_slice() else {
			panic!("one import entry")
		};
		let Item::Function(log) = import.item else {
			panic!("a function import")
		};
		assert_eq!(log, FunctionId::new(2));
		assert!(mir.code(FunctionId::new(0)).callees().all(|id| id == log));
		assert_eq!(mir.code(FunctionId::new(0)).callees().count(), 2);
		assert_eq!(call_count(&mir), 4, "original helper remains in MIR");
	}

	#[test]
	fn the_same_program_is_inlined_the_same_way_every_time() {
		let source = r#"
			#[inline] func a(x: u32) -> u32 { b(x) + c(x) }
			func b(x: u32) -> u32 { c(x) * 2 }
			func c(x: u32) -> u32 { x + 1 }
			func d(x: u32) -> u32 { if (x == 0) { 0 } else { e(x - 1) } }
			func e(x: u32) -> u32 { if (x == 0) { 1 } else { d(x - 1) } }
			func run(x: u32) -> u32 { a(x) + d(x) + a(x + 1) }
			export { run as "run", d as "d" }
		"#;
		let render = |mir: &MIR| {
			(mir.functions.iter())
				.map(|function| match function.code() {
					Some(code) => {
						format!("{:?} {:?}", code.root, code.body.kinds())
					}
					None => "import".to_string(),
				})
				.collect::<Vec<_>>()
		};
		let first = render(&inlined(source, Policy::DEFAULT).1);
		for _ in 0..8 {
			assert_eq!(render(&inlined(source, Policy::DEFAULT).1), first);
		}
	}

	/// `mir`'s function exported as `name`.
	fn exported(strings: &StringInterner, mir: &MIR, name: &str) -> FunctionId {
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
			.expect("an exported function")
	}

	#[test]
	fn an_inline_chain_grows_by_each_callee_after_its_own_inlining() {
		// Exported, so every level is kept and can be measured; an export is
		// still inlined into its callers.
		let source = r#"
			#[inline] func a(x: i32) -> i32 { b(x) * b(x + 1) }
			#[inline] func b(x: i32) -> i32 { c(x) * c(x + 2) }
			#[inline] func c(x: i32) -> i32 { x * 3 }
			export { a as "a", b as "b", c as "c" }
		"#;
		let (strings, mir) = inlined(source, Policy::ATTRIBUTE_ONLY);
		assert_eq!(call_count(&mir), 0);
		let len = |mir: &MIR, name| {
			mir.code(exported(&strings, mir, name)).body.len()
		};
		// Each level absorbs its callee's already-inlined body, so sizes grow
		// strictly up the chain.
		assert!(len(&mir, "b") > len(&mir, "c"));
		assert!(len(&mir, "a") > len(&mir, "b"));
		let c = |x: i32| x * 3;
		let b = |x: i32| c(x) * c(x + 2);
		assert_eq!(call::<i32, i32>(&strings, &mir, "a", 2), b(2) * b(3));
	}

	#[test]
	fn an_unattributed_chain_stops_growing_once_a_level_is_no_longer_small() {
		let source = r#"
			func a(x: i32) -> i32 { b(x) * b(x + 1) }
			func b(x: i32) -> i32 { c(x) * c(x + 2) }
			func c(x: i32) -> i32 { x * 3 }
			func run(x: i32) -> i32 { a(x) + a(x + 5) }
			export { run as "run" }
		"#;
		let (strings, mir) = inlined(source, Policy::DEFAULT);
		// `c` is small and goes into `b`; `b`, with two copies of it, is no
		// longer small, and neither is `a`, so both stay calls.
		assert_eq!(mir.functions.len(), 4, "`run`, `a`, `b` and inlined `c`");
		assert_eq!(call_count(&mir), 4);
		assert_dense(&mir);
		let c = |x: i32| x * 3;
		let b = |x: i32| c(x) * c(x + 2);
		let a = |x: i32| b(x) * b(x + 1);
		assert_eq!(call::<i32, i32>(&strings, &mir, "run", 1), a(1) + a(6));
	}

	fn function_call_count(mir: &MIR, id: FunctionId) -> usize {
		mir.code(id).callees().count()
	}

	#[test]
	fn constant_argument_specializes_only_the_collapsing_call_site() {
		let source = r#"
			func dispatch(x: i32, kind: i32) -> i32 {
				if (kind == 0) {
					return x + 1;
				}
				if (kind == 1) {
					return (x * 3 + 7) ^ (x * 5 + 11) ^ (x * 13 + 17);
				}
				if (kind == 2) {
					return (x * 19 + 23) ^ (x * 29 + 31) ^ (x * 37 + 41);
				}
				(x * 43 + 47) ^ (x * 53 + 59) ^ (x * 61 + 67)
			}
			func fast(x: i32) -> i32 { dispatch(x, 0) }
			func dynamic(x: i32, kind: i32) -> i32 { dispatch(x, kind) }
			export { fast as "fast", dynamic as "dynamic" }
		"#;
		let (strings, mir) = inlined(source, Policy::DEFAULT);
		let fast = exported(&strings, &mir, "fast");
		let dynamic = exported(&strings, &mir, "dynamic");
		// Constant `0` collapses `dispatch` to `x + 1` and inlines.
		assert_eq!(function_call_count(&mir, fast), 0);
		// Dynamic `kind` does not collapse `dispatch` and stays a call.
		assert_eq!(function_call_count(&mir, dynamic), 1);
		assert_eq!(call::<i32, i32>(&strings, &mir, "fast", 10), 11);
		assert_eq!(
			call::<(i32, i32), i32>(&strings, &mir, "dynamic", (10, 0)),
			11
		);
		assert_eq!(
			call::<(i32, i32), i32>(&strings, &mir, "dynamic", (2, 1)),
			(2 * 3 + 7) ^ (2 * 5 + 11) ^ (2 * 13 + 17),
		);
	}

	#[test]
	fn non_collapsing_constant_argument_rolls_back_and_stays_a_call() {
		let source = r#"
			func heavy(x: i32, c: i32) -> i32 {
				local a = (x + c) * (x ^ c) + (x - c);
				local b = (a * 3 + c) ^ (a * 5 + x) ^ (a * 7 + c);
				local d = (b * 11 + x) ^ (b * 13 + c) ^ (b * 17 + x);
				(d * 19 + c) ^ (d * 23 + x) ^ (d * 29 + c)
			}
			func first(x: i32) -> i32 { heavy(x, 7) }
			func second(x: i32) -> i32 { heavy(x, 9) }
			export { first as "first", second as "second" }
		"#;
		let (strings, mir) = inlined(source, Policy::DEFAULT);
		let first = exported(&strings, &mir, "first");
		let second = exported(&strings, &mir, "second");
		// Neither call site collapses within budget, so both roll back cleanly.
		assert_eq!(function_call_count(&mir, first), 1);
		assert_eq!(function_call_count(&mir, second), 1);
		let heavy = |x: i32, c: i32| {
			let a = x
				.wrapping_add(c)
				.wrapping_mul(x ^ c)
				.wrapping_add(x.wrapping_sub(c));
			let b = a.wrapping_mul(3).wrapping_add(c)
				^ a.wrapping_mul(5).wrapping_add(x)
				^ a.wrapping_mul(7).wrapping_add(c);
			let d = b.wrapping_mul(11).wrapping_add(x)
				^ b.wrapping_mul(13).wrapping_add(c)
				^ b.wrapping_mul(17).wrapping_add(x);
			d.wrapping_mul(19).wrapping_add(c)
				^ d.wrapping_mul(23).wrapping_add(x)
				^ d.wrapping_mul(29).wrapping_add(c)
		};
		assert_eq!(call::<i32, i32>(&strings, &mir, "first", 4), heavy(4, 7));
		assert_eq!(call::<i32, i32>(&strings, &mir, "second", 4), heavy(4, 9));
	}

	#[test]
	fn builder_write_char_specializes_for_ascii_literal_but_not_dynamic_char() {
		let source = r#"
			use fmt::WriteStr;
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			func write_lit(at: u32) -> u32 {
				string::Builder::new(ptr::from_flat_parts::<P = heap::*[u8]>(at, 16))
					.write_char('[')
					.len()
			}
			func write_dyn(at: u32, c: Char) -> u32 {
				string::Builder::new(ptr::from_flat_parts::<P = heap::*[u8]>(at, 16))
					.write_char(c)
					.len()
			}
			export { write_lit as "write_lit", write_dyn as "write_dyn" }
		"#;
		let (strings, mir) = inlined(source, Policy::DEFAULT);
		let write_lit = exported(&strings, &mir, "write_lit");
		let write_dyn = exported(&strings, &mir, "write_dyn");
		// `'['` collapses `Builder::write_char` to a single ASCII byte store.
		assert_eq!(function_call_count(&mir, write_lit), 0);
		// Dynamic `c` stays a call to `Builder::write_char`.
		assert_eq!(function_call_count(&mir, write_dyn), 1);
		assert_eq!(call::<u32, u32>(&strings, &mir, "write_lit", 64), 1);
		assert_eq!(
			call::<(u32, u32), u32>(&strings, &mir, "write_dyn", (64, 0x1F600)),
			4
		);
	}
}
