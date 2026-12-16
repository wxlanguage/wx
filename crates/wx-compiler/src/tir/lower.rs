//! TIR → MIR lowering for the first executable checkpoint.
//!
//! This is deliberately not a view or a second IR: it takes the live
//! [`Semantics`] the checker already built, reads the checked tables
//! directly, and constructs [`mir::MIR`]. Type normalization and aggregate
//! layout need `&mut Semantics`, which is why the entry point is mutable.
//!
//! The current checkpoints cover exported functions, direct calls, method
//! calls (a trait's declaration through the impl its `Self` selects, or the
//! default the impl inherits, and a function item's `Call::call` as a call
//! of the item), locals, blocks, returns, scalar operators (including
//! short-circuiting `&&`/`||`) and intrinsics (`transmute` as a MIR
//! `Transmute`, which only retypes), loops, breaks and continues
//! (including labelled blocks and loops), `if`/`else`, `match` (including
//! destructuring, `|` alternatives and char patterns), destructuring `local`
//! declarations, compound assignments, constants (`True`/`False`, enum
//! variants, free `const` items, and associated ones per instance), `Char`
//! literals, type aliases, and tuples and structs (including generic and
//! zero-sized fields), and memories: a memory is lowered the first time
//! something names it (defined, imported or exported, with its checked
//! `#[memory_limits]`), a pointer is an address as wide as its memory's
//! `Size`, and a place in memory is read, written, compound-written and
//! addressed through `places.rs`; the memory intrinsics (`memory_size`,
//! `memory_grow`, `memory_fill`, `memory_copy`, `size_of`, `align_of`) are
//! MIR's memory nodes and constants.
//! A struct's values stay in declaration order, one MIR local per scalar,
//! and a struct in memory is loaded and stored one scalar at a time at the
//! byte offsets TIR supplies. A constant pattern compares an aggregate through
//! the concrete `PartialEq::eq` impl its checked `Eq` bound selects, so a
//! type's own equality is honoured. Static data (string and array literals,
//! constants holding data, addresses in constants and globals) is the
//! evaluator's value, its allocations MIR's static entries (`statics.rs`);
//! a pointer to a slice is its address and its count; `Memory::DATA_END` is
//! resolved by codegen once the data is laid out. Indexing and the calls the
//! compiler implements (`notes/static-data.md`) are lowered. Function
//! references (`call_ref`, function types), constants of function or vector
//! type and float constant patterns (floats have no total equality) are not
//! lowered yet. Every other checked form is reported as
//! `Unsupported`; no unsupported form becomes `Noop` and no
//! unsupported form disappears from the output.

use std::collections::{HashMap, VecDeque};

use codespan_reporting::diagnostic::{Diagnostic, Label};
use smallvec::SmallVec;
use string_interner::symbol::{Symbol, SymbolU32};

use super::body::{
	Body, BodyIdx, ElementOrder, ExprIdx, ExprKind, FunctionImplementation,
	LocalIdx, ParamIdx, PatIdx, PlaceIdx, PlaceKind, ScopeIdx,
};
use super::clauses::AssumptionEnvIdx;
use super::decls::{
	Attributes, Declared, FieldIdx, FunctionIdx, NamespaceOwner,
};
use super::eval::{GlobalInstance, MemoryInstance, Val};
use super::intrinsics::Intrinsic;
use super::members::ResolvedFunction;
use super::ownership::{BindingMode, BorrowMode, LoanSlot};
use super::signatures::Semantics;
use super::solver::{NormalizationDepth, RewriteMode};
use super::types::Primitive;
use super::types::{
	FrameType, GenericArgs, GenericFrameIdx, Substitution, Type, TypeIndex,
	TypeList,
};
use crate::ast::{BinaryOp, Spanned, StringInterner, UnaryOp};
use crate::diagnostics::{DiagnosticCode, TextSpan};
use crate::mir;
use crate::vfs::FileId;
use shapes::{ScalarRange, StackShapes};

mod constants;
mod intrinsics;
mod patterns;
mod places;
mod shapes;
mod statics;

/// How a call's written arguments meet what it runs.
#[derive(Clone, Copy)]
enum Dispatch {
	/// The receiver, if any, is the first parameter and `args` the rest.
	Direct,
	/// `Call::call` of a function item: the receiver is the item, which is
	/// no parameter, and `args` fills the item's function.
	Item,
	/// A function the compiler supplies (`IntrinsicDefs::supplies`): the
	/// instance is the declaration's, expanded in place, never called.
	Supplied,
}

/// A function with the type arguments its body is lowered with, flat as
/// TIR's call nodes hold them (an impl's, then its own; `[Self, own...]` for
/// a trait's default). `args` is the list of the interned item type
/// (`Type::Function`), so equal instances are equal; empty for a function with
/// no parameters, which is its own one instance. The counterpart of
/// `eval::Instance`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct FunctionInstance {
	function: FunctionIdx,
	args: TypeList,
}

impl FunctionInstance {
	fn of(function: FunctionIdx) -> Self {
		Self {
			function,
			args: TypeList::EMPTY,
		}
	}
}

/// The MIR locals one value is held in, one per scalar, in order: none for
/// a zero-sized value. Lowering allocates a value's locals together, so here
/// they are a run; MIR has no such notion, and every node names each local
/// it reads or writes.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
struct LocalRun {
	start: u32,
	len: u32,
}

impl LocalRun {
	const EMPTY: Self = Self { start: 0, len: 0 };

	fn locals(self) -> impl Iterator<Item = mir::LocalIndex> {
		(self.start..self.start + self.len).map(mir::LocalIndex::new)
	}

	/// The locals of the scalars in `range`, a field's.
	fn slice(self, range: ScalarRange) -> Self {
		assert!(
			range.start + range.len <= self.len,
			"a field is inside its value"
		);
		Self {
			start: self.start + range.start,
			len: range.len,
		}
	}
}

/// One `&mut` non-pointer parameter copied out as an extra return value in the
/// lowered Wasm signature.
#[derive(Clone, Copy)]
struct CopyOutParam {
	param: ParamIdx,
	ty: mir::ValueType,
}

/// The lowered MIR signature of a concrete function instance.
struct LoweredSignature {
	index: mir::SignatureIndex,
	params: Vec<mir::ValueType>,
	/// Full MIR result type: declared result followed by `copy_outs`.
	result: mir::ValueType,
	copy_outs: SmallVec<[CopyOutParam; 2]>,
}

/// What one function's lowering keeps outside the shared [`Lowerer`].
struct FunctionState {
	file_id: FileId,
	/// The function's type environment, which its body's types are written
	/// in, and the instance's arguments for its parameters. A body type is
	/// made concrete with both where it is read (`Lowerer::expr_ty`); every
	/// type past that point has no parameter.
	frame: GenericFrameIdx,
	args: SmallVec<[TypeIndex; 4]>,
	/// The instance being lowered, which a call in its body records as the
	/// callee's caller.
	instance: FunctionInstance,
	/// The MIR locals `body.locals()[i]` is held in.
	bindings: Vec<LocalRun>,
	/// MIR locals, each one scalar: the declared parameters' first (an
	/// unnamed one's too, so the parameters stay positional), then every
	/// remaining source local's, then temporaries.
	locals: Vec<mir::Local>,
	/// The function's MIR nodes.
	mir_body: mir::Body,
	/// The label of each of the body's scopes (indexed by `ScopeIdx`) that a
	/// `break` or `continue` names, or a loop owns, given on first use. A
	/// block whose scope has none is a `Sequence`.
	labels: Vec<Option<mir::LabelId>>,
	label_count: u32,
	/// The body's index in `Semantics::bodies`, when lowering a defined
	/// function body (used to look up `body_ownership` write-back targets).
	body_index: Option<BodyIdx>,
	/// MIR local runs of copy-out `&mut` parameters, in parameter order.
	copy_out_runs: SmallVec<[LocalRun; 2]>,
	/// Spilled addresses of linear-memory places borrowed with `&mut` so
	/// copy-out write-backs reuse the address evaluated before the call.
	spilled_mem_places: SmallVec<[(PlaceIdx, places::SpilledMemoryPlace); 2]>,
	/// The full MIR return type (declared result + copy-out parameters).
	full_result_type: mir::ValueType,
	/// The body's root, once it is lowered.
	root: Option<mir::ExprId>,
}

impl FunctionState {
	fn push(&mut self, kind: mir::ExprKind, ty: mir::ValueType) -> mir::ExprId {
		self.mir_body.push(kind, ty)
	}

	fn ty(&self, expr: mir::ExprId) -> mir::ValueType {
		self.mir_body.ty(expr)
	}

	fn list(
		&mut self,
		items: impl IntoIterator<Item = mir::ExprId>,
	) -> mir::ExprList {
		self.mir_body.push_list(items)
	}

	/// A boolean literal: Wasm has none, so MIR holds it as an `I32` of 0
	/// or 1.
	fn boolean(&mut self, value: bool) -> mir::ExprId {
		self.push(
			mir::ExprKind::Int {
				value: i64::from(value),
			},
			mir::ValueType::I32,
		)
	}

	/// `scope`'s label, given on first use.
	fn label(&mut self, scope: ScopeIdx) -> mir::LabelId {
		let slot = &mut self.labels[usize::from(scope)];
		*slot.get_or_insert_with(|| {
			let label = mir::LabelId::new(self.label_count);
			self.label_count += 1;
			label
		})
	}

	/// `statements` as a block of `scope`: a `Block` with its label when
	/// something inside jumps out of it, a `Sequence` otherwise.
	fn block(
		&mut self,
		scope: ScopeIdx,
		statements: Vec<mir::ExprId>,
		ty: mir::ValueType,
	) -> mir::ExprId {
		let statements = self.list(statements);
		match self.labels[usize::from(scope)] {
			Some(label) => {
				self.push(mir::ExprKind::Block { label, statements }, ty)
			}
			None => self.push(mir::ExprKind::Sequence { statements }, ty),
		}
	}
}

struct Lowerer<'a> {
	sema: &'a mut Semantics,
	strings: &'a StringInterner,
	functions: Vec<mir::Function>,
	/// Index-aligned with `functions`.
	function_flags: Vec<mir::FunctionFlags>,
	/// One entry per imported item lowered, in the order lowering met them.
	imports: Vec<mir::Import>,
	/// Indexed by `GlobalId`.
	globals: Vec<mir::Global>,
	/// Each source global instance's backend identity, given the first time
	/// something names it.
	global_ids: HashMap<GlobalInstance, mir::GlobalId>,
	/// Indexed by `MemoryId`.
	memories: Vec<mir::MemoryInfo>,
	/// Each source memory instance's backend identity, given the first time
	/// something names it (a pointer into it, an access, an export).
	memory_ids: HashMap<MemoryInstance, mir::MemoryId>,
	/// Backend identity, minted here per instance. Never a source or Wasm
	/// index.
	ids: HashMap<FunctionInstance, mir::FunctionId>,
	/// How each struct, tuple and fat pointer type lowered so far is held
	/// on the stack.
	shapes: StackShapes,
	/// Every signature and multi-result type, MIR's.
	signatures: mir::Signatures,
	statics: statics::StaticData,
	pending: VecDeque<FunctionInstance>,
	/// The instance whose body first named each instance; the roots (the
	/// exports) have none. Read by the recursion limit.
	callers: HashMap<FunctionInstance, FunctionInstance>,
	next_id: u32,
}

/// How many instances of one function may nest along a chain of callers,
/// rustc's default `recursion_limit`.
const RECURSION_LIMIT: u32 = 128;

/// Lowers what the exports and the globals reach, from a checked `sema`
/// (`tir::lower`).
pub(super) fn build(
	sema: &mut Semantics,
	strings: &StringInterner,
) -> Result<mir::MIR, ()> {
	Lowerer {
		sema,
		strings,
		functions: Vec::new(),
		function_flags: Vec::new(),
		imports: Vec::new(),
		globals: Vec::new(),
		global_ids: HashMap::new(),
		memories: Vec::new(),
		memory_ids: HashMap::new(),
		ids: HashMap::new(),
		shapes: StackShapes::default(),
		signatures: mir::Signatures::default(),
		statics: statics::StaticData::default(),
		pending: VecDeque::new(),
		callers: HashMap::new(),
		next_id: 0,
	}
	.run()
}

impl<'a> Lowerer<'a> {
	fn run(mut self) -> Result<mir::MIR, ()> {
		let mut exports: Vec<(SymbolU32, super::signatures::ExportedItem)> =
			self.sema
				.exports
				.iter()
				.map(|(&name, item)| (name, *item))
				.collect();
		// Deterministic export order, independent of hash iteration.
		exports.sort_by_key(|(name, _)| name.to_usize());

		let mut mir_exports = Vec::with_capacity(exports.len());
		for (name, item) in exports {
			match item {
				super::signatures::ExportedItem::Function(function) => {
					let id = self.enqueue(FunctionInstance::of(function));
					mir_exports.push(mir::Export {
						name,
						item: mir::Item::Function(id),
					});
				}
				super::signatures::ExportedItem::Global(global) => {
					let id = self.global(GlobalInstance::of(global))?;
					mir_exports.push(mir::Export {
						name,
						item: mir::Item::Global(id),
					});
				}
				super::signatures::ExportedItem::Memory(memory) => {
					let id = self.memory(MemoryInstance::of(memory));
					mir_exports.push(mir::Export {
						name,
						item: mir::Item::Memory(id),
					});
				}
			}
		}

		while let Some(instance) = self.pending.pop_front() {
			self.lower_function(instance)?;
		}

		let mir = mir::MIR {
			functions: self.functions,
			function_flags: self.function_flags,
			signatures: self.signatures,
			globals: self.globals,
			exports: mir_exports,
			imports: self.imports,
			memories: self.memories,
			static_entries: self.statics.finish(),
			start_function: None,
		};
		if cfg!(debug_assertions)
			&& let Err(import) = mir.verify_imports()
		{
			panic!("import entry {import:?} and its item disagree");
		}
		Ok(mir)
	}

	/// The instance of `function` with the concrete `args`.
	fn instance(
		&mut self,
		function: FunctionIdx,
		args: &[TypeIndex],
	) -> FunctionInstance {
		if args.is_empty() {
			return FunctionInstance::of(function);
		}
		debug_assert!(
			args.iter().all(|&arg| !self.sema.types.has_param(arg)),
			"an instance's arguments are concrete"
		);
		let item = self.sema.types.intern_function(function, args);
		let Type::Function { type_args, .. } = *self.sema.types.resolve(item)
		else {
			unreachable!("a function interns as a `Type::Function`")
		};
		FunctionInstance {
			function,
			args: type_args,
		}
	}

	/// What a call in `state`'s body runs: `function` with the call's
	/// `type_args`, made concrete with the caller's own, and, for a trait's
	/// declaration, the member the impl its `Self` selects provides.
	fn resolve_call(
		&mut self,
		body: &Body,
		state: &FunctionState,
		function: FunctionIdx,
		type_args: GenericArgs,
		span: TextSpan,
	) -> Result<(FunctionInstance, Dispatch), ()> {
		// Normalized, so a projection the instance's arguments reduce
		// (`M::Size`, an operator's `Self`) selects its impl.
		let mut args = SmallVec::with_capacity(type_args.len());
		for index in 0..type_args.len() {
			let arg = self.sema.generic_args.types(type_args)[index];
			let arg = body.resolve_ty(&mut self.sema.types, arg);
			let arg = self.substitute(arg, state.frame, &state.args);
			args.push(self.normalize_type(arg, state.file_id, span)?);
		}
		let (function, args, dispatch) =
			match self.sema.resolve_function(self.strings, function, args) {
				Ok(ResolvedFunction::Instance { function, args }) => {
					(function, args, Dispatch::Direct)
				}
				Ok(ResolvedFunction::Item { function, args }) => {
					(function, args, Dispatch::Item)
				}
				Ok(ResolvedFunction::Builtin { args }) => {
					(function, args, Dispatch::Supplied)
				}
				Ok(ResolvedFunction::Abstract) => {
					unreachable!("an instance's arguments are concrete")
				}
				// The checker proved the bound, so only a reported failure
				// reaches here.
				Err(_) => return Err(()),
			};
		Ok((self.instance(function, &args), dispatch))
	}

	/// The instance a call in `state`'s body runs, queued, for an operator
	/// trait's method, which is never a function item's `Call::call`.
	fn callee(
		&mut self,
		body: &Body,
		state: &FunctionState,
		function: FunctionIdx,
		type_args: GenericArgs,
		span: TextSpan,
	) -> Result<(FunctionInstance, mir::FunctionId), ()> {
		let (instance, dispatch) =
			self.resolve_call(body, state, function, type_args, span)?;
		debug_assert!(matches!(dispatch, Dispatch::Direct));
		let id = self.enqueue_from(state, instance, span)?;
		Ok((instance, id))
	}

	/// `instance`'s backend identity, named at `span` in `state`'s body.
	///
	/// A new instance remembers its caller, which bounds polymorphic
	/// recursion as rustc's recursion limit does: an instance nested inside
	/// more than [`RECURSION_LIMIT`] instances of its own function, along the
	/// chain of callers that first named each, is an error. Only a generic
	/// function can get there, since a recursive call with the same
	/// arguments is the same instance.
	fn enqueue_from(
		&mut self,
		state: &FunctionState,
		instance: FunctionInstance,
		span: TextSpan,
	) -> Result<mir::FunctionId, ()> {
		if let Some(&id) = self.ids.get(&instance) {
			return Ok(id);
		}
		let mut depth = 1;
		let mut at = Some(state.instance);
		while let Some(caller) = at {
			if caller.function == instance.function {
				depth += 1;
			}
			at = self.callers.get(&caller).copied();
		}
		if depth > RECURSION_LIMIT {
			let function =
				&self.sema.decls.functions[usize::from(instance.function)];
			let definition = self.sema.decls.declaration_span(function.loc);
			let (definition_file, definition_span) =
				(definition.file_id, definition.span);
			let item = self.sema.types.intern(Type::Function {
				func_index: instance.function,
				type_args: instance.args,
			});
			let name =
				self.sema.type_formatter(self.strings).display_type(item);
			self.sema.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::RecursionLimit.code())
					.with_message(format!(
						"reached the recursion limit while instantiating `{name}`"
					))
					.with_label(
						Label::primary(state.file_id, span)
							.with_message("this call instantiates it"),
					)
					.with_label(
						Label::secondary(definition_file, definition_span)
							.with_message("the function is defined here"),
					)
					.with_note(format!(
						"each instance is called with new type arguments, so \
						 instantiating it never ends; the limit is \
						 {RECURSION_LIMIT} nested instances of one function"
					)),
			);
			return Err(());
		}
		self.callers.insert(instance, state.instance);
		Ok(self.enqueue(instance))
	}

	/// `instance`'s backend identity, queueing its body the first time.
	fn enqueue(&mut self, instance: FunctionInstance) -> mir::FunctionId {
		if let Some(&id) = self.ids.get(&instance) {
			return id;
		}
		let id = mir::FunctionId::new(self.next_id);
		self.next_id += 1;
		self.ids.insert(instance, id);
		self.pending.push_back(instance);
		id
	}

	fn lower_function(&mut self, instance: FunctionInstance) -> Result<(), ()> {
		let function = instance.function;
		let id = self.ids[&instance];
		let file_id = self
			.sema
			.decls
			.file_id(self.sema.decls.functions[usize::from(function)].loc);
		let name_span = self.sema.decls.name(function).span;
		match self.sema.function_implementations[usize::from(function)] {
			FunctionImplementation::Defined(_) => {}
			FunctionImplementation::Imported(import) => {
				return self.lower_imported_function(instance, import);
			}
			FunctionImplementation::Intrinsic(intrinsic) => {
				return self.lower_intrinsic_function(instance, intrinsic);
			}
			FunctionImplementation::Declaration => {
				self.unsupported(
					file_id,
					name_span,
					"a function declaration without an implementation",
				)?;
			}
		}
		let args: SmallVec<[TypeIndex; 4]> =
			self.sema.types.list(instance.args).into();
		let signature = self.lower_signature(instance, &args)?;

		// The evaluator reads the body, which lowering holds: the instance's
		// static data is evaluated first, and lowering reads the values.
		let index = self.sema.function_implementations[usize::from(function)]
			.body()
			.expect("only a defined function enters body lowering");
		for at in 0..self.sema.body(index).statics().len() {
			let expr = self.sema.body(index).statics()[at];
			let _ = self.sema.static_value(self.strings, function, &args, expr);
		}
		let body = std::mem::take(&mut self.sema.bodies[usize::from(index)]);
		let lowered = self.lower_body(instance, index, &body, &signature);
		// Put the checked body back: lowering borrows it, it does not consume it.
		self.sema.bodies[usize::from(index)] = body;
		let state = lowered?;
		let root = state.root.expect("a lowered body has a root");
		if cfg!(debug_assertions)
			&& let Err(error) = mir::body::verify(
				&state.mir_body,
				root,
				&state.locals,
				state.label_count,
				&self.signatures,
			) {
			panic!("lowering broke the MIR arena's invariants: {error:?}");
		}
		// Instances are lowered in the order their ids were given, so a
		// function's id is its index.
		debug_assert_eq!(usize::from(id), self.functions.len());
		self.functions.push(mir::Function {
			signature: signature.index,
			origin: mir::Origin::Defined(mir::Code {
				locals: state.locals,
				label_count: state.label_count,
				body: state.mir_body,
				root,
			}),
		});
		// Every instance of an `#[inline]` function is inline: the attribute
		// is on the declaration, and an instance only fills its parameters.
		let mut flags = mir::FunctionFlags::empty();
		if self.sema.decls.functions[usize::from(function)]
			.attributes
			.contains(Attributes::INLINE)
		{
			flags.insert(mir::FunctionFlags::INLINE);
		}
		self.function_flags.push(flags);
		Ok(())
	}

	/// A function the compiler implements, as a function of its own: its
	/// expansion over its own parameters. Only something that needs the
	/// function itself reaches here (an export); a call expands the
	/// intrinsic in place (`lower_intrinsic`) and names no function. The
	/// checker exports no generic function (E2018), so every intrinsic here
	/// takes one scalar per parameter and no type argument.
	fn lower_intrinsic_function(
		&mut self,
		instance: FunctionInstance,
		intrinsic: Intrinsic,
	) -> Result<(), ()> {
		let id = self.ids[&instance];
		let file_id = self.sema.decls.file_id(
			self.sema.decls.functions[usize::from(instance.function)].loc,
		);
		let lowered = self.lower_signature(instance, &[])?;
		let signature = lowered.index;
		let param_types = lowered.params;
		let result_type = lowered.result;
		let mut state = FunctionState {
			file_id,
			frame: self.sema.functions[usize::from(instance.function)]
				.generic_params,
			args: SmallVec::new(),
			instance,
			bindings: Vec::new(),
			locals: Vec::new(),
			mir_body: mir::Body::default(),
			labels: Vec::new(),
			label_count: 0,
			body_index: None,
			copy_out_runs: SmallVec::new(),
			spilled_mem_places: SmallVec::new(),
			full_result_type: result_type,
			root: None,
		};
		// Parameters are the first MIR locals, in order, as in a defined
		// function; each is read once, as its operand.
		let mut operands = Vec::with_capacity(param_types.len());
		for &ty in &param_types {
			let run =
				self.push_locals(&mut state, ty, mir::Mutability::Immutable);
			operands.push(self.read_locals(&mut state, run, ty));
		}
		let root = self.expand_intrinsic(
			&mut state,
			instance,
			intrinsic,
			operands,
			Vec::new(),
			result_type,
		)?;
		if cfg!(debug_assertions)
			&& let Err(error) = mir::body::verify(
				&state.mir_body,
				root,
				&state.locals,
				0,
				&self.signatures,
			) {
			panic!("lowering broke the MIR arena's invariants: {error:?}");
		}
		debug_assert_eq!(usize::from(id), self.functions.len());
		self.functions.push(mir::Function {
			signature,
			origin: mir::Origin::Defined(mir::Code {
				locals: state.locals,
				label_count: 0,
				body: state.mir_body,
				root,
			}),
		});
		self.function_flags.push(mir::FunctionFlags::empty());
		Ok(())
	}

	/// An imported function: its signature, and the import entry naming it.
	/// The host provides it as `module`.`field`.
	fn lower_imported_function(
		&mut self,
		instance: FunctionInstance,
		import: super::decls::ImportIdx,
	) -> Result<(), ()> {
		let id = self.ids[&instance];
		let args: SmallVec<[TypeIndex; 4]> =
			self.sema.types.list(instance.args).into();
		let signature = self.lower_signature(instance, &args)?.index;
		let entry =
			mir::ImportIdx::new(u32::try_from(self.imports.len()).unwrap());
		self.imports.push(mir::Import {
			module: self.sema.decls.imports[usize::from(import)]
				.external_name
				.inner,
			name: self.sema.decls.import_entries
				[&instance.function.loc(&self.sema.decls)]
				.field
				.inner,
			item: mir::Item::Function(id),
		});
		debug_assert_eq!(usize::from(id), self.functions.len());
		self.functions.push(mir::Function {
			signature,
			origin: mir::Origin::Imported(entry),
		});
		self.function_flags.push(mir::FunctionFlags::empty());
		Ok(())
	}

	/// `global`'s backend identity, lowering it the first time: its one Wasm
	/// value's type, and an import entry or its compile-time value.
	pub(super) fn global(
		&mut self,
		global: GlobalInstance,
	) -> Result<mir::GlobalId, ()> {
		if let Some(&id) = self.global_ids.get(&global) {
			return Ok(id);
		}
		let decl = &self.sema.decls.globals[usize::from(global.global)];
		let (file_id, name, mutable, pkg_id, namespace) = (
			self.sema.decls.file_id(decl.loc),
			self.sema.decls.item(decl.loc).name,
			decl.mut_trait_impl_index.is_some(),
			self.sema.decls.package_id(decl.loc),
			decl.loc.namespace,
		);
		let value_type = self.sema.global_value_type(global.global);
		let value_type = if global.args.is_empty() {
			value_type
		} else {
			let pkg_frame = self.sema.package_frame(pkg_id);
			let args: SmallVec<[TypeIndex; 4]> =
				self.sema.types.list(global.args).into();
			let substituted = self.substitute(value_type, pkg_frame, &args);
			self.normalize_type(substituted, file_id, name.span)?
		};
		// The checker proved it one Wasm value: a scalar, which a struct of
		// one (`Meters(u32)`) is too.
		let ty = self.lower_type(value_type, file_id, name.span)?;
		let id = mir::GlobalId::new(u32::try_from(self.globals.len()).unwrap());
		let owner = self.sema.decls.namespaces.owner(namespace);
		let origin = match owner {
			NamespaceOwner::Import(import_index) => {
				let entry = mir::ImportIdx::new(
					u32::try_from(self.imports.len()).unwrap(),
				);
				self.imports.push(mir::Import {
					module: self.sema.decls.imports[usize::from(import_index)]
						.external_name
						.inner,
					name: self.sema.decls.import_entries
						[&global.global.loc(&self.sema.decls)]
						.field
						.inner,
					item: mir::Item::Global(id),
				});
				mir::Origin::Imported(entry)
			}
			_ => {
				let &[scalar] = self
					.sema
					.global_instance_value(self.strings, global)
					.ok_or(())?
				else {
					unreachable!("a global's value is one Wasm value")
				};
				mir::Origin::Defined(match scalar.val {
					Val::I32(bits) => {
						mir::ConstInit::Int(i64::from(bits as i32))
					}
					Val::I64(bits) => mir::ConstInit::Int(bits as i64),
					Val::F32(bits) => {
						mir::ConstInit::Float(f64::from(f32::from_bits(bits)))
					}
					Val::F64(bits) => {
						mir::ConstInit::Float(f64::from_bits(bits))
					}
					Val::MemoryOffset { alloc, offset } => {
						mir::ConstInit::Static {
							entry: self.static_entry(alloc),
							offset: u32::try_from(offset).unwrap(),
						}
					}
					Val::DataEnd { memory } => mir::ConstInit::DataEnd {
						memory: self.memory(memory),
					},
				})
			}
		};
		self.globals.push(mir::Global {
			id,
			ty,
			mutability: if mutable {
				mir::Mutability::Mutable
			} else {
				mir::Mutability::Immutable
			},
			origin,
		});
		self.global_ids.insert(global, id);
		Ok(id)
	}

	/// `memory`'s backend identity, lowered the first time something names
	/// it. Its kind is its `Size`, and its limits are what the checker read
	/// from its `#[memory_limits]`.
	pub(super) fn memory(&mut self, memory: MemoryInstance) -> mir::MemoryId {
		if let Some(&id) = self.memory_ids.get(&memory) {
			return id;
		}
		let memory_type = self.sema.types.intern(Type::Memory {
			memory_index: memory.memory,
			type_args: memory.args,
		});
		let kind = match self.sema.address_primitive(
			self.strings,
			AssumptionEnvIdx::ROOT,
			memory_type,
		) {
			Ok(Some(Primitive::U32)) => mir::MemoryKind::Memory32,
			Ok(Some(Primitive::U64)) => mir::MemoryKind::Memory64,
			_ => unreachable!("a checked memory's `Size` is `u32` or `u64`"),
		};
		let id =
			mir::MemoryId::new(u32::try_from(self.memories.len()).unwrap());
		// Checked against the memory's `Size`: a count of pages it holds.
		let limits =
			self.sema.decls.memories[usize::from(memory.memory)].limits;
		let pages =
			|bound: Option<Spanned<u64>>| bound.map(|pages| pages.inner);
		let owner = self.sema.decls.namespaces.owner(
			self.sema.decls.memories[usize::from(memory.memory)]
				.loc
				.namespace,
		);
		let origin = match owner {
			NamespaceOwner::Import(import_index) => {
				let entry = mir::ImportIdx::new(
					u32::try_from(self.imports.len()).unwrap(),
				);
				self.imports.push(mir::Import {
					module: self.sema.decls.imports[usize::from(import_index)]
						.external_name
						.inner,
					name: self.sema.decls.import_entries
						[&memory.memory.loc(&self.sema.decls)]
						.field
						.inner,
					item: mir::Item::Memory(id),
				});
				mir::Origin::Imported(entry)
			}
			_ => mir::Origin::Defined(()),
		};
		self.memories.push(mir::MemoryInfo {
			id,
			kind,
			min_pages: pages(limits.min_pages),
			max_pages: pages(limits.max_pages),
			origin,
		});
		self.memory_ids.insert(memory, id);
		id
	}

	/// The memory a concrete `Type::Memory` names, with its captured arguments
	/// normalized so equivalent constant spellings share one backend identity.
	pub(super) fn memory_of_type(
		&mut self,
		memory: TypeIndex,
	) -> mir::MemoryId {
		let Ok(memory) = self.sema.normalize(
			self.strings,
			AssumptionEnvIdx::ROOT,
			memory,
			NormalizationDepth::Deep,
			RewriteMode::TypesAndValues,
		) else {
			unreachable!("a concrete memory type normalizes")
		};
		let Type::Memory {
			memory_index,
			type_args,
		} = *self.sema.types.resolve(memory)
		else {
			unreachable!("a checked place or pointer is in a declared memory")
		};
		self.memory(MemoryInstance {
			memory: memory_index,
			args: type_args,
		})
	}

	/// Whether parameter `param_index` of `function`, of the concrete type
	/// `inst_ty`, gives a value back: a `&mut` one whose `CopyOut` is not
	/// `()`. A type the solver cannot answer is reported as
	/// `normalize_type` reports one.
	fn is_copy_out_param(
		&mut self,
		function: FunctionIdx,
		param_index: usize,
		inst_ty: TypeIndex,
		(file_id, span): (FileId, TextSpan),
	) -> Result<bool, ()> {
		if self.sema.functions[usize::from(function)].param_mode(param_index)
			!= BindingMode::Borrowed(BorrowMode::Exclusive)
		{
			return Ok(false);
		}
		match self.sema.stack_value_copy_out(
			self.strings,
			AssumptionEnvIdx::ROOT,
			inst_ty,
		) {
			Ok(copy_out) => Ok(copy_out != TypeIndex::UNIT),
			Err(_) => {
				self.unsupported(
					file_id,
					span,
					"a parameter whose copy-out does not normalize",
				)?;
				unreachable!()
			}
		}
	}

	/// `instance`'s lowered MIR signature, parameter types, and `&mut`
	/// copy-out parameters.
	fn lower_signature(
		&mut self,
		instance: FunctionInstance,
		args: &[TypeIndex],
	) -> Result<LoweredSignature, ()> {
		let function = instance.function;
		let (generic_params, param_list, return_type) = {
			let signature = &self.sema.functions[usize::from(function)];
			(
				signature.generic_params,
				signature.param_types(),
				signature.return_type(),
			)
		};
		let file_id = self
			.sema
			.decls
			.file_id(self.sema.decls.functions[usize::from(function)].loc);
		let name_span = self.sema.decls.name(function).span;
		assert_eq!(
			self.sema.generic_frames.identity_args(generic_params).len(),
			args.len(),
			"an instance has an argument for every parameter in its chain"
		);

		let mut params = Vec::with_capacity(param_list.len());
		let mut copy_outs = SmallVec::<[CopyOutParam; 2]>::new();
		for at in 0..param_list.len() {
			let ty = param_list.get(&self.sema.types, at);
			let ty = self.instantiate(ty, args);
			let copy_out =
				self.is_copy_out_param(function, at, ty, (file_id, name_span))?;
			let lowered = self.lower_type(ty, file_id, name_span)?;
			if copy_out {
				copy_outs.push(CopyOutParam {
					param: ParamIdx::new(at as u32),
					ty: lowered,
				});
			}
			params.push(lowered);
		}
		let return_type = self.instantiate(return_type, args);
		let declared_result =
			self.lower_type(return_type, file_id, name_span)?;

		let param_scalars: Vec<mir::ValueType> = params
			.iter()
			.flat_map(|ty| self.signatures.scalars(ty))
			.copied()
			.collect();
		let mut result_scalars =
			self.signatures.scalars(&declared_result).to_vec();
		for out in &copy_outs {
			result_scalars.extend_from_slice(self.signatures.scalars(&out.ty));
		}
		let result = self.signatures.value_of(&result_scalars);
		let index = self.signatures.intern(&param_scalars, &result_scalars);
		Ok(LoweredSignature {
			index,
			params,
			result,
			copy_outs,
		})
	}

	/// `ty`, written where `frame`'s parameters are in scope, with `args` for
	/// them. Not normalized: `lower_type` normalizes what it lowers.
	/// A signature's type in an instance: concrete.
	fn instantiate(&mut self, ty: FrameType, args: &[TypeIndex]) -> TypeIndex {
		let ty = self.sema.instantiate(ty, args);
		debug_assert!(
			!self.sema.types.has_param(ty),
			"an instance's types are concrete"
		);
		ty
	}

	fn substitute(
		&mut self,
		ty: TypeIndex,
		frame: GenericFrameIdx,
		args: &[TypeIndex],
	) -> TypeIndex {
		let ty = self.sema.types.substitute(
			ty,
			Substitution {
				frames: &self.sema.generic_frames,
				frame,
				args,
			},
		);
		debug_assert!(
			!self.sema.types.has_param(ty),
			"an instance's types are concrete"
		);
		ty
	}

	/// The concrete type of `pattern` in this instance.
	fn pattern_ty(
		&mut self,
		body: &Body,
		state: &FunctionState,
		pattern: PatIdx,
	) -> TypeIndex {
		let ty =
			body.resolve_ty(&mut self.sema.types, body.pattern_ty(pattern));
		self.substitute(ty, state.frame, &state.args)
	}

	/// The primitive `expr`'s type is held as, in this instance (an enum's
	/// its repr's), or `None` for a diverging one: a primitive operator's
	/// operand, whose source type picks the operator's opcode.
	fn operand_primitive(
		&mut self,
		body: &Body,
		state: &FunctionState,
		expr: ExprIdx,
	) -> Result<Option<Primitive>, ()> {
		let ty = self.expr_ty(body, state, expr);
		if ty == TypeIndex::NEVER {
			return Ok(None);
		}
		let primitive =
			self.scalar_primitive(ty, state.file_id, body.span(expr))?;
		assert!(
			primitive.is_some(),
			"a primitive operator's operand is a primitive"
		);
		Ok(primitive)
	}

	/// The primitive a value of `ty` is held as, an enum its repr's (`Bool`
	/// a `u8`), or `None` for any other type: what an operator's opcode and
	/// an integer pattern's bits are read as.
	pub(super) fn scalar_primitive(
		&mut self,
		ty: TypeIndex,
		file_id: FileId,
		span: TextSpan,
	) -> Result<Option<Primitive>, ()> {
		let ty = self.normalize_type(ty, file_id, span)?;
		match *self.sema.types.resolve(ty) {
			Type::Enum { enum_index, .. } => {
				let repr = self.sema.enums[usize::from(enum_index)].repr;
				self.scalar_primitive(repr, file_id, span)
			}
			_ => Ok(Primitive::of(ty)),
		}
	}

	/// The concrete type of `expr` in this instance.
	fn expr_ty(
		&mut self,
		body: &Body,
		state: &FunctionState,
		expr: ExprIdx,
	) -> TypeIndex {
		let ty = body.resolve_ty(&mut self.sema.types, body.ty(expr));
		self.substitute(ty, state.frame, &state.args)
	}

	fn lower_body(
		&mut self,
		instance: FunctionInstance,
		body_index: BodyIdx,
		body: &Body,
		signature: &LoweredSignature,
	) -> Result<FunctionState, ()> {
		let function = instance.function;
		let file_id = self
			.sema
			.decls
			.file_id(self.sema.decls.functions[usize::from(function)].loc);
		let frame = self.sema.functions[usize::from(function)].generic_params;
		let args: SmallVec<[TypeIndex; 4]> =
			self.sema.types.list(instance.args).into();

		if body.params().len() != signature.params.len() {
			self.unsupported(
				file_id,
				self.sema.decls.name(function).span,
				"a parameter list that does not match its checked signature",
			)?;
		}

		let mut state = FunctionState {
			file_id,
			frame,
			args,
			instance,
			bindings: vec![LocalRun::EMPTY; body.locals().len()],
			locals: Vec::new(),
			mir_body: mir::Body::default(),
			labels: vec![None; body.scope_count()],
			label_count: 0,
			body_index: Some(body_index),
			copy_out_runs: SmallVec::new(),
			spilled_mem_places: SmallVec::new(),
			full_result_type: signature.result,
			root: None,
		};

		// Parameters' scalars are the first MIR locals, in order, as the
		// signature lists them. Graph construction and linearization consume
		// that order. An unnamed parameter still gets its locals, so the rest
		// stay positional.
		let mut param_runs = Vec::with_capacity(body.params().len());
		for (position, binding) in body.params().iter().enumerate() {
			let is_mut = binding
				.is_some_and(|local| body.local(local).mut_span.is_some())
				|| signature
					.copy_outs
					.iter()
					.any(|out| usize::from(out.param) == position);
			let mutability = if is_mut {
				mir::Mutability::Mutable
			} else {
				mir::Mutability::Immutable
			};
			let run = self.push_locals(
				&mut state,
				signature.params[position],
				mutability,
			);
			param_runs.push(run);
			if let Some(local) = binding {
				state.bindings[usize::from(*local)] = run;
			}
		}
		for out in &signature.copy_outs {
			state.copy_out_runs.push(param_runs[usize::from(out.param)]);
		}
		// Every other local, in declaration order: a loop's parameters,
		// declared together, are consecutive, as its `Loop` names them.
		for (tir_index, local) in body.locals().iter().enumerate() {
			if body
				.params()
				.iter()
				.flatten()
				.any(|&p| usize::from(p) == tir_index)
			{
				continue;
			}
			let ty = body.resolve_ty(&mut self.sema.types, local.ty);
			let ty = self.substitute(ty, frame, &state.args);
			let ty = self.lower_type(ty, file_id, local.name.span)?;
			let mutability = if local.mut_span.is_some() {
				mir::Mutability::Mutable
			} else {
				mir::Mutability::Immutable
			};
			state.bindings[tir_index] =
				self.push_locals(&mut state, ty, mutability);
		}
		// A local `&mut` binding is another name for the stack place it
		// borrows: it reads and writes that place's locals. The checker
		// gives each such local one origin, a place a name can stand for.
		let aliases: Vec<(usize, PlaceIdx)> = self.sema.body_ownership
			[usize::from(body_index)]
		.as_ref()
		.map(|graph| {
			(0..body.locals().len())
				.filter_map(|at| {
					let LoanSlot::Loan(loan) =
						graph.local_slot(LocalIdx::new(at as u32))
					else {
						return None;
					};
					let loan = graph.loan(loan);
					(loan.mode == BorrowMode::Exclusive && !loan.is_address)
						.then_some(())
						.and_then(|()| Some((at, loan.place()?)))
				})
				.collect()
		})
		.unwrap_or_default();
		for (at, origin) in aliases {
			if body.place_memory(origin).is_some() {
				continue;
			}
			if let Some(run) = self.stack_place_run(body, &mut state, origin)? {
				state.bindings[at] = run;
			}
		}

		let root = self.lower_expr(body, &mut state, body.root())?;
		let root = if state.copy_out_runs.is_empty()
			|| state.ty(root) == mir::ValueType::Never
		{
			root
		} else {
			self.pack_copy_out_return(&mut state, Some(root))
		};
		let root_ty = state.ty(root);
		state.root = Some(root);
		if root_ty != signature.result
			&& root_ty != mir::ValueType::Never
			&& root_ty != mir::ValueType::Unit
		{
			self.unsupported(
				file_id,
				body.span(body.root()),
				"a function body whose type differs from its declared result",
			)?;
		}

		Ok(state)
	}

	/// Packs a function's declared return value (if any) followed by the final
	/// values of every `&mut` copy-out parameter into `state.full_result_type`.
	fn pack_copy_out_return(
		&mut self,
		state: &mut FunctionState,
		value: Option<mir::ExprId>,
	) -> mir::ExprId {
		let mut prefix = Vec::new();
		let mut parts = Vec::new();
		if let Some(val) = value {
			let val_ty = state.ty(val);
			if val_ty == mir::ValueType::Never {
				return val;
			}
			if val_ty == mir::ValueType::Unit {
				prefix.push(val);
			} else {
				parts.push(val);
			}
		}
		for idx in 0..state.copy_out_runs.len() {
			for local in state.copy_out_runs[idx].locals() {
				let ty = state.locals[usize::from(local)].ty;
				parts.push(state.push(mir::ExprKind::LocalGet { local }, ty));
			}
		}
		let packed = match parts.len() {
			0 => state.push(mir::ExprKind::Noop, mir::ValueType::Unit),
			1 => parts[0],
			_ => {
				let values = state.list(parts);
				state.push(
					mir::ExprKind::Values { values },
					state.full_result_type,
				)
			}
		};
		self.sequence(state, prefix, packed)
	}

	fn lower_expr(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		expr: ExprIdx,
	) -> Result<mir::ExprId, ()> {
		let declared = self.expr_ty(body, state, expr);
		let ty = self.lower_type(declared, state.file_id, body.span(expr))?;
		let kind = body.kind(expr);
		if matches!(*self.sema.types.resolve(declared), Type::Singleton { .. })
			&& matches!(
				kind,
				ExprKind::Int(_)
					| ExprKind::Char(_)
					| ExprKind::PrimitiveUnary { .. }
					| ExprKind::Const { .. }
					| ExprKind::AbstractConst { .. }
					| ExprKind::ConstParam { .. }
			) {
			return Ok(state.push(mir::ExprKind::Noop, mir::ValueType::Unit));
		}
		match kind {
			ExprKind::Int(bits) => {
				let kind = match ty {
					mir::ValueType::F32 | mir::ValueType::F64 => {
						mir::ExprKind::Float { value: bits as f64 }
					}
					_ => mir::ExprKind::Int { value: bits as i64 },
				};
				Ok(state.push(kind, ty))
			}
			ExprKind::Float(literal) => {
				let target = match ty {
					mir::ValueType::F32 => TypeIndex::F32,
					mir::ValueType::F64 => TypeIndex::F64,
					_ => unreachable!(
						"a float needs a concrete type before lowering"
					),
				};

				let value = self
					.sema
					.read_float_literal(literal, target)
					.ok()
					.ok_or(())?;
				Ok(state.push(mir::ExprKind::Float { value }, ty))
			}
			ExprKind::Local(local) => {
				let run = state.bindings[usize::from(local)];
				Ok(self.read_locals(state, run, ty))
			}
			ExprKind::PrimitiveUnary { op, operand } => {
				if ty == mir::ValueType::Never {
					// The operand diverges, so the operator never runs. Do
					// not make a `Never`-typed instruction out of it; the
					// operand's own expression already carries the
					// divergence and the effects that preceded it.
					debug_assert_eq!(body.ty(operand), TypeIndex::NEVER);
					let operand = self.lower_expr(body, state, operand)?;
					#[cfg(debug_assertions)]
					debug_assert_eq!(state.ty(operand), mir::ValueType::Never);
					return Ok(operand);
				}
				let primitive = self
					.operand_primitive(body, state, operand)?
					.expect("a diverging operand makes the operator `!`");
				let value = self.lower_expr(body, state, operand)?;
				let value = primitive_unary(state, op, primitive, value, ty);
				Ok(canonical_narrow(state, value, primitive))
			}
			ExprKind::PrimitiveBinary { op, lhs, rhs } => {
				if matches!(op, BinaryOp::And | BinaryOp::Or) {
					return self.lower_short_circuit(body, state, op, lhs, rhs);
				}
				if ty == mir::ValueType::Never {
					// A `Never` result means both operands diverge, so the
					// operator is never applied and the right operand is
					// never evaluated.
					debug_assert_eq!(body.ty(rhs), TypeIndex::NEVER);
					let left = self.lower_expr(body, state, lhs)?;
					#[cfg(debug_assertions)]
					debug_assert_eq!(state.ty(left), mir::ValueType::Never);
					return Ok(left);
				}
				// From the operand that has a value: both diverging made the
				// operator `!` above.
				let primitive =
					match self.operand_primitive(body, state, lhs)? {
						Some(primitive) => primitive,
						None => self
							.operand_primitive(body, state, rhs)?
							.expect("one operand has a value"),
					};
				let lhs = self.lower_expr(body, state, lhs)?;
				let rhs = self.lower_expr(body, state, rhs)?;
				let Some(kind) = binary_kind(op, primitive, lhs, rhs) else {
					self.unsupported(
						state.file_id,
						body.span(expr),
						"an assignment operator in a value position",
					)?;
					unreachable!()
				};
				let compare = matches!(kind, mir::ExprKind::Compare { .. });
				let value = state.push(kind, ty);
				if compare {
					return Ok(value);
				}
				Ok(canonical_narrow(state, value, primitive))
			}
			ExprKind::Call {
				function,
				type_args,
				args,
			}
			| ExprKind::AbstractCall {
				method: function,
				type_args,
				args,
			} => self.lower_call(
				body, state, expr, function, type_args, None, args, ty,
			),
			ExprKind::MethodCall {
				function,
				type_args,
				receiver,
				args,
			}
			| ExprKind::AbstractMethodCall {
				method: function,
				type_args,
				receiver,
				args,
			} => self.lower_call(
				body,
				state,
				expr,
				function,
				type_args,
				Some(receiver),
				args,
				ty,
			),
			// A function item's value is zero-sized; a call of it names its
			// function by its type. A global's handle is too: `Global::get`
			// names the global by its type argument, and a memory intrinsic
			// its memory.
			ExprKind::Function { .. }
			| ExprKind::Global(_)
			| ExprKind::Memory(_) => Ok(state.push(mir::ExprKind::Noop, ty)),
			ExprKind::Tuple { elements, order } => {
				// A zero-slot tuple need not be empty. Evaluate its elements;
				// `build_aggregate` erases their values, not their effects.
				let mut prefix = Vec::new();
				let values = self.lower_element_list(
					body,
					state,
					elements,
					order,
					&mut prefix,
				)?;
				let value =
					self.build_aggregate(body, state, expr, values, ty)?;
				Ok(self.sequence(state, prefix, value))
			}
			ExprKind::StructConstructor {
				struct_index: _,
				fields,
			} => {
				let mut prefix = Vec::new();
				let values = self.lower_aggregate_elements(
					body,
					state,
					expr,
					fields,
					&mut prefix,
				)?;
				let value =
					self.build_aggregate(body, state, expr, values, ty)?;
				Ok(self.sequence(state, prefix, value))
			}
			ExprKind::FieldAccess { object, field, .. } => {
				self.lower_field_access(body, state, expr, object, field, ty)
			}
			ExprKind::Block {
				scope,
				statements,
				result,
			} => {
				let mut lowered = Vec::new();
				for &statement in body.args(statements) {
					lowered.push(self.lower_expr(body, state, statement)?);
				}
				if let Some(result) = result {
					lowered.push(self.lower_expr(body, state, result)?);
				}
				// Lowered first, so a `break` inside has already given the
				// scope its label if it needs one.
				Ok(state.block(scope, lowered, ty))
			}
			ExprKind::Loop {
				scope,
				entry,
				body: loop_body,
			} => self.lower_loop(body, state, scope, entry, loop_body, ty),
			ExprKind::Break { target, value } => {
				let value = match value {
					Some(value) => Some(self.lower_expr(body, state, value)?),
					None => None,
				};
				let label = state.label(body.target_scope(target));
				Ok(state.push(mir::ExprKind::Break { label, value }, ty))
			}
			ExprKind::Continue { target, value } => {
				let value = match value {
					Some(value) => {
						let value = self.lower_expr(body, state, value)?;
						if state.ty(value) == mir::ValueType::Never {
							return Ok(value);
						}
						Some(value)
					}
					None => None,
				};
				let label = state.label(body.target_scope(target));
				Ok(state.push(mir::ExprKind::Continue { label, value }, ty))
			}
			ExprKind::IfElse {
				condition,
				then_block,
				else_block,
			} => {
				let condition = self.lower_expr(body, state, condition)?;
				let then = self.lower_expr(body, state, then_block)?;
				let otherwise = match else_block {
					Some(else_block) => {
						Some(self.lower_expr(body, state, else_block)?)
					}
					None => None,
				};
				Ok(state.push(
					mir::ExprKind::IfElse {
						condition,
						then,
						otherwise,
					},
					ty,
				))
			}
			ExprKind::Char(value) => {
				let codepoint = i64::from(u32::from(value));
				// The `Char` struct is its one `u32` codepoint; `coerce_char`
				// gives a character literal an integer type when its context
				// is one.
				debug_assert!(
					ty.is_integer(),
					"a character literal's type is an integer"
				);
				Ok(state.push(mir::ExprKind::Int { value: codepoint }, ty))
			}
			ExprKind::Match { scrutinee, arms } => {
				self.lower_match(body, state, scrutinee, arms, ty)
			}
			// A constant holding data in no memory, placed here.
			ExprKind::Const { constant, .. }
				if self.sema.types.is_unplaced(
					self.sema.constants[usize::from(constant)]
						.ty()
						.as_written(),
				) =>
			{
				self.lower_static(body, state, expr, ty)
			}
			ExprKind::Const {
				constant,
				type_args,
			}
			| ExprKind::AbstractConst {
				constant,
				type_args,
			} => self.lower_constant(body, state, expr, constant, type_args, ty),
			ExprKind::ConstParam { param } => {
				self.lower_const_param(body, state, expr, param, ty)
			}
			ExprKind::MaterializeSingleton { expr: inner, value } => {
				let inner = self.lower_expr(body, state, inner)?;
				let materialized =
					self.lower_const_param(body, state, expr, value, ty)?;
				Ok(self.sequence(state, vec![inner], materialized))
			}
			ExprKind::String(_)
			| ExprKind::Array { .. }
			| ExprKind::ArrayRepeat { .. }
			| ExprKind::Static { .. } => self.lower_static(body, state, expr, ty),
			ExprKind::LocalDeclaration { pattern, value } => {
				self.lower_local_declaration(body, state, value, pattern, ty)
			}
			ExprKind::Assign { target, value } => {
				let value = self.lower_expr(body, state, value)?;
				self.write_target(body, state, target, value)
			}
			ExprKind::PrimitiveCompoundAssign { op, target, value } => self
				.lower_primitive_compound_assign(
					body,
					state,
					target,
					value,
					op,
					body.span(expr),
				),
			ExprKind::ConcreteCompoundAssign {
				method,
				type_args,
				target,
				value,
			}
			| ExprKind::AbstractCompoundAssign {
				method,
				type_args,
				target,
				value,
			} => self.lower_compound_assign_call(
				body,
				state,
				target,
				value,
				method,
				type_args,
				body.span(expr),
			),
			ExprKind::Drop { value } => {
				let value = self.lower_expr(body, state, value)?;
				Ok(state.push(mir::ExprKind::Drop { value }, ty))
			}
			ExprKind::Load(place) => self.lower_load(body, state, place, ty),
			ExprKind::AddressOf { place, .. } => {
				self.lower_address_of(body, state, place, ty)
			}
			ExprKind::Borrow { mode, place } => {
				if mode == BorrowMode::Exclusive
					&& body.place_memory(place).is_some()
				{
					let (loaded, spilled) =
						self.lower_load_and_spill_place(body, state, place)?;
					if let Some(spilled) = spilled {
						state.spilled_mem_places.push((place, spilled));
					}
					Ok(loaded)
				} else {
					self.lower_place_read(body, state, place, ty)
				}
			}
			ExprKind::Store { place, value } => {
				self.lower_store(body, state, place, value)
			}
			ExprKind::PrimitiveCompoundStore { op, place, value } => self
				.lower_compound_store(
					body,
					state,
					place,
					value,
					places::Operation::Primitive(op),
					body.span(expr),
				),
			ExprKind::ConcreteCompoundStore {
				method,
				type_args,
				place,
				value,
			}
			| ExprKind::AbstractCompoundStore {
				method,
				type_args,
				place,
				value,
			} => self.lower_compound_store(
				body,
				state,
				place,
				value,
				places::Operation::Method { method, type_args },
				body.span(expr),
			),
			ExprKind::Return { value } => {
				let value = match value {
					Some(value) => Some(self.lower_expr(body, state, value)?),
					None => None,
				};
				let value = if state.copy_out_runs.is_empty() {
					value
				} else {
					let packed = self.pack_copy_out_return(state, value);
					if state.ty(packed) == mir::ValueType::Never {
						return Ok(packed);
					}
					Some(packed)
				};
				Ok(state.push(mir::ExprKind::Return { value }, ty))
			}

			// A call of a function value lowers to `call_ref`, which needs a
			// function reference type MIR does not have yet.
			ExprKind::CallRef { .. } => {
				self.unsupported(
					state.file_id,
					body.span(expr),
					"a call of a function reference (`call_ref`)",
				)?;
				unreachable!()
			}
			// The checker reported it, and lowering runs only on a program
			// with no errors.
			ExprKind::Error => unreachable!("lowering an erroneous body"),
			// Only a variant's body is one, and a constant's body is
			// evaluated, never lowered: a use of the variant is a `Const`.
			ExprKind::NextDiscriminant(_) => {
				unreachable!("lowering a constant's body")
			}
		}
	}

	/// The MIR node for a direct call to `callee`. `arguments` are already
	/// lowered in evaluation order.
	fn build_call(
		&mut self,
		state: &mut FunctionState,
		callee: mir::FunctionId,
		arguments: Vec<mir::ExprId>,
		ty: mir::ValueType,
	) -> mir::ExprId {
		let args = state.list(arguments);
		state.push(
			mir::ExprKind::Call {
				function: callee,
				args,
			},
			ty,
		)
	}

	/// Whether `function` is `PartialEq`'s `ne` (`Some(true)`) or `eq`
	/// (`Some(false)`), which the compiler supplies for a structurally equal
	/// type; `None` for any other function.
	fn supplied_equality(&self, function: FunctionIdx) -> Option<bool> {
		let operators = &self.sema.operators;
		let is = |op| operators.binary(op).map(|m| m.method) == Some(function);
		if is(BinaryOp::Eq) {
			Some(false)
		} else if is(BinaryOp::NotEq) {
			Some(true)
		} else {
			None
		}
	}

	/// `PartialEq::eq`, or `ne` when `ne`, of a structurally equal type,
	/// which the compiler supplies: both operands evaluated once, in order,
	/// then compared scalar by scalar, the results joined by `and` (`or` for
	/// `ne`). Every scalar of a structurally equal value is an integer, so
	/// bit equality is its equality; a zero-sized one is always equal.
	fn lower_supplied_equality(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		receiver: Option<ExprIdx>,
		args: ExprIdx,
		ne: bool,
		ty: mir::ValueType,
	) -> Result<mir::ExprId, ()> {
		let mut prefix = Vec::new();
		let (lhs, rhs) = match receiver {
			Some(receiver) => {
				let lhs = self.lower_expr(body, state, receiver)?;
				if state.ty(lhs) == mir::ValueType::Never {
					return Ok(lhs);
				}
				let (set, lhs) = self.temporary(state, lhs);
				prefix.push(set);
				let rhs = self.lower_expr(body, state, args)?;
				if state.ty(rhs) == mir::ValueType::Never {
					return Ok(self.sequence(state, prefix, rhs));
				}
				let (set, rhs) = self.temporary(state, rhs);
				prefix.push(set);
				(lhs, rhs)
			}
			// Named by path (`PartialEq::eq(a, b)`): `args` holds both
			// operands, the scalars of one after the other's.
			None => {
				let both = self.lower_expr(body, state, args)?;
				if state.ty(both) == mir::ValueType::Never {
					return Ok(both);
				}
				let (set, both) = self.temporary(state, both);
				prefix.push(set);
				let len = both.len / 2;
				let lhs = LocalRun {
					start: both.start,
					len,
				};
				let rhs = LocalRun {
					start: both.start + len,
					len,
				};
				(lhs, rhs)
			}
		};
		let (compare, join) = if ne {
			(mir::CompareOp::Ne, mir::BinaryOp::Or)
		} else {
			(mir::CompareOp::Eq, mir::BinaryOp::And)
		};
		let mut value = None;
		for (left, right) in lhs.locals().zip(rhs.locals()) {
			let scalar = state.locals[usize::from(left)].ty;
			let lhs =
				state.push(mir::ExprKind::LocalGet { local: left }, scalar);
			let rhs =
				state.push(mir::ExprKind::LocalGet { local: right }, scalar);
			let test = state.push(
				mir::ExprKind::Compare {
					op: compare,
					lhs,
					rhs,
				},
				ty,
			);
			value = Some(match value {
				None => test,
				Some(lhs) => state.push(
					mir::ExprKind::Binary {
						op: join,
						lhs,
						rhs: test,
					},
					ty,
				),
			});
		}
		let value = value.unwrap_or_else(|| {
			state.push(
				mir::ExprKind::Int {
					value: i64::from(!ne),
				},
				ty,
			)
		});
		Ok(self.sequence(state, prefix, value))
	}

	/// A call of `function` with `type_args`, as `Call`/`AbstractCall` hold
	/// it, or, with a `receiver`, as `MethodCall`/`AbstractMethodCall` do.
	/// `args` is the value of the parameters after the receiver.
	fn lower_call(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		expr: ExprIdx,
		function: FunctionIdx,
		type_args: GenericArgs,
		receiver: Option<ExprIdx>,
		args: ExprIdx,
		ty: mir::ValueType,
	) -> Result<mir::ExprId, ()> {
		let span = body.span(expr);
		let (callee, dispatch) =
			self.resolve_call(body, state, function, type_args, span)?;
		if matches!(dispatch, Dispatch::Supplied)
			&& let Some(ne) = self.supplied_equality(callee.function)
		{
			return self
				.lower_supplied_equality(body, state, receiver, args, ne, ty);
		}
		let mut prefix = Vec::new();
		let receiver = match (receiver, dispatch) {
			(Some(receiver), Dispatch::Direct) => {
				Some(self.lower_expr(body, state, receiver)?)
			}
			// A function item is zero-sized: it runs for its effects, before
			// the arguments, and is no parameter of the item's function.
			(Some(receiver), Dispatch::Supplied) => {
				return self
					.lower_supplied(body, state, expr, callee, receiver, ty);
			}
			(Some(receiver), Dispatch::Item) => {
				let receiver = self.lower_expr(body, state, receiver)?;
				if state.ty(receiver) == mir::ValueType::Never {
					return Ok(receiver);
				}
				prefix.push(receiver);
				None
			}
			// Named by path (`Slice::len(s)`): its one parameter, `self`, is
			// the receiver.
			(None, Dispatch::Supplied) => {
				return self
					.lower_supplied(body, state, expr, callee, args, ty);
			}
			(None, _) => None,
		};
		if let FunctionImplementation::Intrinsic(intrinsic) =
			self.sema.function_implementations[usize::from(callee.function)]
		{
			debug_assert!(receiver.is_none(), "an intrinsic is no method");
			let call = self.lower_intrinsic(
				body, state, expr, callee, intrinsic, args, ty,
			)?;
			return Ok(self.sequence(state, prefix, call));
		}
		let callee_id = self.enqueue_from(state, callee, span)?;
		// The checked signature's count; nothing about the callee is
		// lowered for it.
		let param_count = self.sema.functions[usize::from(callee.function)]
			.param_types()
			.len();
		// A lone remaining parameter is its value, so it must not be
		// unpacked even when that value is itself a tuple.
		let remaining = param_count - usize::from(receiver.is_some());
		let arguments = if remaining == 1 {
			vec![self.lower_expr(body, state, args)?]
		} else {
			self.lower_arguments(body, state, args, &mut prefix)?
		};
		let mut call_arguments = Vec::with_capacity(arguments.len() + 1);
		if let Some(receiver) = receiver {
			// Reordering or spilling the remaining arguments puts them in
			// `prefix`, which runs before the call's own arguments. Carry the
			// receiver through a temporary so it still runs first.
			let receiver = if prefix.is_empty() {
				receiver
			} else {
				let (set, get) = self.spill(state, receiver);
				prefix.insert(0, set);
				get
			};
			call_arguments.push(receiver);
		}
		call_arguments.extend(arguments);
		// Called as a value, a function gives its whole `Call::Result`,
		// copy-outs included, as the call's value: nothing is written back.
		let callee_copy_outs = match dispatch {
			Dispatch::Item => SmallVec::new(),
			Dispatch::Direct | Dispatch::Supplied => {
				self.callee_copy_outs(callee, state.file_id, span)?
			}
		};
		if callee_copy_outs.is_empty() {
			let call = self.build_call(state, callee_id, call_arguments, ty);
			return Ok(self.sequence(state, prefix, call));
		}
		self.lower_call_with_copy_outs(
			body,
			state,
			expr,
			callee_id,
			call_arguments,
			&callee_copy_outs,
			ty,
			prefix,
		)
	}

	/// Lowers a call whose callee returns `(declared_result, copy_outs...)`,
	/// writing each copy-out value back to its caller target.
	#[allow(clippy::too_many_arguments)]
	fn lower_call_with_copy_outs(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		call_expr: ExprIdx,
		callee_id: mir::FunctionId,
		call_arguments: Vec<mir::ExprId>,
		copy_outs: &[CopyOutParam],
		declared_ty: mir::ValueType,
		mut prefix: Vec<mir::ExprId>,
	) -> Result<mir::ExprId, ()> {
		let mut full_scalars = self.signatures.scalars(&declared_ty).to_vec();
		for out in copy_outs {
			full_scalars.extend_from_slice(self.signatures.scalars(&out.ty));
		}
		let full_ty = self.signatures.value_of(&full_scalars);
		let call = self.build_call(state, callee_id, call_arguments, full_ty);
		let (call_set, result_run) = self.temporary(state, call);
		prefix.push(call_set);

		let declared_len =
			u32::try_from(self.signatures.scalars(&declared_ty).len()).unwrap();
		let declared_run = result_run.slice(ScalarRange::new(0, declared_len));
		let mut offset = declared_len;

		for &out in copy_outs {
			let out_len =
				u32::try_from(self.signatures.scalars(&out.ty).len()).unwrap();
			let out_val = self.read_locals(
				state,
				result_run.slice(ScalarRange::new(offset, out_len)),
				out.ty,
			);
			offset += out_len;

			let wb =
				self.write_back_copy_out(body, state, call_expr, out, out_val)?;
			if let Some(wb) = wb {
				prefix.push(wb);
			}
		}

		let result = self.read_locals(state, declared_run, declared_ty);
		Ok(self.sequence(state, prefix, result))
	}

	/// Reads the value of any unified [`PlaceIdx`] (stack or linear memory).
	fn lower_place_read(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		place: PlaceIdx,
		ty: mir::ValueType,
	) -> Result<mir::ExprId, ()> {
		let data = *body.place(place);
		if body.place_memory(place).is_some() {
			return self.lower_load(body, state, place, ty);
		}
		match data.kind {
			PlaceKind::Local(local) => Ok(self.read_locals(
				state,
				state.bindings[usize::from(local)],
				ty,
			)),
			PlaceKind::Temp(expr) | PlaceKind::Static(expr) => {
				self.lower_expr(body, state, expr)
			}
			PlaceKind::Field { object, field, .. } => {
				let object_ty = body
					.resolve_ty(&mut self.sema.types, body.place(object).ty);
				let object_ty =
					self.substitute(object_ty, state.frame, &state.args);
				let object_mir_ty =
					self.lower_type(object_ty, state.file_id, data.span)?;
				let object_val =
					self.lower_place_read(body, state, object, object_mir_ty)?;
				if state.ty(object_val) == mir::ValueType::Never {
					return Ok(object_val);
				}
				let range =
					self.field_range(object_ty, state, field, data.span)?;
				let (set, run) = self.temporary(state, object_val);
				let read = self.read_locals(state, run.slice(range), ty);
				Ok(self.sequence(state, vec![set], read))
			}
			PlaceKind::Deref { .. } | PlaceKind::Element { .. } => {
				unreachable!("memory place handled above")
			}
		}
	}

	/// Emits the write-back store/assign for one `&mut` copy-out parameter, or
	/// drops the value if the caller borrowed an unnamed temporary.
	fn write_back_copy_out(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		call_expr: ExprIdx,
		out: CopyOutParam,
		out_val: mir::ExprId,
	) -> Result<Option<mir::ExprId>, ()> {
		let target_place = state.body_index.and_then(|b_idx| {
			self.sema.body_ownership[usize::from(b_idx)]
				.as_ref()?
				.write_back_target(call_expr, out.param)
		});
		if let Some(place) = target_place {
			if body.place_memory(place).is_some() {
				if let Some(pos) = state
					.spilled_mem_places
					.iter()
					.rposition(|&(p, _)| p == place)
				{
					let (_, spilled) = state.spilled_mem_places.remove(pos);
					return Ok(Some(
						self.lower_store_spilled_place(state, spilled, out_val),
					));
				}
				return Ok(Some(
					self.lower_store_value(body, state, place, out_val)?,
				));
			}
			if let Some(run) = self.stack_place_run(body, state, place)? {
				return Ok(Some(self.write_locals(state, run, out_val)));
			}
		}
		Ok((out.ty != mir::ValueType::Unit).then(|| {
			state.push(
				mir::ExprKind::Drop { value: out_val },
				mir::ValueType::Unit,
			)
		}))
	}

	/// The MIR [`LocalRun`] for a stack place (`Local` or nested `Field`s on
	/// one), or `None` for a temporary/static place.
	fn stack_place_run(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		place: PlaceIdx,
	) -> Result<Option<LocalRun>, ()> {
		let data = *body.place(place);
		match data.kind {
			PlaceKind::Local(local) => {
				Ok(Some(state.bindings[usize::from(local)]))
			}
			PlaceKind::Field { object, field, .. } => {
				let Some(parent_run) =
					self.stack_place_run(body, state, object)?
				else {
					return Ok(None);
				};
				let object_ty = body
					.resolve_ty(&mut self.sema.types, body.place(object).ty);
				let object_ty =
					self.substitute(object_ty, state.frame, &state.args);
				let range =
					self.field_range(object_ty, state, field, data.span)?;
				Ok(Some(parent_run.slice(range)))
			}
			PlaceKind::Temp(_) | PlaceKind::Static(_) => Ok(None),
			PlaceKind::Deref { .. } | PlaceKind::Element { .. } => {
				unreachable!("memory place passed to stack_place_run")
			}
		}
	}

	/// Copy-out `&mut` parameters for a resolved concrete `callee` instance.
	fn callee_copy_outs(
		&mut self,
		callee: FunctionInstance,
		file_id: FileId,
		span: TextSpan,
	) -> Result<SmallVec<[CopyOutParam; 2]>, ()> {
		let function = callee.function;
		if !self.sema.functions[usize::from(function)].has_borrow_params() {
			return Ok(SmallVec::new());
		}
		let param_list =
			self.sema.functions[usize::from(function)].param_types();
		let callee_args: SmallVec<[TypeIndex; 4]> =
			self.sema.types.list(callee.args).into();
		let mut out = SmallVec::new();
		for at in 0..param_list.len() {
			let param_ty = param_list.get(&self.sema.types, at);
			let inst_ty = self.instantiate(param_ty, &callee_args);
			if !self.is_copy_out_param(
				function,
				at,
				inst_ty,
				(file_id, span),
			)? {
				continue;
			}
			let ty = self.lower_type(inst_ty, file_id, span)?;
			out.push(CopyOutParam {
				param: ParamIdx::new(at as u32),
				ty,
			});
		}
		Ok(out)
	}

	/// `value` stored in fresh temporaries: the store, and a read of it.
	fn spill(
		&mut self,
		state: &mut FunctionState,
		value: mir::ExprId,
	) -> (mir::ExprId, mir::ExprId) {
		let ty = state.ty(value);
		let (set, run) = self.temporary(state, value);
		let get = self.read_locals(state, run, ty);
		(set, get)
	}

	/// `value` stored in fresh temporaries: the store, and the temporaries,
	/// which the caller reads as often as it needs.
	fn temporary(
		&mut self,
		state: &mut FunctionState,
		value: mir::ExprId,
	) -> (mir::ExprId, LocalRun) {
		let ty = state.ty(value);
		let run = self.push_temp_local(state, ty);
		let set = self.write_locals(state, run, value);
		(set, run)
	}

	/// Fresh locals for a value of `ty`, one per scalar.
	fn push_locals(
		&self,
		state: &mut FunctionState,
		ty: mir::ValueType,
		mutability: mir::Mutability,
	) -> LocalRun {
		let start = u32::try_from(state.locals.len()).unwrap();
		for &ty in self.signatures.scalars(&ty) {
			state.locals.push(mir::Local { ty, mutability });
		}
		let len = u32::try_from(state.locals.len()).unwrap() - start;
		LocalRun { start, len }
	}

	/// The value of type `ty` held in `run`: a `LocalGet` of its one local,
	/// or the `Values` of each.
	fn read_locals(
		&self,
		state: &mut FunctionState,
		run: LocalRun,
		ty: mir::ValueType,
	) -> mir::ExprId {
		match run.len {
			0 => match ty {
				mir::ValueType::Never => {
					state.push(mir::ExprKind::Unreachable, ty)
				}
				_ => state.push(mir::ExprKind::Noop, ty),
			},
			1 => state.push(
				mir::ExprKind::LocalGet {
					local: mir::LocalIndex::new(run.start),
				},
				ty,
			),
			_ => {
				let values: Vec<_> = run
					.locals()
					.map(|local| {
						let ty = state.locals[usize::from(local)].ty;
						state.push(mir::ExprKind::LocalGet { local }, ty)
					})
					.collect();
				let values = state.list(values);
				state.push(mir::ExprKind::Values { values }, ty)
			}
		}
	}

	/// Store `value` in `run`, one result per local: a `LocalSet` of its
	/// one local, or a `SetLocals` of each. A zero-sized value is only
	/// evaluated.
	fn write_locals(
		&self,
		state: &mut FunctionState,
		run: LocalRun,
		value: mir::ExprId,
	) -> mir::ExprId {
		match run.len {
			0 => value,
			1 => state.push(
				mir::ExprKind::LocalSet {
					local: mir::LocalIndex::new(run.start),
					value,
				},
				mir::ValueType::Unit,
			),
			_ => {
				let targets =
					state.mir_body.push_targets(run.locals().map(Some));
				state.push(
					mir::ExprKind::SetLocals { targets, value },
					mir::ValueType::Unit,
				)
			}
		}
	}

	/// `loop (a = x, b = y) { body }` as a Wasm `loop` taking the state as
	/// its parameters, which each iteration sets into the parameters' locals:
	/// `entry` is what it is entered with, and the body's result, the next
	/// state, what it restarts with.
	fn lower_loop(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		scope: ScopeIdx,
		entry: Option<ExprIdx>,
		loop_body: ExprIdx,
		ty: mir::ValueType,
	) -> Result<mir::ExprId, ()> {
		let entry = match entry {
			Some(entry) => {
				let entry = self.lower_expr(body, state, entry)?;
				// A first state that never arrives never starts the loop.
				if state.ty(entry) == mir::ValueType::Never {
					return Ok(entry);
				}
				entry
			}
			None => state.push(mir::ExprKind::Noop, mir::ValueType::Unit),
		};
		let params = self.signatures.scalars(&state.ty(entry)).to_vec();
		let signature = self.signatures.intern(&params, &[]);
		let first = body
			.scope_locals(scope)
			.next()
			.map_or(0, |param| state.bindings[usize::from(param)].start);
		let end = body.scope_locals(scope).fold(first, |end, param| {
			let run = state.bindings[usize::from(param)];
			debug_assert_eq!(
				run.start, end,
				"a loop's parameters' locals are consecutive"
			);
			end + run.len
		});
		debug_assert_eq!((end - first) as usize, params.len());
		let label = state.label(scope);
		let ExprKind::Block {
			statements, result, ..
		} = body.kind(loop_body)
		else {
			unreachable!("a loop's body is a block");
		};
		let body_ty = self.expr_ty(body, state, loop_body);
		let body_ty =
			self.lower_type(body_ty, state.file_id, body.span(loop_body))?;
		let mut lowered = Vec::new();
		for &statement in body.args(statements) {
			lowered.push(self.lower_expr(body, state, statement)?);
		}
		if let Some(result) = result {
			lowered.push(self.lower_expr(body, state, result)?);
		}
		let statements = state.list(lowered);
		let loop_body =
			state.push(mir::ExprKind::Sequence { statements }, body_ty);
		Ok(state.push(
			mir::ExprKind::Loop {
				label,
				signature,
				params: mir::LocalIndex::new(first),
				entry,
				body: loop_body,
			},
			ty,
		))
	}

	/// Lower a call's argument value into one MIR argument per parameter, in
	/// parameter order. The TIR value is a tuple with its written-order
	/// permutation, or the single value of a one-parameter call.
	fn lower_arguments(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		args: ExprIdx,
		prefix: &mut Vec<mir::ExprId>,
	) -> Result<Vec<mir::ExprId>, ()> {
		let ExprKind::Tuple { elements, order } = body.kind(args) else {
			let value = self.lower_expr(body, state, args)?;
			let source_ty = self.expr_ty(body, state, args);
			let source_ty =
				self.normalize_type(source_ty, state.file_id, body.span(args))?;
			if !matches!(self.sema.types.resolve(source_ty), Type::Tuple { .. })
			{
				return Ok(vec![value]);
			}
			// A computed argument tuple is evaluated once. Its source fields
			// may each be a subpack or Unit, not necessarily a single slot.
			let (set, run) = self.temporary(state, value);
			prefix.push(set);
			let field_types = self.aggregate_field_types(
				source_ty,
				state.file_id,
				body.span(args),
			)?;
			let mut result = Vec::with_capacity(field_types.len());
			for (at, field_ty) in field_types.into_iter().enumerate() {
				let ty =
					self.lower_type(field_ty, state.file_id, body.span(args))?;
				let range = self.field_range(
					source_ty,
					state,
					FieldIdx::new(at as u32),
					body.span(args),
				)?;
				result.push(self.read_locals(state, run.slice(range), ty));
			}
			return Ok(result);
		};
		self.lower_element_list(body, state, elements, order, prefix)
	}

	/// Lower an element list in written order, then put it in declaration
	/// order using its checked permutation. For a permutation, append local
	/// initializers to `prefix` in written order and return local reads in
	/// declaration order. The caller must sequence `prefix` before using them.
	/// This covers calls, tuples, and struct constructors alike.
	fn lower_element_list(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		elements: super::body::ExprRange,
		order: ElementOrder,
		prefix: &mut Vec<mir::ExprId>,
	) -> Result<Vec<mir::ExprId>, ()> {
		let written = body.args(elements);
		let mut lowered = Vec::with_capacity(written.len());
		for &element in written {
			lowered.push(self.lower_expr(body, state, element)?);
		}
		match order {
			ElementOrder::InOrder => Ok(lowered),
			ElementOrder::Permuted { .. } => {
				let mut slots: Vec<Option<mir::ExprId>> =
					vec![None; lowered.len()];
				for (at, value) in lowered.into_iter().enumerate() {
					let declared = body.declared_index(order, at);
					let (set, get) = self.spill(state, value);
					prefix.push(set);
					slots[usize::from(declared)] = Some(get);
				}
				Ok(slots
					.into_iter()
					.map(|slot| {
						slot.expect(
							"a checked permutation names every element once",
						)
					})
					.collect())
			}
		}
	}

	/// A struct constructor's fields: the single field's own value, or the
	/// written argument list. A one-field struct must not unpack a tuple that
	/// is that field's value.
	fn lower_aggregate_elements(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		expr: ExprIdx,
		fields: ExprIdx,
		prefix: &mut Vec<mir::ExprId>,
	) -> Result<Vec<mir::ExprId>, ()> {
		let expr_ty = self.expr_ty(body, state, expr);
		let expected = self
			.aggregate_field_types(expr_ty, state.file_id, body.span(expr))?
			.len();
		match expected {
			0 => Ok(Vec::new()),
			1 => Ok(vec![self.lower_expr(body, state, fields)?]),
			_ => self.lower_arguments(body, state, fields, prefix),
		}
	}

	/// Evaluate source field values once, then assemble only scalar slots.
	/// Source nesting and zero-sized fields do not survive into the pack.
	fn build_aggregate(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		expr: ExprIdx,
		values: Vec<mir::ExprId>,
		ty: mir::ValueType,
	) -> Result<mir::ExprId, ()> {
		let expr_ty = self.expr_ty(body, state, expr);
		let expected = self
			.aggregate_field_types(expr_ty, state.file_id, body.span(expr))?
			.len();
		if values.len() != expected {
			self.unsupported(
				state.file_id,
				body.span(expr),
				"an aggregate literal whose field count does not match its type",
			)?;
		}
		let mut prefix = Vec::with_capacity(values.len());
		let mut slots = Vec::with_capacity(self.signatures.scalars(&ty).len());
		for value in values {
			let value_ty = state.ty(value);
			if value_ty == mir::ValueType::Never {
				return Ok(self.sequence(state, prefix, value));
			}
			if value_ty == mir::ValueType::Unit {
				prefix.push(
					state.push(
						mir::ExprKind::Drop { value },
						mir::ValueType::Unit,
					),
				);
				continue;
			}
			let (set, run) = self.temporary(state, value);
			prefix.push(set);
			for local in run.locals() {
				let ty = state.locals[usize::from(local)].ty;
				slots.push(state.push(mir::ExprKind::LocalGet { local }, ty));
			}
		}
		let value = match *slots {
			[] => {
				assert!(ty == mir::ValueType::Unit);
				state.push(mir::ExprKind::Noop, ty)
			}
			// A struct of one scalar is that scalar.
			[slot] => {
				#[cfg(debug_assertions)]
				debug_assert_eq!(state.ty(slot), ty);
				slot
			}
			_ => {
				let values = state.list(slots);
				state.push(mir::ExprKind::Values { values }, ty)
			}
		};
		Ok(self.sequence(state, prefix, value))
	}

	/// `object.field`: the field's locals, read. A value in no local is
	/// stored in fresh temporaries first, which keeps the object's
	/// evaluation exactly once.
	fn lower_field_access(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		expr: ExprIdx,
		object: ExprIdx,
		field: FieldIdx,
		ty: mir::ValueType,
	) -> Result<mir::ExprId, ()> {
		// An enum is held as its repr, so its one field is the value itself.
		let object_ty = self.expr_ty(body, state, object);
		if let Type::Enum { .. } = *self.sema.types.resolve(object_ty) {
			return self.lower_expr(body, state, object);
		}
		// A chain rooted in a local needs just one absolute slot selection,
		// rather than a temporary subpack for every source field on the path.
		let mut root = object;
		while let ExprKind::FieldAccess { object, .. } = body.kind(root) {
			root = object;
		}
		if matches!(body.kind(root), ExprKind::Local(_)) {
			let run = self.local_projection(body, state, expr)?;
			return Ok(self.read_locals(state, run, ty));
		}
		let object_value = self.lower_expr(body, state, object)?;
		if state.ty(object_value) == mir::ValueType::Never {
			return Ok(object_value);
		}
		let range =
			self.field_range(object_ty, state, field, body.span(expr))?;
		let (set, run) = self.temporary(state, object_value);
		let get = self.read_locals(state, run.slice(range), ty);
		Ok(self.sequence(state, vec![set], get))
	}

	/// Fresh mutable locals for a temporary of `ty`.
	fn push_temp_local(
		&self,
		state: &mut FunctionState,
		ty: mir::ValueType,
	) -> LocalRun {
		self.push_locals(state, ty, mir::Mutability::Mutable)
	}

	/// A local field path has no address computation or runtime receiver:
	/// it is where the field's scalars are.
	fn local_projection(
		&mut self,
		body: &Body,
		state: &FunctionState,
		target: ExprIdx,
	) -> Result<LocalRun, ()> {
		match body.kind(target) {
			ExprKind::Local(local) => Ok(state.bindings[usize::from(local)]),
			ExprKind::FieldAccess { object, field, .. } => {
				let parent = self.local_projection(body, state, object)?;
				let object_ty = self.expr_ty(body, state, object);
				let child = self.field_range(
					object_ty,
					state,
					field,
					body.span(target),
				)?;
				Ok(parent.slice(child))
			}
			_ => {
				self.unsupported(
					state.file_id,
					body.span(target),
					"a non-local assignment target",
				)?;
				unreachable!()
			}
		}
	}

	/// Read an assignment target's current value. `target` is a local or a
	/// field path rooted in one; `local_projection` validates that and
	/// gives the field's locals.
	fn read_target(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		target: ExprIdx,
		ty: mir::ValueType,
	) -> Result<mir::ExprId, ()> {
		let run = self.local_projection(body, state, target)?;
		Ok(self.read_locals(state, run, ty))
	}

	/// Store `value`, already evaluated, into an assignment target. The
	/// target is a local or a field path rooted in one.
	fn write_target(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		target: ExprIdx,
		value: mir::ExprId,
	) -> Result<mir::ExprId, ()> {
		let run = self.local_projection(body, state, target)?;
		Ok(self.write_locals(state, run, value))
	}

	/// `target op= value` on a primitive scalar. The operand runs first, as
	/// in `target = target op value`; it is then read back from a temporary
	/// so the target is read only after that evaluation, the operator runs,
	/// and the result is stored.
	fn lower_primitive_compound_assign(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		target: ExprIdx,
		value: ExprIdx,
		op: BinaryOp,
		span: TextSpan,
	) -> Result<mir::ExprId, ()> {
		let primitive = self
			.operand_primitive(body, state, target)?
			.expect("an assignment's target has a value");
		let target_ty = self.expr_ty(body, state, target);
		let target_ty =
			self.lower_type(target_ty, state.file_id, body.span(target))?;
		let value = self.lower_expr(body, state, value)?;
		if state.ty(value) == mir::ValueType::Never {
			return Ok(value);
		}
		let (set, operand) = self.spill(state, value);
		let read = self.read_target(body, state, target, target_ty)?;
		let Some(kind) = binary_kind(op, primitive, read, operand) else {
			self.unsupported(
				state.file_id,
				span,
				"a compound assignment operator in a value position",
			)?;
			unreachable!()
		};
		let result = state.push(kind, target_ty);
		let result = canonical_narrow(state, result, primitive);
		let store = self.write_target(body, state, target, result)?;
		Ok(self.sequence(state, vec![set], store))
	}

	/// `target op= value` through an operator trait's method, the impl's
	/// or, for an abstract target, the one its type selects. The operand runs
	/// first and is read back from a temporary; then the target is read as
	/// the receiver, the method runs, and its result is stored.
	fn lower_compound_assign_call(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		target: ExprIdx,
		value: ExprIdx,
		method: FunctionIdx,
		type_args: GenericArgs,
		span: TextSpan,
	) -> Result<mir::ExprId, ()> {
		let target_ty = self.expr_ty(body, state, target);
		let target_ty =
			self.lower_type(target_ty, state.file_id, body.span(target))?;
		let value = self.lower_expr(body, state, value)?;
		if state.ty(value) == mir::ValueType::Never {
			return Ok(value);
		}
		let (set, operand) = self.spill(state, value);
		let read = self.read_target(body, state, target, target_ty)?;
		let (callee, callee_id) =
			self.callee(body, state, method, type_args, span)?;
		// The checked signature's count; nothing about the callee is
		// lowered for it.
		let param_count = self.sema.functions[usize::from(callee.function)]
			.param_types()
			.len();
		if param_count != 2 {
			self.unsupported(
				state.file_id,
				span,
				"a compound assignment method that is not a binary operator",
			)?;
			unreachable!()
		}
		let call =
			self.build_call(state, callee_id, vec![read, operand], target_ty);
		let store = self.write_target(body, state, target, call)?;
		Ok(self.sequence(state, vec![set], store))
	}

	/// Run all setup expressions before producing `value`. In particular,
	/// spills must execute even when the final value owns no Wasm slots.
	fn sequence(
		&mut self,
		state: &mut FunctionState,
		mut prefix: Vec<mir::ExprId>,
		value: mir::ExprId,
	) -> mir::ExprId {
		if prefix.is_empty() {
			return value;
		}
		let ty = state.ty(value);
		prefix.push(value);
		let statements = state.list(prefix);
		state.push(mir::ExprKind::Sequence { statements }, ty)
	}

	/// `&&` and `||` branch on the left operand, so the right one runs only
	/// when it decides the result: `a && b` is `if a { b } else { false }`,
	/// and `a || b` is `if a { true } else { b }`. The left operand is
	/// evaluated exactly once, before either branch.
	fn lower_short_circuit(
		&mut self,
		body: &Body,
		state: &mut FunctionState,
		op: BinaryOp,
		lhs: ExprIdx,
		rhs: ExprIdx,
	) -> Result<mir::ExprId, ()> {
		// A diverging operand is `!`, which fits the `Bool` expectation, so
		// it never produces a value for the branch.
		debug_assert!(matches!(
			body.ty(lhs),
			TypeIndex::BOOL | TypeIndex::NEVER
		));
		let condition = self.lower_expr(body, state, lhs)?;
		let right = self.lower_expr(body, state, rhs)?;
		let (then, otherwise) = match op {
			BinaryOp::And => (right, state.boolean(false)),
			BinaryOp::Or => (state.boolean(true), right),
			_ => unreachable!("only logical operators short-circuit"),
		};
		Ok(state.push(
			mir::ExprKind::IfElse {
				condition,
				then,
				otherwise: Some(otherwise),
			},
			mir::ValueType::I32,
		))
	}

	/// The one type funnel: checked TIR type → MIR value type. Anything not
	/// fully concrete is a lowering error, never an accidental `Unit`.
	/// The one type funnel: checked TIR type → MIR value type.
	///
	/// Normalization runs through the live `Semantics` first, so an alias, an
	/// associated-type projection the solver can resolve, or a constant in a
	/// type reaches MIR as its concrete type. Anything still not fully
	/// concrete is a lowering error with a source location, never an
	/// accidental `Unit`.
	fn lower_type(
		&mut self,
		ty: TypeIndex,
		file_id: FileId,
		span: TextSpan,
	) -> Result<mir::ValueType, ()> {
		let ty = self.normalize_type(ty, file_id, span)?;
		if ty == TypeIndex::UNIT {
			return Ok(mir::ValueType::Unit);
		}
		if ty == TypeIndex::NEVER {
			return Ok(mir::ValueType::Never);
		}
		let lowered = match *self.sema.types.resolve(ty) {
			// Signedness and width are each operation's.
			Type::U8
			| Type::I8
			| Type::U16
			| Type::I16
			| Type::U32
			| Type::I32 => mir::ValueType::I32,
			Type::U64 | Type::I64 => mir::ValueType::I64,
			Type::F32 => mir::ValueType::F32,
			Type::F64 => mir::ValueType::F64,
			// The lanes are each operation's, as signedness is.
			Type::V128 | Type::Vector { .. } => mir::ValueType::V128,
			Type::Never => mir::ValueType::Never,
			// `Bool` among them: `enum Bool(u8)`.
			Type::Enum { enum_index, .. } => {
				let repr = self.sema.enums[usize::from(enum_index)].repr;
				self.lower_type(repr, file_id, span)?
			}
			Type::Tuple { .. } | Type::Struct { .. } => {
				return self.lower_aggregate_type(ty, file_id, span);
			}
			// An address, as wide as its memory's `Size`. The memory itself
			// is named by each access, not by the type.
			// A pointer with metadata (to a slice) is the address and then
			// its metadata, as its `StackValue::Repr` is.
			Type::Pointer { to, memory, .. } => {
				if self.pointer_metadata(to, memory)? != TypeIndex::UNIT {
					return self.lower_aggregate_type(ty, file_id, span);
				}
				let id = self.memory_of_type(memory);
				self.memories[usize::from(id)].kind.address_type()
			}
			Type::Array { .. } | Type::Slice { .. } => {
				self.unsupported(
					file_id,
					span,
					"an array or a slice (the static-data checkpoint)",
				)?;
				unreachable!()
			}
			// A memory's handle names it in its type; the value is nothing.
			Type::Memory { .. } => mir::ValueType::Unit,
			// A function item is its own zero-sized type: calling it names
			// its function, so the value carries nothing.
			Type::Function { .. } => mir::ValueType::Unit,
			// A global's handle names it in its type; the value is nothing.
			Type::Global { .. } => mir::ValueType::Unit,
			// A singleton constant's value is in its type; at runtime it is nothing.
			Type::Singleton { .. } => mir::ValueType::Unit,
			Type::Funcref | Type::TypedFuncref { .. } => {
				self.unsupported(file_id, span, "a function reference type")?;
				unreachable!()
			}
			_ => {
				self.unsupported(
					file_id,
					span,
					"a type with no MIR representation",
				)?;
				unreachable!()
			}
		};
		Ok(lowered)
	}

	/// `ty`, which has no parameter, with every projection and constant in
	/// it reduced. A parameter-free type means the same in every scope, so
	/// this asks the root scope, as the solver itself keys such a request.
	fn normalize_type(
		&mut self,
		ty: TypeIndex,
		file_id: FileId,
		span: TextSpan,
	) -> Result<TypeIndex, ()> {
		debug_assert!(
			!self.sema.types.has_param(ty),
			"lowering normalizes concrete types only"
		);
		match self.sema.normalize(
			self.strings,
			AssumptionEnvIdx::ROOT,
			ty,
			NormalizationDepth::Deep,
			RewriteMode::TypesAndValues,
		) {
			Ok(ty) => Ok(ty),
			Err(_) => {
				self.unsupported(
					file_id,
					span,
					"a type that does not normalize",
				)?;
				unreachable!()
			}
		}
	}

	/// A tuple's element types, or a struct's field types substituted with
	/// its type arguments, both in declaration order.
	fn aggregate_field_types(
		&mut self,
		ty: TypeIndex,
		file_id: FileId,
		span: TextSpan,
	) -> Result<Vec<TypeIndex>, ()> {
		let ty = self.normalize_type(ty, file_id, span)?;
		match *self.sema.types.resolve(ty) {
			Type::Tuple { elements } => {
				Ok(self.sema.types.list(elements).to_vec())
			}
			Type::Struct {
				struct_index,
				type_args,
			} => {
				assert!(
					matches!(
						self.sema.type_is_finite(
							self.strings,
							AssumptionEnvIdx::ROOT,
							ty,
						),
						Ok(true)
					),
					"checking reports every infinite struct"
				);
				let field_list =
					self.sema.structs[usize::from(struct_index)].field_types();
				let args: SmallVec<[TypeIndex; 4]> =
					self.sema.types.list(type_args).into();
				let mut fields = Vec::with_capacity(field_list.len());
				for at in 0..field_list.len() {
					let field = field_list.get(&self.sema.types, at);
					fields.push(self.sema.instantiate(field, &args));
				}
				Ok(fields)
			}
			_ => {
				self.unsupported(
					file_id,
					span,
					"a non-aggregate type in aggregate position",
				)?;
				unreachable!()
			}
		}
	}

	/// The metadata of a pointer to `to` in `memory`, both concrete: `()`
	/// for a thin pointer, the count for a slice.
	fn pointer_metadata(
		&mut self,
		to: TypeIndex,
		memory: TypeIndex,
	) -> Result<TypeIndex, ()> {
		match self.sema.pointer_metadata(
			self.strings,
			AssumptionEnvIdx::ROOT,
			to,
			memory,
		) {
			Ok(Some(metadata)) => Ok(metadata),
			Ok(None) => {
				unreachable!("a concrete pointee has known metadata")
			}
			// Checking reported a failure on this type.
			Err(_) => Err(()),
		}
	}

	fn unsupported(
		&mut self,
		file_id: FileId,
		span: TextSpan,
		what: &str,
	) -> Result<(), ()> {
		self.sema.diagnostics.push(
			Diagnostic::bug()
				.with_code(DiagnosticCode::Unsupported.code())
				.with_message(format!("lowering {what} is not supported yet"))
				.with_label(Label::primary(file_id, span)),
		);
		Err(())
	}
}

/// Restore the canonical representation of a narrow integer after an
/// arithmetic operator on `primitive`: an unsigned one zero-extended, a
/// signed one sign-extended. `transmute` deliberately does not do this; only
/// the result of a safe operator is normalized.
fn canonical_narrow(
	state: &mut FunctionState,
	value: mir::ExprId,
	primitive: Primitive,
) -> mir::ExprId {
	let ty = mir::ValueType::I32;
	let binary = |state: &mut FunctionState, op, lhs, constant| {
		let rhs = state.push(mir::ExprKind::Int { value: constant }, ty);
		state.push(mir::ExprKind::Binary { op, lhs, rhs }, ty)
	};
	let sign_extend = |state: &mut FunctionState, shift| {
		let shifted = binary(state, mir::BinaryOp::Shl, value, shift);
		binary(state, mir::BinaryOp::ShrS, shifted, shift)
	};
	match primitive {
		Primitive::U8 => binary(state, mir::BinaryOp::And, value, 0xFF),
		Primitive::U16 => binary(state, mir::BinaryOp::And, value, 0xFFFF),
		Primitive::I8 => sign_extend(state, 24),
		Primitive::I16 => sign_extend(state, 16),
		_ => value,
	}
}

/// The primitive unary operator `op` on `value`, of `primitive`. Wasm has
/// no integer negation or bitwise not: they are `0 - x` and `x ^ -1`.
fn primitive_unary(
	state: &mut FunctionState,
	op: UnaryOp,
	primitive: Primitive,
	value: mir::ExprId,
	ty: mir::ValueType,
) -> mir::ExprId {
	let with_constant = |state: &mut FunctionState, op, constant, first| {
		let constant = state.push(mir::ExprKind::Int { value: constant }, ty);
		let (lhs, rhs) = if first {
			(constant, value)
		} else {
			(value, constant)
		};
		state.push(mir::ExprKind::Binary { op, lhs, rhs }, ty)
	};
	match op {
		UnaryOp::InvertSign if primitive.is_float() => state.push(
			mir::ExprKind::Unary {
				op: mir::UnaryOp::Neg,
				value,
			},
			ty,
		),
		UnaryOp::InvertSign => {
			with_constant(state, mir::BinaryOp::Sub, 0, true)
		}
		UnaryOp::BitNot => with_constant(state, mir::BinaryOp::Xor, -1, false),
		UnaryOp::Not => unreachable!("`!` is a call of an impl, not primitive"),
	}
}

/// The MIR node for the primitive operator `op` on operands of
/// `primitive`, whose signedness and kind pick the opcode, or `None` for an
/// assignment operator, which has no value.
fn binary_kind(
	op: BinaryOp,
	primitive: Primitive,
	lhs: mir::ExprId,
	rhs: mir::ExprId,
) -> Option<mir::ExprKind> {
	use mir::BinaryOp as B;
	use mir::CompareOp as C;
	let binary = |op| mir::ExprKind::Binary { op, lhs, rhs };
	let compare = |op| mir::ExprKind::Compare { op, lhs, rhs };
	// The signed, unsigned or float opcode, as `primitive` is.
	fn pick<T>(primitive: Primitive, signed: T, unsigned: T, float: T) -> T {
		if primitive.is_float() {
			float
		} else if primitive.is_signed() {
			signed
		} else {
			unsigned
		}
	}
	let by_sign = |s, u| pick(primitive, s, u, s);
	Some(match op {
		BinaryOp::Add => binary(B::Add),
		BinaryOp::Sub => binary(B::Sub),
		BinaryOp::Mul => binary(B::Mul),
		BinaryOp::Div => binary(pick(primitive, B::DivS, B::DivU, B::Div)),
		BinaryOp::Rem => binary(by_sign(B::RemS, B::RemU)),
		BinaryOp::BitAnd => binary(B::And),
		BinaryOp::BitOr => binary(B::Or),
		BinaryOp::BitXor => binary(B::Xor),
		BinaryOp::LeftShift => binary(B::Shl),
		BinaryOp::RightShift => binary(by_sign(B::ShrS, B::ShrU)),
		BinaryOp::Eq => compare(C::Eq),
		BinaryOp::NotEq => compare(C::Ne),
		BinaryOp::Less => compare(pick(primitive, C::LtS, C::LtU, C::Lt)),
		BinaryOp::LessEq => compare(pick(primitive, C::LeS, C::LeU, C::Le)),
		BinaryOp::Greater => compare(pick(primitive, C::GtS, C::GtU, C::Gt)),
		BinaryOp::GreaterEq => compare(pick(primitive, C::GeS, C::GeU, C::Ge)),
		// `&&`/`||` are lowered as `IfElse` branches (`lower_short_circuit`).
		BinaryOp::And | BinaryOp::Or => {
			unreachable!("a logical operator short-circuits")
		}
		BinaryOp::Assign
		| BinaryOp::AddAssign
		| BinaryOp::SubAssign
		| BinaryOp::MulAssign
		| BinaryOp::DivAssign
		| BinaryOp::RemAssign
		| BinaryOp::BitAndAssign
		| BinaryOp::BitOrAssign
		| BinaryOp::BitXorAssign
		| BinaryOp::LeftShiftAssign
		| BinaryOp::RightShiftAssign => return None,
	})
}

#[cfg(test)]
mod tests {
	mod simd;
	mod usage;

	use super::*;
	use crate::diagnostics::Diagnostics;
	use crate::opt;
	use crate::tir::body::BodyOwner;
	use crate::tir::decls::{ConstIdx, MemberOwner};
	use crate::tir::resolutions::Reference;

	/// Every direct call in `mir`, across its functions.
	fn call_count(mir: &mir::MIR) -> usize {
		mir.functions
			.iter()
			.filter_map(|f| f.code())
			.map(|code| code.callees().count())
			.sum()
	}

	/// Check, lower, inline, encode, and instantiate `source`, returning the
	/// live store and instance for calling exports.
	#[test]
	fn a_trait_floating_constant_uses_its_representability_bound() {
		let source = r#"
			trait Scale { const VALUE: float = 1.25; }
			struct S();
			impl S: Scale {}
			func value<T: Scale::{ const VALUE: f32 }>() -> f64 { T::VALUE }
			func run() -> f64 { value::<T = S>() }
			export run as "run";
		"#;
		let (mut store, instance) = instantiate(source);
		let function = instance
			.get_typed_func::<(), f64>(&mut store, "run")
			.unwrap();
		assert_eq!(function.call(&mut store, ()).unwrap(), 1.25);
	}

	#[test]
	fn math_coefficients_keep_their_documented_float_bits() {
		// Spellings and reference bits from lib/math/{k_sin,k_cos,lib}.wx.
		let source = r#"
			const S1: f64 = -1.66666666666666324348e-01;
			const S2: f64 = 8.33333333332248946124e-03;
			const C1: f64 = 4.16666666666666019037e-02;
			const PI: float = 3.14159265358979323846264338327950288;
			func s1() -> f64 { S1 }
			func s2() -> f64 { S2 }
			func c1() -> f64 { C1 }
			func pi64() -> f64 { PI }
			func pi32() -> f32 { PI }
			export { s1 as "s1", s2 as "s2", c1 as "c1", pi64 as "pi64", pi32 as "pi32" }
		"#;
		let (mut store, instance) = instantiate(source);
		for (name, bits) in [
			("s1", 0xBFC5_5555_5555_5549),
			("s2", 0x3F81_1111_1110_F8A6),
			("c1", 0x3FA5_5555_5555_554C),
			("pi64", 0x4009_21FB_5444_2D18),
		] {
			let function = instance
				.get_typed_func::<(), f64>(&mut store, name)
				.unwrap();
			assert_eq!(
				function.call(&mut store, ()).unwrap().to_bits(),
				bits,
				"{name}"
			);
		}
		let function = instance
			.get_typed_func::<(), f32>(&mut store, "pi32")
			.unwrap();
		assert_eq!(
			function.call(&mut store, ()).unwrap().to_bits(),
			0x4049_0FDB
		);
	}

	#[test]
	fn generic_float_literals_decode_at_each_instances_precision() {
		let source = r#"
			typeset Floats: StackValue { f32, f64 }
			func value<F: Floats>() -> F {
				1.0000000596046447753906250000000000000000000000000000001
			}
			func narrow() -> f32 { value::<F = f32>() }
			func wide() -> f64 { value::<F = f64>() }
			export { narrow as "narrow", wide as "wide" }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let text =
				"1.0000000596046447753906250000000000000000000000000000001";
			let narrow = instance
				.get_typed_func::<(), f32>(&mut store, "narrow")
				.unwrap();
			assert_eq!(
				narrow.call(&mut store, ()).unwrap().to_bits(),
				text.parse::<f32>().unwrap().to_bits()
			);
			let wide = instance
				.get_typed_func::<(), f64>(&mut store, "wide")
				.unwrap();
			assert_eq!(
				wide.call(&mut store, ()).unwrap().to_bits(),
				text.parse::<f64>().unwrap().to_bits()
			);
		}
	}

	#[test]
	fn floating_constants_lower_at_the_type_of_each_use() {
		let source = r#"
			const F: float = 1.0000000596046447753906250000000000000000000000000000001;
			const NEG_ZERO: float = -0.0;
			const ADDED: f32 = F + 1.0;
			func narrow() -> f32 { F }
			func wide() -> f64 { F }
			func zero() -> f32 { NEG_ZERO }
			func added() -> f32 { ADDED }
			export { narrow as "narrow", wide as "wide", zero as "zero", added as "added" }
		"#;
		let (mut store, instance) = instantiate(source);
		let text = "1.0000000596046447753906250000000000000000000000000000001";
		let narrow = instance
			.get_typed_func::<(), f32>(&mut store, "narrow")
			.unwrap();
		assert_eq!(
			narrow.call(&mut store, ()).unwrap().to_bits(),
			text.parse::<f32>().unwrap().to_bits()
		);
		let wide = instance
			.get_typed_func::<(), f64>(&mut store, "wide")
			.unwrap();
		assert_eq!(
			wide.call(&mut store, ()).unwrap().to_bits(),
			text.parse::<f64>().unwrap().to_bits()
		);
		let zero = instance
			.get_typed_func::<(), f32>(&mut store, "zero")
			.unwrap();
		assert_eq!(
			zero.call(&mut store, ()).unwrap().to_bits(),
			(-0.0f32).to_bits()
		);
		let added = instance
			.get_typed_func::<(), f32>(&mut store, "added")
			.unwrap();
		assert_eq!(
			added.call(&mut store, ()).unwrap(),
			text.parse::<f32>().unwrap() + 1.0
		);
	}

	/// An inherent alias names its value with the impl's arguments, in
	/// generic code and in the instance it is monomorphized into alike.
	#[test]
	fn an_inherent_alias_runs_through_generic_code() {
		let source = r#"
			struct S();
			impl S {
				type X = u32;
				func next(x: Self::X) -> Self::X { x + 1 }
			}
			struct W<T>(value: T);
			impl<T: StackValue> W<T> {
				type Inner = T;
				func get(self: Self) -> Self::Inner { local W(x) = self; x }
			}
			func unwrap<T: StackValue>(w: W<T>) -> W<T>::Inner { w.get() }
			func run(x: S::X) -> W<u32>::Inner { S::next(unwrap(W(x))) }
			export { run as "run" }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<u32, u32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 41).unwrap(), 42);
	}

	fn instantiate(source: &str) -> (wasmtime::Store<()>, wasmtime::Instance) {
		instantiate_with_policy(source, Some(opt::inline::Policy::DEFAULT))
	}

	/// An engine with the proposals lowering emits: a memory with a `u64`
	/// `Size` is a 64-bit memory.
	fn engine() -> wasmtime::Engine {
		let mut config = wasmtime::Config::new();
		config.wasm_memory64(true);
		wasmtime::Engine::new(&config).unwrap()
	}

	/// Run with or without inlining to distinguish lowering regressions from
	/// transformations that expose them. `Some(Policy::DEFAULT)` is the
	/// sequence `wx build` runs (`backend::emit`).
	fn instantiate_with_policy(
		source: &str,
		policy: Option<opt::inline::Policy>,
	) -> (wasmtime::Store<()>, wasmtime::Instance) {
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mut sema = crate::tir::check(&graph, &mut strings);
		let mir = crate::tir::lower(&mut sema, &strings).ok();
		let diagnostics = sema.diagnostics();
		let Some(mut mir) = mir else {
			panic!(
				"the checkpoint must lower: {:?}",
				diagnostics.iter().map(|d| &d.message).collect::<Vec<_>>()
			)
		};
		let module = crate::backend::emit(&mut mir, &strings, policy)
			.expect("lowered MIR must encode");
		let bytes = module.encode();
		let engine = engine();
		let module = wasmtime::Module::new(&engine, &bytes)
			.expect("lowered MIR must be valid Wasm");
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		(store, instance)
	}

	#[test]
	#[should_panic(
		expected = "core declares an unknown intrinsic `unknown_operation`"
	)]
	fn an_unknown_core_intrinsic_is_a_compiler_invariant_failure() {
		let source = r#"
			pub trait StackValue { type Repr; }
			pub trait Call { type Args; type Result; }
			pub trait Function: Call {}
			type u8;
			type u32;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
			#[intrinsic]
			pub func unknown_operation();
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph = crate::tir::signatures::tests::core_source_graph(
			source,
			&mut strings,
		);
		let mut sema = crate::tir::check(&graph, &mut strings);
		let _ = crate::tir::lower(&mut sema, &strings);
	}

	#[test]
	fn core_trap_lowers_to_unreachable_without_a_function_or_call_edge() {
		let source = r#"
			use core::trap as stop;
			func fail() -> ! { stop() }
			export { fail as "fail" }
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("trap must expand");
		assert_eq!(mir.functions.len(), 1);
		let function = mir.code(mir::FunctionId::new(0));
		assert_eq!(function.callees().count(), 0);
		assert!(mir.imports.is_empty());
		let mir::ExprKind::Sequence { statements } =
			function.body.kind(function.root)
		else {
			panic!("expected a sequence")
		};
		let last = *function.body.list(statements).last().unwrap();
		assert!(matches!(
			function.body.kind(last),
			mir::ExprKind::Unreachable
		));
		let (mut store, instance) = instantiate(source);
		let fail = instance
			.get_typed_func::<(), ()>(&mut store, "fail")
			.unwrap();
		assert!(fail.call(&mut store, ()).is_err());
	}

	#[test]
	fn a_value_no_constant_names_reaches_a_structs_catch_all() {
		// An open set of values is a struct with constants: a value no
		// constant names takes the catch-all, with its number.
		let (mut store, instance) = instantiate(
			r#"
			struct Errno(pub code: u16);
			impl Errno {
				pub const SUCCESS: Self = Self(0);
				pub const BADF: Self = Self(8);
			}
			impl Errno: Eq {}
			func f(x: u16) -> u32 {
				match (Errno(x)) {
					Errno::SUCCESS => 10,
					Errno::BADF => 20,
					Errno(code) => 100 + intrinsics::transmute::<From = u16, Into = u32>(code),
				}
			}
			export { f as "f" }
		"#,
		);
		let f = instance
			.get_typed_func::<u32, u32>(&mut store, "f")
			.unwrap();
		assert_eq!(f.call(&mut store, 0).unwrap(), 10);
		assert_eq!(f.call(&mut store, 8).unwrap(), 20);
		assert_eq!(f.call(&mut store, 77).unwrap(), 177);
	}

	#[test]
	fn an_enums_repr_is_the_variants_number() {
		// Read by position, by name, by field access, and as a catch-all;
		// a negative number keeps its sign.
		let (mut store, instance) = instantiate(
			r#"
			enum Signal(number: i32) { Hangup = 1, Interrupt = 2 }
			enum Ordering2(value: i8) { Less = -1, Equal = 0, Greater = 1 }
			func pick(x: u32) -> Signal {
				if (x == 0) { Signal::Hangup } else { Signal::Interrupt }
			}
			func by_field(x: u32) -> i32 { pick(x).number }
			func by_position(x: u32) -> i32 { local Signal(n) = pick(x); n }
			func by_name(x: u32) -> i32 { local Signal{ number } = pick(x); number }
			func order(x: i32) -> i32 {
				local o = if (x < 0) {
					Ordering2::Less
				} else if (x == 0) {
					Ordering2::Equal
				} else {
					Ordering2::Greater
				};
				match (o) {
					Ordering2::Equal => 100,
					Ordering2(n) => intrinsics::transmute::<From = i8, Into = i32>(n),
				}
			}
			export {
				by_field as "by_field",
				by_position as "by_position",
				by_name as "by_name",
				order as "order",
			}
		"#,
		);
		for name in ["by_field", "by_position", "by_name"] {
			let f = instance
				.get_typed_func::<u32, i32>(&mut store, name)
				.unwrap();
			assert_eq!(f.call(&mut store, 0).unwrap(), 1, "{name}");
			assert_eq!(f.call(&mut store, 1).unwrap(), 2, "{name}");
		}
		let order = instance
			.get_typed_func::<i32, i32>(&mut store, "order")
			.unwrap();
		assert_eq!(order.call(&mut store, -5).unwrap(), -1);
		assert_eq!(order.call(&mut store, 0).unwrap(), 100);
		assert_eq!(order.call(&mut store, 5).unwrap(), 1);
	}

	#[test]
	fn an_orderings_repr_is_the_sign_of_the_comparison() {
		let (mut store, instance) = instantiate(
			r#"
			func sign(a: u32, b: u32) -> i32 {
				local Ordering(n) = Ordering::of(&a, &b);
				intrinsics::transmute::<From = i8, Into = i32>(n)
			}
			export { sign as "sign" }
		"#,
		);
		let sign = instance
			.get_typed_func::<(u32, u32), i32>(&mut store, "sign")
			.unwrap();
		assert_eq!(sign.call(&mut store, (1, 2)).unwrap(), -1);
		assert_eq!(sign.call(&mut store, (2, 2)).unwrap(), 0);
		assert_eq!(sign.call(&mut store, (3, 2)).unwrap(), 1);
	}

	#[test]
	fn a_value_no_variant_names_traps_in_a_closed_enums_match() {
		// A closed enum's variants are all its values; one made otherwise is
		// a hazard, and the `match` traps on it.
		let (mut store, instance) = instantiate(
			r#"
			enum E(value: u8) { A = 0, B = 1 }
			func f(x: u8) -> u32 {
				match (intrinsics::transmute::<From = u8, Into = E>(x)) { E::A => 10, E::B => 20 }
			}
			export { f as "f" }
		"#,
		);
		let f = instance
			.get_typed_func::<u32, u32>(&mut store, "f")
			.unwrap();
		assert_eq!(f.call(&mut store, 1).unwrap(), 20);
		assert!(f.call(&mut store, 7).is_err());
	}

	#[test]
	fn an_exported_intrinsic_is_its_expansion_over_its_parameters() {
		let source = r#"
			use core::intrinsics::{
				i32_add, u32_div, f64_sqrt, u64_extend_u32,
				i32_reinterpret_f32, u32_lt, trap,
			};
			export {
				i32_add as "add", u32_div as "div", f64_sqrt as "sqrt",
				u64_extend_u32 as "extend", i32_reinterpret_f32 as "bits",
				u32_lt as "lt", trap as "trap"
			}
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("an exported intrinsic must lower");
		// Each is a function of its own whose body is the operation: no
		// call, no import.
		assert_eq!(mir.functions.len(), 7);
		assert!(mir.imports.is_empty());
		for index in 0..mir.functions.len() {
			let code = mir.code(mir::FunctionId::new(index as u32));
			assert_eq!(code.callees().count(), 0);
		}
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let add = instance
				.get_typed_func::<(i32, i32), i32>(&mut store, "add")
				.unwrap();
			assert_eq!(add.call(&mut store, (i32::MAX, 1)).unwrap(), i32::MIN);
			let div = instance
				.get_typed_func::<(u32, u32), u32>(&mut store, "div")
				.unwrap();
			assert_eq!(
				div.call(&mut store, (u32::MAX, 2)).unwrap(),
				u32::MAX / 2
			);
			assert!(div.call(&mut store, (1, 0)).is_err());
			let sqrt = instance
				.get_typed_func::<f64, f64>(&mut store, "sqrt")
				.unwrap();
			assert_eq!(sqrt.call(&mut store, 2.25).unwrap(), 1.5);
			let extend = instance
				.get_typed_func::<u32, u64>(&mut store, "extend")
				.unwrap();
			assert_eq!(extend.call(&mut store, u32::MAX).unwrap(), 0xFFFF_FFFF);
			let bits = instance
				.get_typed_func::<f32, i32>(&mut store, "bits")
				.unwrap();
			assert_eq!(bits.call(&mut store, 1.0).unwrap(), 0x3F80_0000);
			let lt = instance
				.get_typed_func::<(u32, u32), i32>(&mut store, "lt")
				.unwrap();
			assert_eq!(lt.call(&mut store, (1, u32::MAX)).unwrap(), 1);
			assert_eq!(lt.call(&mut store, (u32::MAX, 1)).unwrap(), 0);
			let trap = instance
				.get_typed_func::<(), ()>(&mut store, "trap")
				.unwrap();
			assert!(trap.call(&mut store, ()).is_err());
		}
	}

	#[test]
	fn exporting_an_intrinsic_leaves_its_calls_expanded_in_place() {
		let source = r#"
			use core::intrinsics::i32_add;
			func run(a: i32) -> i32 { i32_add(a, 1) }
			export { run as "run", i32_add as "add" }
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("an exported intrinsic must lower");
		assert_eq!(mir.functions.len(), 2);
		for index in 0..mir.functions.len() {
			let code = mir.code(mir::FunctionId::new(index as u32));
			assert_eq!(
				code.callees().count(),
				0,
				"a call of an intrinsic names no function, exported or not"
			);
		}
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 41).unwrap(), 42);
		let add = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "add")
			.unwrap();
		assert_eq!(add.call(&mut store, (40, 2)).unwrap(), 42);
	}

	#[test]
	fn scalar_intrinsics_expand_by_identity_and_preserve_operand_types() {
		let source = r#"
			use core::intrinsics::i32_add as sum;
			func i32_add(a: i32, b: i32) -> i32 { a - b }
			func run() -> i32 { sum(20, 22) + i32_add(10, 3) }
			func unsigned(a: u32, b: u32) -> u32 { core::intrinsics::u32_div(a, b) }
			func compare(a: u32, b: u32) -> Bool { core::intrinsics::u32_lt(a, b) }
			func convert(x: u32) -> f64 { core::intrinsics::f64_sqrt(core::intrinsics::f64_convert_u32(x)) }
			func bits(x: f32) -> i32 { core::intrinsics::i32_reinterpret_f32(x) }
			export { run as "run", unsigned as "unsigned", compare as "compare", convert as "convert", bits as "bits" }
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("scalar intrinsics must expand");
		assert_eq!(
			mir.functions.len(),
			6,
			"only the ordinary callee gets a body"
		);
		assert_eq!(call_count(&mir), 1);
		assert!(mir.imports.is_empty());
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			49
		);
		assert_eq!(
			instance
				.get_typed_func::<(u32, u32), u32>(&mut store, "unsigned")
				.unwrap()
				.call(&mut store, (u32::MAX, 2))
				.unwrap(),
			u32::MAX / 2
		);
		assert_eq!(
			instance
				.get_typed_func::<(u32, u32), i32>(&mut store, "compare")
				.unwrap()
				.call(&mut store, (u32::MAX, 1))
				.unwrap(),
			0
		);
		assert_eq!(
			instance
				.get_typed_func::<u32, f64>(&mut store, "convert")
				.unwrap()
				.call(&mut store, 81)
				.unwrap(),
			9.0
		);
		assert_eq!(
			instance
				.get_typed_func::<f32, i32>(&mut store, "bits")
				.unwrap()
				.call(&mut store, -0.0)
				.unwrap(),
			i32::MIN
		);
	}

	#[test]
	fn split_scalar_intrinsics_preserve_width_and_signedness() {
		let source = r#"
			func signed32(a: i32, b: i32) -> (i32, i32, i32, Bool) {
				(core::intrinsics::i32_div(a, b), core::intrinsics::i32_rem(a, b), core::intrinsics::i32_shr(a, 1), core::intrinsics::i32_lt(a, b))
			}
			func unsigned32(a: u32, b: u32) -> (u32, u32, u32, Bool) {
				(core::intrinsics::u32_div(a, b), core::intrinsics::u32_rem(a, b), core::intrinsics::u32_shr(a, 1), core::intrinsics::u32_lt(a, b))
			}
			func signed64(a: i64, b: i64) -> (i64, i64, i64, Bool) {
				(core::intrinsics::i64_div(a, b), core::intrinsics::i64_rem(a, b), core::intrinsics::i64_shr(a, 1), core::intrinsics::i64_lt(a, b))
			}
			func unsigned64(a: u64, b: u64) -> (u64, u64, u64, Bool) {
				(core::intrinsics::u64_div(a, b), core::intrinsics::u64_rem(a, b), core::intrinsics::u64_shr(a, 1), core::intrinsics::u64_lt(a, b))
			}
			func multiply(a: i32, b: i64, c: f32, d: f64) -> (i32, i64, f32, f64) {
				(core::intrinsics::i32_mul(a, 3), core::intrinsics::i64_mul(b, 3), core::intrinsics::f32_div(core::intrinsics::f32_mul(c, 3), 2), core::intrinsics::f64_div(core::intrinsics::f64_mul(d, 3), 2))
			}
			export { signed32 as "signed32", unsigned32 as "unsigned32", signed64 as "signed64", unsigned64 as "unsigned64", multiply as "multiply" }
		"#;
		let (mut store, instance) = instantiate(source);
		let signed32 = instance
			.get_typed_func::<(i32, i32), (i32, i32, i32, i32)>(
				&mut store, "signed32",
			)
			.unwrap();
		assert_eq!(
			signed32.call(&mut store, (-9, 2)).unwrap(),
			(-4, -1, -5, 1)
		);
		let unsigned32 = instance
			.get_typed_func::<(u32, u32), (u32, u32, u32, i32)>(
				&mut store,
				"unsigned32",
			)
			.unwrap();
		let high32 = (-9i32) as u32;
		assert_eq!(
			unsigned32.call(&mut store, (high32, 2)).unwrap(),
			(high32 / 2, 1, high32 >> 1, 0)
		);
		let signed64 = instance
			.get_typed_func::<(i64, i64), (i64, i64, i64, i32)>(
				&mut store, "signed64",
			)
			.unwrap();
		assert_eq!(
			signed64.call(&mut store, (-9, 2)).unwrap(),
			(-4, -1, -5, 1)
		);
		let unsigned64 = instance
			.get_typed_func::<(u64, u64), (u64, u64, u64, i32)>(
				&mut store,
				"unsigned64",
			)
			.unwrap();
		let high64 = (-9i64) as u64;
		assert_eq!(
			unsigned64.call(&mut store, (high64, 2)).unwrap(),
			(high64 / 2, 1, high64 >> 1, 0)
		);
		let multiply = instance
			.get_typed_func::<(i32, i64, f32, f64), (i32, i64, f32, f64)>(
				&mut store, "multiply",
			)
			.unwrap();
		assert_eq!(
			multiply.call(&mut store, (7, 7, 7.0, 7.0)).unwrap(),
			(21, 21, 10.5, 10.5)
		);
	}

	#[test]
	fn named_intrinsic_and_ordinary_arguments_execute_in_written_order_once() {
		let source = r#"
			func subtract(a: i32, b: i32) -> i32 { a - b }
			func run() -> i32 {
				local mut x: i32 = 0;
				local a: i32 = core::intrinsics::i32_sub{
					b = block { x = x + 1; x },
					a = block { x = x + 1; x },
				};
				local b: i32 = subtract{
					b = block { x = x + 1; x },
					a = block { x = x + 1; x },
				};
				a * 100 + b * 10 + x
			}
			export { run as "run" }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 114);
	}

	#[test]
	fn grouped_subjects_brace_calls_and_branch_operands_execute() {
		let source = r#"
			struct Point(x: i32, y: i32);
			func add(a: i32, b: i32) -> i32 { a + b }
			impl Point {
				func sum(self: Self) -> i32 { add{ b = self.y, a = self.x } }
			}
			func named() -> i32 {
				match (Point{ y = 2, x = 1 }: Point) {
					Point{ x, y } => Point{ x, y }.sum(),
				}
			}
			func single() -> i32 {
				loop (i: i32 = 1) {
					if (i >= 8: Bool) { break i };
					continue (i + 1) * 2
				}
			}
			func state() -> i32 {
				loop :state (i: i32 = 0, total: i32 = 0) {
					if (i == 3) { break total };
					match (i) {
						0 => continue (i + 1, total + 2),
						1 => continue :state { total = total + 3, i = i + 1 },
						_ => (i + 1, total + 5),
					}
				}
			}
			export { named, single, state }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			for (name, expected) in
				[("named", 3), ("single", 10), ("state", 10)]
			{
				let run = instance
					.get_typed_func::<(), i32>(&mut store, name)
					.unwrap();
				assert_eq!(
					run.call(&mut store, ()).unwrap(),
					expected,
					"{name}"
				);
			}
		}
	}

	#[test]
	fn argument_spills_preserve_zero_sized_field_effects() {
		let source = r#"
			struct Value(a: i32, marker: (), b: i32);
			func run() -> i32 {
				local mut x: i32 = 0;
				local p: Value = Value{
					b = block { x = x + 1; x },
					marker = block { x = x + 1; () },
					a = block { x = x + 1; x },
				};
				p.a * 100 + p.b * 10 + x
			}
			export { run as "run" }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 313);
	}

	#[test]
	fn intrinsics_accept_computed_argument_tuples_and_diverging_arguments() {
		let source = r#"
			func pair(x: i32) -> (i32, i32) { (x, 2) }
			func run(x: i32) -> i32 { core::intrinsics::i32_sub(pair(x)) }
			func operand() -> i32 { core::intrinsics::i32_add(1, core::trap()) }
			export { run as "run", operand as "operand" }
		"#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<i32, i32>(&mut store, "run")
				.unwrap()
				.call(&mut store, 12)
				.unwrap(),
			10
		);
		assert!(
			instance
				.get_typed_func::<(), i32>(&mut store, "operand")
				.unwrap()
				.call(&mut store, ())
				.is_err()
		);
	}

	#[test]
	fn trapping_integer_operations_execute_when_discarded() {
		for ty in ["i32", "u32", "i64", "u64"] {
			for op in ["/", "%"] {
				let source = format!(
					r#"
					func run(x: {ty}) -> i32 {{ local _ = 1 {op} x; 42 }}
					export {{ run }}
					"#
				);
				for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
					let (mut store, instance) =
						instantiate_with_policy(&source, policy);
					let run = instance.get_func(&mut store, "run").unwrap();
					let input = if ty.ends_with("64") {
						wasmtime::Val::I64(0)
					} else {
						wasmtime::Val::I32(0)
					};
					let mut output = [wasmtime::Val::I32(0)];
					assert!(
						run.call(&mut store, &[input], &mut output).is_err(),
						"discarding {ty} {op} must not discard its trap"
					);
				}
			}
		}
	}

	#[test]
	fn trapping_integer_operations_precede_later_writes() {
		let source = r#"
			global mut trace: i32 = 0;
			func divide(x: i32) -> i32 {
				local result = 1 / x;
				trace.set(9);
				result
			}
			func remainder(x: i32) -> i32 {
				local result = 1 % x;
				trace.set(9);
				result
			}
			func read() -> i32 { trace.get() }
			export { divide, remainder, read }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			for name in ["divide", "remainder"] {
				let run = instance
					.get_typed_func::<i32, i32>(&mut store, name)
					.unwrap();
				assert!(run.call(&mut store, 0).is_err());
				let read = instance
					.get_typed_func::<(), i32>(&mut store, "read")
					.unwrap();
				assert_eq!(read.call(&mut store, ()).unwrap(), 0);
			}
		}
	}

	#[test]
	fn trapping_conversions_execute_when_discarded_and_before_writes() {
		for from in ["f32", "f64"] {
			for to in ["i32", "u32", "i64", "u64"] {
				let source = format!(
					r#"
					global mut trace: i32 = 0;
					func discarded(x: {from}) -> i32 {{
						local _ = core::intrinsics::{to}_trunc_{from}(x);
						42
					}}
					func ordered(x: {from}) -> i32 {{
						local result = core::intrinsics::{to}_trunc_{from}(x);
						trace.set(9);
						if (result == 0) {{ 0 }} else {{ 1 }}
					}}
					func converted(x: {from}) -> {to} {{ core::intrinsics::{to}_trunc_{from}(x) }}
					func read() -> i32 {{ trace.get() }}
					export {{ discarded, ordered, converted, read }}
					"#
				);
				for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
					let (mut store, instance) =
						instantiate_with_policy(&source, policy);
					for invalid in [f64::NAN, f64::INFINITY, 1e30] {
						for name in ["discarded", "ordered"] {
							let input = if from == "f32" {
								wasmtime::Val::F32((invalid as f32).to_bits())
							} else {
								wasmtime::Val::F64(invalid.to_bits())
							};
							let run =
								instance.get_func(&mut store, name).unwrap();
							let mut output = [wasmtime::Val::I32(0)];
							assert!(
								run.call(&mut store, &[input], &mut output)
									.is_err(),
								"{name}: {from} -> {to} must trap for {invalid}"
							);
							let read = instance
								.get_typed_func::<(), i32>(&mut store, "read")
								.unwrap();
							assert_eq!(read.call(&mut store, ()).unwrap(), 0);
						}
					}
					let converted =
						instance.get_func(&mut store, "converted").unwrap();
					for value in [7.75f64, -7.75] {
						let input = if from == "f32" {
							wasmtime::Val::F32((value as f32).to_bits())
						} else {
							wasmtime::Val::F64(value.to_bits())
						};
						let mut output = [if to.ends_with("64") {
							wasmtime::Val::I64(0)
						} else {
							wasmtime::Val::I32(0)
						}];
						let result =
							converted.call(&mut store, &[input], &mut output);
						if value < 0.0 && to.starts_with('u') {
							assert!(
								result.is_err(),
								"negative value does not fit {to}"
							);
						} else {
							result.unwrap();
							let actual = match output[0] {
								wasmtime::Val::I32(n) => i64::from(n),
								wasmtime::Val::I64(n) => n,
								_ => unreachable!(),
							};
							assert_eq!(actual, value as i64);
						}
					}
				}
			}
		}
	}

	#[test]
	fn trapping_integer_operations_survive_absorbing_simplification() {
		let source = r#"
			func run(x: i32) -> i32 { (10 / x) * 0 }
			export { run }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let run = instance
				.get_typed_func::<i32, i32>(&mut store, "run")
				.unwrap();
			assert!(run.call(&mut store, 0).is_err());
			assert_eq!(run.call(&mut store, 2).unwrap(), 0);
		}
	}

	#[test]
	fn trapping_integer_operations_stay_in_their_branch_and_loop_iteration() {
		let source = r#"
			func branch(x: i32) -> i32 {
				if (x == 0) { return 7; }
				local _ = 10 / x;
				42
			}
			func repeat(stop: i32) -> i32 {
				local mut divisor: i32 = 2;
				loop {
					local _ = 10 / divisor;
					if (divisor == stop) { break 42; }
					divisor -= 1;
				}
			}
			export { branch, repeat }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let branch = instance
				.get_typed_func::<i32, i32>(&mut store, "branch")
				.unwrap();
			assert_eq!(branch.call(&mut store, 0).unwrap(), 7);
			assert_eq!(branch.call(&mut store, 2).unwrap(), 42);
			let repeat = instance
				.get_typed_func::<i32, i32>(&mut store, "repeat")
				.unwrap();
			assert_eq!(repeat.call(&mut store, 1).unwrap(), 42);
			assert!(repeat.call(&mut store, 0).is_err());
		}
	}

	#[test]
	fn trapping_integer_operations_preserve_overflow_and_constant_results() {
		let source = r#"
			func divide32(a: i32, b: i32) -> i32 { a / b }
			func divide64(a: i64, b: i64) -> i64 { a / b }
			func remainder32(a: i32, b: i32) -> i32 { a % b }
			func remainder64(a: i64, b: i64) -> i64 { a % b }
			func overflow32() -> i32 { -2147483648 / -1 }
			func overflow64() -> i64 { -9223372036854775808 / -1 }
			func folded() -> (i32, u32, i64, u64, i32, i64) {
				((7: i32) / 2, (4294967295: u32) / 2,
				 (7: i64) % 2, (18446744073709551615: u64) % 2,
				 (-2147483648: i32) % -1, (-9223372036854775808: i64) % -1)
			}
			export { divide32, divide64, remainder32, remainder64, overflow32, overflow64, folded }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			assert!(
				instance
					.get_typed_func::<(i32, i32), i32>(&mut store, "divide32")
					.unwrap()
					.call(&mut store, (i32::MIN, -1))
					.is_err()
			);
			assert!(
				instance
					.get_typed_func::<(i64, i64), i64>(&mut store, "divide64")
					.unwrap()
					.call(&mut store, (i64::MIN, -1))
					.is_err()
			);
			assert_eq!(
				instance
					.get_typed_func::<(i32, i32), i32>(
						&mut store,
						"remainder32"
					)
					.unwrap()
					.call(&mut store, (i32::MIN, -1))
					.unwrap(),
				0
			);
			assert_eq!(
				instance
					.get_typed_func::<(i64, i64), i64>(
						&mut store,
						"remainder64"
					)
					.unwrap()
					.call(&mut store, (i64::MIN, -1))
					.unwrap(),
				0
			);
			assert!(
				instance
					.get_typed_func::<(), i32>(&mut store, "overflow32")
					.unwrap()
					.call(&mut store, ())
					.is_err()
			);
			assert!(
				instance
					.get_typed_func::<(), i64>(&mut store, "overflow64")
					.unwrap()
					.call(&mut store, ())
					.is_err()
			);
			assert_eq!(
				instance
					.get_typed_func::<(), (i32, u32, i64, u64, i32, i64)>(
						&mut store, "folded"
					)
					.unwrap()
					.call(&mut store, ())
					.unwrap(),
				(3, 2147483647, 1, 1, 0, 0)
			);
		}
	}

	#[test]
	fn transmute_keeps_the_operands_signedness_and_gives_its_own() {
		// `a / b` stays an unsigned division although its result is read as
		// an `i32`; the transmuted operand of `/ 2` and `>> 1` divides and
		// shifts as the target type.
		let source = r#"
			func quotient(a: u32, b: u32) -> i32 { intrinsics::transmute::<From = u32, Into = i32>(a / b) }
			func signed_half(a: u32) -> i32 { intrinsics::transmute::<From = u32, Into = i32>(a) / 2 }
			func unsigned_shift(x: i32) -> u32 { intrinsics::transmute::<From = i32, Into = u32>(x) >> 1 }
			export {
				quotient as "quotient",
				signed_half as "signed_half",
				unsigned_shift as "unsigned_shift",
			}
		"#;
		let (mut store, instance) = instantiate(source);
		let quotient = instance
			.get_typed_func::<(u32, u32), i32>(&mut store, "quotient")
			.unwrap();
		assert_eq!(
			quotient.call(&mut store, (u32::MAX - 1, 2)).unwrap(),
			i32::MAX
		);
		let signed_half = instance
			.get_typed_func::<u32, i32>(&mut store, "signed_half")
			.unwrap();
		assert_eq!(signed_half.call(&mut store, u32::MAX - 1).unwrap(), -1);
		let unsigned_shift = instance
			.get_typed_func::<i32, u32>(&mut store, "unsigned_shift")
			.unwrap();
		assert_eq!(unsigned_shift.call(&mut store, -2).unwrap(), u32::MAX >> 1);
	}

	#[test]
	fn transmute_converts_between_a_scalar_and_a_one_slot_aggregate() {
		let source = r#"
			func round_trip(c: u32) -> u32 {
				local ch: Char = intrinsics::transmute(c);
				intrinsics::transmute(ch)
			}
			func codepoint() -> u32 { intrinsics::transmute::<From = Char, Into = u32>('a') }
			export { round_trip as "round_trip", codepoint as "codepoint" }
		"#;
		let (mut store, instance) = instantiate(source);
		let round_trip = instance
			.get_typed_func::<u32, u32>(&mut store, "round_trip")
			.unwrap();
		assert_eq!(round_trip.call(&mut store, 0x20AC).unwrap(), 0x20AC);
		let codepoint = instance
			.get_typed_func::<(), u32>(&mut store, "codepoint")
			.unwrap();
		assert_eq!(codepoint.call(&mut store, ()).unwrap(), 97);
	}

	#[test]
	fn transmute_regroups_aggregates_with_the_same_slots() {
		// Declaration order, with zero-sized parts dropped, is both the
		// `StackValue::Repr` order and MIR's slot order.
		let source = r#"
			struct Meters(m: u32);
			struct Pair(a: Meters, unit: (), b: u32);
			func regroup(x: u32, y: u32) -> u32 {
				local Pair{ a = Meters(a), b, .. } = intrinsics::transmute::<From = (u32, u32), Into = Pair>((x, y));
				a * 10 + b
			}
			func flatten(p: Pair) -> (u32, u32) { intrinsics::transmute(p) }
			func make() -> (u32, u32) { flatten(Pair(Meters(5), (), 6)) }
			export { regroup as "regroup", make as "make" }
		"#;
		let (mut store, instance) = instantiate(source);
		let regroup = instance
			.get_typed_func::<(u32, u32), u32>(&mut store, "regroup")
			.unwrap();
		assert_eq!(regroup.call(&mut store, (3, 4)).unwrap(), 34);
		let make = instance
			.get_typed_func::<(), (u32, u32)>(&mut store, "make")
			.unwrap();
		assert_eq!(make.call(&mut store, ()).unwrap(), (5, 6));
	}

	#[test]
	fn core_impls_built_on_transmute_run() {
		// `Bool`'s `!` and the narrow-integer operators are core impls over
		// `transmute`d `i32` instructions.
		let source = r#"
			func not(b: u32) -> u32 { if (!(b == 0)) { 1 } else { 2 } }
			func narrow(a: i8, b: i8) -> i8 { a.div(b) }
			export { not as "not", narrow as "narrow" }
		"#;
		let (mut store, instance) = instantiate(source);
		let not = instance
			.get_typed_func::<u32, u32>(&mut store, "not")
			.unwrap();
		assert_eq!(not.call(&mut store, 0).unwrap(), 2);
		assert_eq!(not.call(&mut store, 7).unwrap(), 1);
		let narrow = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "narrow")
			.unwrap();
		assert_eq!(narrow.call(&mut store, (-6, 2)).unwrap(), -3);
	}

	#[test]
	fn narrow_native_operators_restore_their_width() {
		// Concrete primitive operators lower as PrimitiveUnary/PrimitiveBinary;
		// their results must be canonical at the narrow type's width.
		let source = r#"
			func u8_ops(a: u8) -> (u8, u8, u8, Bool) {
				(a + 1, a << 1, ^a, a + 1 == 0)
			}
			func i8_ops(a: i8) -> (i8, i8, i8, Bool) {
				(a + 1, a << 1, ^a, a + 1 == (-128: i8))
			}
			func u16_ops(a: u16) -> (u16, u16, u16, Bool) {
				(a + 1, a << 1, ^a, a + 1 == 0)
			}
			func i16_ops(a: i16) -> (i16, i16, i16, Bool) {
				(a + 1, a << 1, ^a, a + 1 == (-32768: i16))
			}
			export { u8_ops, i8_ops, u16_ops, i16_ops }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let u8_ops = instance
				.get_typed_func::<i32, (i32, i32, i32, i32)>(
					&mut store, "u8_ops",
				)
				.unwrap();
			assert_eq!(u8_ops.call(&mut store, 255).unwrap(), (0, 254, 0, 1));
			assert_eq!(u8_ops.call(&mut store, 0).unwrap(), (1, 0, 255, 0));
			let i8_ops = instance
				.get_typed_func::<i32, (i32, i32, i32, i32)>(
					&mut store, "i8_ops",
				)
				.unwrap();
			assert_eq!(
				i8_ops.call(&mut store, 127).unwrap(),
				(-128, -2, -128, 1)
			);
			assert_eq!(i8_ops.call(&mut store, 0).unwrap(), (1, 0, -1, 0));
			let u16_ops = instance
				.get_typed_func::<i32, (i32, i32, i32, i32)>(
					&mut store, "u16_ops",
				)
				.unwrap();
			assert_eq!(
				u16_ops.call(&mut store, 65535).unwrap(),
				(0, 65534, 0, 1)
			);
			assert_eq!(u16_ops.call(&mut store, 0).unwrap(), (1, 0, 65535, 0));
			let i16_ops = instance
				.get_typed_func::<i32, (i32, i32, i32, i32)>(
					&mut store, "i16_ops",
				)
				.unwrap();
			assert_eq!(
				i16_ops.call(&mut store, 32767).unwrap(),
				(-32768, -2, -32768, 1)
			);
			assert_eq!(i16_ops.call(&mut store, 0).unwrap(), (1, 0, -1, 0));
		}
	}

	#[test]
	fn a_narrow_compound_assignment_restores_its_width() {
		// `x op= v` on a local narrows as `x = x op v` and a compound store
		// through a pointer do.
		let source = r#"
			func compound(a: u8, b: i8) -> (u8, i8) {
				local mut x = a;
				x += 100;
				local mut y = b;
				y += 1;
				(x, y)
			}
			export { compound }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let compound = instance
				.get_typed_func::<(i32, i32), (i32, i32)>(
					&mut store, "compound",
				)
				.unwrap();
			assert_eq!(
				compound.call(&mut store, (200, 127)).unwrap(),
				(44, -128)
			);
		}
	}

	#[test]
	fn narrow_core_operator_methods_restore_their_width() {
		// Explicit trait method calls and generic instantiations go through
		// core's bodies instead of the primitive operator path.
		let source = r#"
			func generic<T: Add>(a: T, b: T) -> T { a + b }
			func u8_ops(a: u8, b: u8) -> (u8, u8, u8) {
				(a.add(b), a.bitnot(), generic(a, b))
			}
			func i8_ops(a: i8, b: i8) -> (i8, i8, i8) {
				(a.add(b), a.bitnot(), generic(a, b))
			}
			export { u8_ops, i8_ops }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let u8_ops = instance
				.get_typed_func::<(i32, i32), (i32, i32, i32)>(
					&mut store, "u8_ops",
				)
				.unwrap();
			assert_eq!(u8_ops.call(&mut store, (250, 10)).unwrap(), (4, 5, 4));
			let i8_ops = instance
				.get_typed_func::<(i32, i32), (i32, i32, i32)>(
					&mut store, "i8_ops",
				)
				.unwrap();
			assert_eq!(
				i8_ops.call(&mut store, (-120, -20)).unwrap(),
				(116, 119, 116)
			);
		}
	}

	#[test]
	fn wrap_keeps_the_low_bits_in_the_narrow_representation() {
		// A wrapped value compares as the narrow type's value, so its
		// representation is the canonical one; extending it back is free.
		let source = r#"
			func signed(a: i32) -> (i8, i16, Bool, i32) {
				(a.wrap_i8(), a.wrap_i16(), a.wrap_i8() < 0, a.wrap_i8().extend_i32())
			}
			func unsigned(a: u32) -> (u8, u16, Bool, u32) {
				(a.wrap_u8(), a.wrap_u16(), a.wrap_u8() == 255, a.wrap_u8().extend_u32())
			}
			export { signed, unsigned }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let signed = instance
				.get_typed_func::<i32, (i32, i32, i32, i32)>(
					&mut store, "signed",
				)
				.unwrap();
			assert_eq!(
				signed.call(&mut store, 0x1FFFF).unwrap(),
				(-1, -1, 1, -1)
			);
			assert_eq!(
				signed.call(&mut store, 0x17F).unwrap(),
				(127, 383, 0, 127)
			);
			let unsigned = instance
				.get_typed_func::<i32, (i32, i32, i32, i32)>(
					&mut store, "unsigned",
				)
				.unwrap();
			assert_eq!(
				unsigned.call(&mut store, 0x1FFFF).unwrap(),
				(255, 65535, 1, 255)
			);
			assert_eq!(
				unsigned.call(&mut store, 0x100).unwrap(),
				(0, 256, 0, 0)
			);
		}
	}

	#[test]
	fn wrap_and_extend_between_32_and_64_bits() {
		let source = r#"
			func signed(a: i64) -> (i32, i64) {
				(a.wrap_i32(), a.wrap_i32().extend_i64())
			}
			func unsigned(a: u64) -> (u32, u64) {
				(a.wrap_u32(), a.wrap_u32().extend_u64())
			}
			export { signed, unsigned }
		"#;
		let (mut store, instance) = instantiate_with_policy(source, None);
		let signed = instance
			.get_typed_func::<i64, (i32, i64)>(&mut store, "signed")
			.unwrap();
		assert_eq!(signed.call(&mut store, 0x1_FFFF_FFFF).unwrap(), (-1, -1));
		// `u64` crosses as `i64`: zero-extending keeps the high half clear.
		let unsigned = instance
			.get_typed_func::<i64, (i32, i64)>(&mut store, "unsigned")
			.unwrap();
		assert_eq!(
			unsigned.call(&mut store, 0x1_FFFF_FFFF).unwrap(),
			(-1, 0xFFFF_FFFF)
		);
	}

	#[test]
	fn a_narrow_integer_extends_to_64_bits_by_its_signedness() {
		let source = r#"
			func signed(a: i8, b: i16) -> (i64, i64) { (a.extend_i64(), b.extend_i64()) }
			func unsigned(a: u8, b: u16) -> (u64, u64) { (a.extend_u64(), b.extend_u64()) }
			export { signed, unsigned }
		"#;
		let (mut store, instance) = instantiate_with_policy(source, None);
		let signed = instance
			.get_typed_func::<(i32, i32), (i64, i64)>(&mut store, "signed")
			.unwrap();
		assert_eq!(signed.call(&mut store, (-1, -2)).unwrap(), (-1, -2));
		let unsigned = instance
			.get_typed_func::<(i32, i32), (i64, i64)>(&mut store, "unsigned")
			.unwrap();
		assert_eq!(
			unsigned.call(&mut store, (255, 65535)).unwrap(),
			(255, 65535)
		);
	}

	#[test]
	fn a_64_bit_integer_wraps_to_a_narrow_one_by_its_signedness() {
		let source = r#"
			func signed(a: i64) -> (i8, i16, Bool) { (a.wrap_i8(), a.wrap_i16(), a.wrap_i8() < 0) }
			func unsigned(a: u64) -> (u8, u16) { (a.wrap_u8(), a.wrap_u16()) }
			export { signed, unsigned }
		"#;
		let (mut store, instance) = instantiate_with_policy(source, None);
		let signed = instance
			.get_typed_func::<i64, (i32, i32, i32)>(&mut store, "signed")
			.unwrap();
		assert_eq!(
			signed.call(&mut store, 0x1_0000_FFFF).unwrap(),
			(-1, -1, 1)
		);
		let unsigned = instance
			.get_typed_func::<i64, (i32, i32)>(&mut store, "unsigned")
			.unwrap();
		assert_eq!(
			unsigned.call(&mut store, 0x1_0000_FFFF).unwrap(),
			(255, 65535)
		);
	}

	#[test]
	fn a_values_bytes_are_read_as_memory_holds_them() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			struct Pair(mut low: u16, mut high: u32);
			func bytes(at: u32) -> u32 {
				local pair: heap::*Pair = intrinsics::transmute::<From = u32>(16);
				pair.low = 0x1122;
				pair.high = 0x33445566;
				local view: heap::*Pair = intrinsics::transmute(pair);
				local bytes = ptr::bytes_of(view);
				(bytes.len() << 8) | bytes[at].extend_u32()
			}
			func swapped(a: u16, b: u32, c: u64) -> (u16, u32, u64) {
				(a.swap_bytes(), b.swap_bytes(), c.swap_bytes())
			}
			export { bytes, swapped, heap as "heap" }
		"#;
		each_policy(source, |store, instance, _| {
			let bytes = instance
				.get_typed_func::<i32, i32>(&mut *store, "bytes")
				.unwrap();
			// `high` first: layout places fields by descending alignment.
			// Eight bytes, `low` padded to `high`'s alignment.
			assert_eq!(bytes.call(&mut *store, 0).unwrap(), (8 << 8) | 0x66);
			assert_eq!(bytes.call(&mut *store, 3).unwrap(), (8 << 8) | 0x33);
			assert_eq!(bytes.call(&mut *store, 4).unwrap(), (8 << 8) | 0x22);
			assert!(bytes.call(&mut *store, 8).is_err());
			let swapped = instance
				.get_typed_func::<(i32, i32, i64), (i32, i32, i64)>(
					&mut *store,
					"swapped",
				)
				.unwrap();
			assert_eq!(
				swapped
					.call(
						&mut *store,
						(0x1122, 0x1122_3344, 0x1122_3344_5566_7788)
					)
					.unwrap(),
				(0x2211, 0x4433_2211, 0x8877_6655_4433_2211_u64 as i64)
			);
		});
	}

	#[test]
	fn unavailable_function_implementations_are_explicit_diagnostics() {
		let source = r#"func trap() -> !; func run() -> ! { trap() } export { run as "run" }"#;
		let message = "without an implementation";
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mut sema = crate::tir::check(&graph, &mut strings);
		let mir = crate::tir::lower(&mut sema, &strings).ok();
		let diagnostics = sema.diagnostics();
		assert!(
			mir.is_none(),
			"unsupported implementation must not emit MIR"
		);
		assert!(
			diagnostics.iter().any(|d| d.message.contains(message)
				&& d.code.as_deref()
					== Some(DiagnosticCode::Unsupported.code())
				&& !d.labels.is_empty()),
			"expected {message:?}, got {diagnostics:#?}"
		);
	}

	/// Three imports under one Wasm name: two with the same Wasm type, one
	/// with another. Each is its own wx function.
	const OVERLOADED_IMPORTS: &str = r#"
		import "host" as host { func log(value: i32); }
		import "host" as host_2 { func log(value: i64); }
		import "host" as host_3 { func log(value: u32); }
		func run() {
			host::log(1);
			host_2::log(2);
			host_3::log(3);
		}
		export { run as "run" }
	"#;

	#[test]
	fn an_import_entry_is_provided_as_its_field_or_else_its_own_name() {
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph = crate::tir::signatures::tests::source_graph(
			r#"
			import "env" as env {
				"Log": func log(value: u32);
				"base\\x": global base: i32;
				"mem": memory heap: u32;
				func flush();
			}
			func run() -> i32 {
				env::log(1);
				env::flush();
				local p: env::heap::*u8 = intrinsics::transmute(0: u32);
				local _byte: u8 = p.*;
				env::base.get()
			}
			export { run }
			"#,
			&mut strings,
		);
		let mut sema = crate::tir::check(&graph, &mut strings);
		let lowered = crate::tir::lower(&mut sema, &strings);
		let mir = lowered.unwrap_or_else(|()| {
			panic!("imports lower: {:#?}", sema.diagnostics())
		});
		let mut fields: Vec<_> = mir
			.imports
			.iter()
			.map(|import| {
				(
					strings.resolve(import.module).unwrap(),
					strings.resolve(import.name).unwrap(),
				)
			})
			.collect();
		fields.sort_unstable();
		assert_eq!(
			fields,
			[
				("env", "Log"),
				("env", "base\\x"),
				("env", "flush"),
				("env", "mem"),
			]
		);
	}

	#[test]
	fn one_host_field_may_be_imported_as_several_items_of_any_kind() {
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph = crate::tir::signatures::tests::source_graph(
			r#"
			import "env" as env {
				"foo": func foo_i32(x: i32);
				"foo": func foo_i64(x: i64);
				"foo": global foo_global: i32;
				"foo": memory foo_memory: u32;
			}
			import "env" as again {
				"foo": func foo_i32(x: i32);
			}
			func run() -> i32 {
				env::foo_i32(1);
				env::foo_i64(2);
				again::foo_i32(3);
				local p: env::foo_memory::*u8 = intrinsics::transmute(0: u32);
				local _byte: u8 = p.*;
				env::foo_global.get()
			}
			export { run }
			"#,
			&mut strings,
		);
		let mut sema = crate::tir::check(&graph, &mut strings);
		let lowered = crate::tir::lower(&mut sema, &strings);
		let mut mir = lowered.unwrap_or_else(|()| {
			panic!("imports lower: {:#?}", sema.diagnostics())
		});
		// Five wx items, each its own MIR import entry.
		assert_eq!(mir.imports.len(), 5);
		mir.verify_imports().unwrap();
		let bytes = crate::backend::emit(&mut mir, &strings, None)
			.expect("lowered MIR must encode")
			.encode();
		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes)
			.expect("lowered MIR must be valid Wasm");
		let mut imports: Vec<String> = module
			.imports()
			.map(|import| {
				let kind = match import.ty() {
					wasmtime::ExternType::Func(ty) => format!("{ty}"),
					wasmtime::ExternType::Global(_) => "global".into(),
					wasmtime::ExternType::Memory(_) => "memory".into(),
					other => format!("{other:?}"),
				};
				format!("{}.{}: {kind}", import.module(), import.name())
			})
			.collect();
		imports.sort_unstable();
		// The two `foo_i32`s are one Wasm entry; the rest stay apart.
		assert_eq!(imports.len(), 4, "{imports:#?}");
		assert!(imports.iter().all(|import| import.starts_with("env.foo:")));
	}

	#[test]
	fn each_imported_function_is_its_own_item_with_its_own_import_entry() {
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph = crate::tir::signatures::tests::source_graph(
			OVERLOADED_IMPORTS,
			&mut strings,
		);
		let mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("imports lower");
		assert_eq!(mir.imports.len(), 3, "never merged by name in MIR");
		mir.verify_imports().unwrap();
		for import in &mir.imports {
			assert_eq!(strings.resolve(import.module), Some("host"));
			assert_eq!(strings.resolve(import.name), Some("log"));
			let mir::Item::Function(id) = import.item else {
				panic!("only functions are imported")
			};
			assert!(mir.function(id).code().is_none());
		}
		let distinct: std::collections::HashSet<_> = mir
			.imports
			.iter()
			.map(|import| match import.item {
				mir::Item::Function(id) => id,
				_ => unreachable!(),
			})
			.collect();
		assert_eq!(distinct.len(), 3);
		assert_eq!(call_count(&mir), 3);
	}

	#[test]
	fn codegen_gives_imports_with_the_same_names_and_wasm_type_one_entry() {
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph = crate::tir::signatures::tests::source_graph(
			OVERLOADED_IMPORTS,
			&mut strings,
		);
		let mut mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("imports lower");
		let bytes = crate::backend::emit(&mut mir, &strings, None)
			.expect("lowered MIR must encode")
			.encode();
		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes)
			.expect("lowered MIR must be valid Wasm");
		// `log(i32)` and `log(u32)` are both `(param i32)` to the host.
		let imports: Vec<String> = module
			.imports()
			.map(|import| {
				format!(
					"{}.{}: {:?}",
					import.module(),
					import.name(),
					import.ty()
				)
			})
			.collect();
		assert_eq!(imports.len(), 2, "{imports:#?}");
		let mut store = wasmtime::Store::new(&engine, Vec::<i64>::new());
		let narrow = wasmtime::Func::wrap(
			&mut store,
			|mut caller: wasmtime::Caller<'_, Vec<i64>>, value: i32| {
				caller.data_mut().push(i64::from(value));
			},
		);
		let wide = wasmtime::Func::wrap(
			&mut store,
			|mut caller: wasmtime::Caller<'_, Vec<i64>>, value: i64| {
				caller.data_mut().push(-value);
			},
		);
		let instance = wasmtime::Instance::new(
			&mut store,
			&module,
			&[narrow.into(), wide.into()],
		)
		.expect("one host function per import entry");
		instance
			.get_typed_func::<(), ()>(&mut store, "run")
			.unwrap()
			.call(&mut store, ())
			.unwrap();
		assert_eq!(store.data(), &[1, -2, 3]);
	}

	#[test]
	fn saved_global_reads_precede_later_writes() {
		let source = r#"
			global mut counter: i32 = 0;
			func run() -> i32 {
				counter.set(1);
				local before = counter.get();
				counter.set(2);
				before * 10 + counter.get()
			}
			export { run }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let run = instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap();
			assert_eq!(run.call(&mut store, ()).unwrap(), 12);
		}
	}

	#[test]
	fn saved_global_reads_precede_mutating_calls_and_aggregate_elements() {
		let source = r#"
			global mut counter: i32 = 0;
			func mutate() -> i32 { counter.set(2); 3 }
			func called() -> i32 {
				counter.set(1);
				local before = counter.get();
				local other = mutate();
				before * 10 + counter.get() + other
			}
			func aggregate() -> i32 {
				counter.set(1);
				local (before, after) = (
					counter.get(),
					block { counter.set(2); counter.get() },
				);
				before * 10 + after
			}
			export { called, aggregate }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			for (name, expected) in [("called", 15), ("aggregate", 12)] {
				let run = instance
					.get_typed_func::<(), i32>(&mut store, name)
					.unwrap();
				assert_eq!(run.call(&mut store, ()).unwrap(), expected);
			}
		}
	}

	#[test]
	fn saved_global_reads_keep_their_branch_and_loop_values() {
		let source = r#"
			global mut counter: i32 = 0;
			func branch(flag: Bool) -> i32 {
				counter.set(1);
				local before = counter.get();
				if (flag) { counter.set(2); } else { counter.set(3); }
				before * 10 + counter.get()
			}
			func repeat() -> i32 {
				local mut i: i32 = 1;
				local mut sum: i32 = 0;
				loop {
					counter.set(i);
					local before = counter.get();
					counter.set(9);
					sum += before;
					if (i == 3) { break; }
					i += 1;
				};
				sum
			}
			export { branch, repeat }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let branch = instance
				.get_typed_func::<i32, i32>(&mut store, "branch")
				.unwrap();
			assert_eq!(branch.call(&mut store, 1).unwrap(), 12);
			assert_eq!(branch.call(&mut store, 0).unwrap(), 13);
			let repeat = instance
				.get_typed_func::<(), i32>(&mut store, "repeat")
				.unwrap();
			assert_eq!(repeat.call(&mut store, ()).unwrap(), 6);
		}
	}

	#[test]
	fn a_mutable_global_is_read_and_written_through_its_traits() {
		let source = r#"
			global mut counter: u32 = 5;
			func bump() -> u32 {
				counter.set(counter.get() + 1);
				counter.get()
			}
			export { bump as "bump" }
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("globals lower");
		let [global] = mir.globals.as_slice() else {
			panic!("one global")
		};
		assert!(matches!(global.mutability, mir::Mutability::Mutable));
		assert!(matches!(
			global.origin,
			mir::Origin::Defined(mir::ConstInit::Int(5))
		));
		let (mut store, instance) = instantiate(source);
		let bump = instance
			.get_typed_func::<(), u32>(&mut store, "bump")
			.unwrap();
		assert_eq!(bump.call(&mut store, ()).unwrap(), 6);
		assert_eq!(bump.call(&mut store, ()).unwrap(), 7);
	}

	#[test]
	fn a_one_value_newtype_global_is_held_as_its_scalar() {
		let source = r#"
			struct Meters(a: u32);
			global mut length: Meters = Meters(3);
			func double() -> u32 {
				local Meters(x) = length.get();
				length.set(Meters(x * 2));
				local Meters(y) = length.get();
				y
			}
			export { double as "double" }
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("globals lower");
		assert_eq!(mir.globals[0].ty, mir::ValueType::I32);
		let (mut store, instance) = instantiate(source);
		let double = instance
			.get_typed_func::<(), u32>(&mut store, "double")
			.unwrap();
		assert_eq!(double.call(&mut store, ()).unwrap(), 6);
		assert_eq!(double.call(&mut store, ()).unwrap(), 12);
	}

	#[test]
	fn an_exported_global_holds_its_compile_time_value() {
		let source = r#"
			const BASE: i32 = 40;
			global answer: i32 = BASE + 2;
			global ratio: f64 = 0.5;
			global unused: u32 = 1;
			export { answer as "answer", ratio as "ratio" }
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("globals lower");
		assert_eq!(
			mir.globals.len(),
			2,
			"a global nothing names is not emitted"
		);
		let (mut store, instance) = instantiate(source);
		let answer = instance.get_global(&mut store, "answer").unwrap();
		assert_eq!(answer.get(&mut store).i32(), Some(42));
		assert_eq!(answer.ty(&store).mutability(), wasmtime::Mutability::Const);
		let ratio = instance.get_global(&mut store, "ratio").unwrap();
		assert_eq!(ratio.get(&mut store).f64(), Some(0.5));
	}

	#[test]
	fn an_imported_global_is_an_import_entry_the_host_fills() {
		let source = r#"
			import "env" as env { global base: i32; }
			func read() -> i32 { env::base.get() + 1 }
			export { read as "read" }
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mut mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("globals lower");
		let [import] = mir.imports.as_slice() else {
			panic!("one import entry")
		};
		assert_eq!(strings.resolve(import.module), Some("env"));
		assert_eq!(strings.resolve(import.name), Some("base"));
		assert_eq!(import.item, mir::Item::Global(mir::GlobalId::new(0)));
		mir.verify_imports().unwrap();
		let bytes = crate::backend::emit(
			&mut mir,
			&strings,
			Some(crate::opt::inline::Policy::DEFAULT),
		)
		.expect("lowered MIR must encode")
		.encode();
		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let base = wasmtime::Global::new(
			&mut store,
			wasmtime::GlobalType::new(
				wasmtime::ValType::I32,
				wasmtime::Mutability::Const,
			),
			wasmtime::Val::I32(41),
		)
		.unwrap();
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[base.into()])
				.unwrap();
		let read = instance
			.get_typed_func::<(), i32>(&mut store, "read")
			.unwrap();
		assert_eq!(read.call(&mut store, ()).unwrap(), 42);
	}

	#[test]
	fn a_generic_function_reads_the_global_its_argument_names() {
		let source = r#"
			global small: i8 = -3;
			global flag: Bool = True;
			global mut total: i32 = 10;
			func read<G: Global>(g: G) -> G::Value { g.get() }
			func run() -> i32 {
				total.set(read(total) + widen(read(small)));
				if (read(flag)) { read(total) } else { 0 }
			}
			// A narrow signed value is held sign-extended in its `i32`.
			func widen(x: i8) -> i32 { intrinsics::transmute(x) }
			export { run as "run" }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 7);
		assert_eq!(run.call(&mut store, ()).unwrap(), 4);
	}

	#[test]
	fn a_global_initializer_must_be_a_constant_expression() {
		let source = r#"
			func one() -> u32 { 1 }
			global g: u32 = one();
			func read() -> u32 { g.get() }
			export { read as "read" }
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mut sema = crate::tir::check(&graph, &mut strings);
		let mir = crate::tir::lower(&mut sema, &strings).ok();
		let diagnostics = sema.diagnostics();
		assert!(mir.is_none());
		crate::testing::DiagnosticView::new("build", diagnostics, &graph.files)
			.assert_error(DiagnosticCode::NonConstantGlobalInitializer);
	}

	#[test]
	fn lowers_an_exported_scalar_add_to_runnable_mir() {
		let source = r#"
            func add(a: i32, b: i32) -> i32 { a + b }
            export { add as "add" }
        "#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("a scalar add must lower");
		assert_eq!(mir.functions.len(), 1);
		let signature = mir.functions[0].signature;
		let i32_ty = mir::ValueType::I32;
		assert_eq!(mir.signatures.params(signature), [i32_ty, i32_ty]);
		assert_eq!(mir.signatures.results(signature), [i32_ty]);
		assert_eq!(mir.exports.len(), 1);
		drop(graph);

		let (mut store, instance) = instantiate(source);
		let add = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "add")
			.expect("`add` must be exported");
		assert_eq!(add.call(&mut store, (5, 3)).unwrap(), 8);
	}

	#[test]
	fn lowers_direct_calls_and_a_local_initializer() {
		let source = r#"
            func double(x: i32) -> i32 { x * 2 }
            func plus_one(x: i32) -> i32 {
                local y: i32 = x + 1;
                y
            }
            func main() -> i32 { plus_one(double(4)) }
            export { main as "main" }
        "#;
		let (mut store, instance) = instantiate(source);
		let main = instance
			.get_typed_func::<(), i32>(&mut store, "main")
			.expect("`main` must be exported");
		assert_eq!(main.call(&mut store, ()).unwrap(), 9);
	}

	#[test]
	fn normalizes_an_alias_through_the_live_context() {
		let source = r#"
            type Count = i32;
            func add(a: Count, b: Count) -> Count { a + b }
            export { add as "add" }
        "#;
		let (mut store, instance) = instantiate(source);
		let add = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "add")
			.expect("`add` must be exported");
		assert_eq!(add.call(&mut store, (20, 22)).unwrap(), 42);
	}

	#[test]
	fn reports_an_aggregate_constant_pattern_as_an_eq_violation() {
		let source = r#"
            struct Pair(a: i32, b: i32);
            const ORIGIN: Pair = Pair(0, 0);
            func pick(p: Pair) -> i32 {
                match (p) {
                    const ORIGIN => { 1 },
                    _ => { 2 },
                }
            }
            export { pick as "pick" }
        "#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mut sema = crate::tir::check(&graph, &mut strings);
		let mir = crate::tir::lower(&mut sema, &strings).ok();
		let diagnostics = sema.diagnostics();
		assert!(
			mir.is_none(),
			"an aggregate constant pattern has no equality"
		);
		assert!(
			diagnostics.iter().any(|d| {
				d.message.contains("`Pair: Eq` is not satisfied")
					&& d.code.as_deref()
						== Some(DiagnosticCode::TraitBoundViolation.code())
			}),
			"expected an Eq trait-bound diagnostic, got {diagnostics:#?}"
		);
	}

	/// A slice parameter is its address and its length, as the host passes
	/// them; an element is read against that length.
	#[test]
	fn a_slice_parameter_is_indexed_against_its_length() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			func at(s: heap::*[u8], i: u32) -> u8 { s[i] }
			export { at as "at", heap as "heap" }
		"#;
		each_policy(source, |store, instance, memory| {
			memory.write(&mut *store, 100, b"wasm").unwrap();
			let at = instance
				.get_typed_func::<(u32, u32, u32), u32>(&mut *store, "at")
				.unwrap();
			assert_eq!(
				at.call(&mut *store, (100, 4, 3)).unwrap(),
				u32::from(b'm')
			);
			assert!(at.call(&mut *store, (100, 3, 3)).is_err());
		});
	}

	#[test]
	fn lowers_struct_construction_field_access_and_assignment() {
		let source = r#"
            struct Point(x: i32, mut y: i32);
            func first(p: Point) -> i32 { p.x }
            func local_field() -> i32 {
                local mut p: Point = Point(10, 20);
                p.y = 5;
                p.x + p.y
            }
            func call_field() -> i32 { Point(7, 9).x }
            func run() -> i32 {
                first(Point(3, 4)) + local_field() + call_field()
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, ()).unwrap(), 25);
	}

	#[test]
	fn nested_fields_are_flat_ranges_for_reads_and_updates() {
		let source = r#"
			struct Inner(a: i32, mut marker: (), mut b: i64);
			struct Outer(marker: (), mut inner: Inner, c: i32);
			func run() -> (i32, i64, i32) {
				local mut x: i32 = 0;
				local mut o: Outer = Outer((), Inner(1, (), 2), 3);
				o.inner = Inner(4, (), 5);
				o.inner.b = 99;
				o.inner.marker = block { x = x + 1; () };
				_ = o.inner.marker;
				(o.inner.a + x, o.inner.b, o.c)
			}
			export { run as "run" }
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		// Every signature's items are scalars: `Signatures::intern`
		// asserts it.
		crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("nested updates must lower");
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), (i32, i64, i32)>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), (5, 99, 3));
	}

	#[test]
	fn equal_memory_layouts_do_not_confuse_source_projection_shapes() {
		let source = r#"
			struct Wrapper(value: i32);
			struct Nested(x: Wrapper, y: i32);
			struct Plain(x: i32, y: i32);
			func nested(n: Nested) -> i32 { n.x.value + n.y }
			func plain(p: Plain) -> i32 { p.x + p.y }
			func run() -> (i32, i32) { (nested(Nested(Wrapper(3), 4)), plain(Plain(5, 6))) }
			export { run as "run" }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), (i32, i32)>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), (7, 11));
	}

	/// Two structs with the same scalars and different layouts: each store
	/// writes its own type's offsets, since every load and store is written
	/// per scalar at its offset and no MIR type holds a layout.
	#[test]
	fn same_slot_types_with_distinct_layouts_coexist_in_one_module() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			struct Sorted(a: u8, b: i64, c: u8);
			#[fixed_order]
			struct Fixed(a: u8, b: i64, c: u8);
			func write(sorted: u32, fixed: u32) {
				local s: heap::*Sorted = intrinsics::transmute(sorted);
				s.* = Sorted(1, 2, 3);
				local f: heap::*Fixed = intrinsics::transmute(fixed);
				f.* = Fixed(1, 2, 3);
			}
			export { write as "write", heap as "heap" }
		"#;
		each_policy(source, |store, instance, memory| {
			let write = instance
				.get_typed_func::<(u32, u32), ()>(&mut *store, "write")
				.unwrap();
			write.call(&mut *store, (0, 64)).unwrap();
			let bytes = memory.data(&*store);
			// Sorted: `b` at 0, `a` at 8, `c` at 9.
			assert_eq!(bytes[0..8], 2i64.to_le_bytes());
			assert_eq!((bytes[8], bytes[9]), (1, 3));
			// Fixed: `a` at 0, `b` at 8, `c` at 16.
			assert_eq!(bytes[64], 1);
			assert_eq!(bytes[72..80], 2i64.to_le_bytes());
			assert_eq!(bytes[80], 3);
		});
	}

	/// A place through a pointer to an unsized struct takes the pointer's
	/// counts: its sized fields first at constant offsets, then the slice,
	/// whose length is the field's count, indexed and addressed.
	#[test]
	fn places_through_an_unsized_struct_reach_its_fields() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			struct Text(bytes: [u8]);
			impl Text {
				func as_bytes<M: Memory>(&self: M::*Self) -> &{self} M::*[u8] {
					self.bytes.&
				}
			}
			struct Message(payload: [u8], header: u32);
			func run() -> (u32, u8, u8, u32, u32) {
				local &data: heap::*[u8] = "hello";
				local text = ptr::from_raw_parts::<P = heap::*Text>(
					ptr::address(&data),
					ptr::metadata(&data),
				);
				local message = ptr::from_flat_parts::<P = heap::*Message>(
					ptr::address(&data),
					1,
				);
				(
					text.as_bytes().len(),
					text.bytes[1],
					message.payload[0],
					message.payload.&.len(),
					message.header,
				)
			}
			export { run }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let run = instance
				.get_typed_func::<(), (u32, u32, u32, u32, u32)>(
					&mut store, "run",
				)
				.unwrap();
			assert_eq!(
				run.call(&mut store, ()).unwrap(),
				(
					5,
					u32::from(b'e'),
					u32::from(b'o'),
					1,
					u32::from_le_bytes(*b"hell"),
				)
			);
		}
	}

	/// Past the first unsized field an offset is read from the counts, as an
	/// unsized element's stride is: `second` starts after `first`'s bytes,
	/// aligned to `u32`, and a row of `[[u8]]` is its inner length long.
	#[test]
	fn runtime_offsets_and_strides_read_the_counts() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			struct Pair(first: [u8], second: [u32]);
			struct Rows(tag: u8, rows: [[u8]]);
			func run() -> (u8, u32, u32, u8, u8, u32) {
				// `first` is 3 bytes, `second` starts at 4.
				local &data: heap::*[u8] = [7, 8, 9, 0, 1, 0, 0, 0, 2, 0, 0, 0];
				local pair = ptr::from_flat_parts::<P = heap::*Pair>(
					ptr::address(&data),
					(3, 2),
				);
				// `tag` at 0, then 3 rows of 2 bytes from offset 1.
				local &grid: heap::*[u8] = [5, 10, 11, 20, 21, 30, 31];
				local rows = ptr::from_flat_parts::<P = heap::*Rows>(
					ptr::address(&grid),
					(3, 2),
				);
				(
					pair.first[2],
					pair.second[0],
					pair.second[1],
					rows.rows[1][0],
					rows.rows[2][1],
					rows.rows[2].&.len(),
				)
			}
			export { run }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let run = instance
				.get_typed_func::<(), (u32, u32, u32, u32, u32, u32)>(
					&mut store, "run",
				)
				.unwrap();
			assert_eq!(run.call(&mut store, ()).unwrap(), (9, 1, 2, 20, 31, 2));
		}
	}

	/// Nested unsized structs read their counts where the metadata has them:
	/// `body` starts after `title`'s bytes, aligned to `u32`, and its own
	/// fields are laid out over its run; a slice of `Text` is rectangular,
	/// each element as long as the inner count.
	#[test]
	fn nested_and_repeated_unsized_structs_read_their_counts() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			struct Text(bytes: [u8]);
			struct Message(header: u32, payload: [u8]);
			struct Doc(title: Text, body: Message);
			func run() -> (u8, u32, u8, u32, u8, u8) {
				// `title` is 2 bytes, `body` starts at 4: `header`, then
				// `payload`'s 3 bytes.
				local &data: heap::*[u8] = [1, 2, 0, 0, 9, 0, 0, 0, 30, 31, 32];
				local doc = ptr::from_flat_parts::<P = heap::*Doc>(
					ptr::address(&data),
					(2, 3),
				);
				// Three texts of two bytes each.
				local &words: heap::*[u8] = [10, 11, 20, 21, 30, 31];
				local texts = ptr::from_flat_parts::<P = heap::*[Text]>(
					ptr::address(&words),
					(3, 2),
				);
				(
					doc.title.bytes[1],
					doc.body.header,
					doc.body.payload[2],
					doc.body.payload.&.len(),
					texts[1].bytes[0],
					texts[2].bytes[1],
				)
			}
			export { run }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let run = instance
				.get_typed_func::<(), (u32, u32, u32, u32, u32, u32)>(
					&mut store, "run",
				)
				.unwrap();
			assert_eq!(
				run.call(&mut store, ()).unwrap(),
				(2, 9, 32, 3, 20, 31)
			);
		}
	}

	/// Stores through an unsized struct take the same addresses as loads:
	/// constant offsets for its sized fields, runtime offsets past the first
	/// unsized one, and nested runs for an unsized field of an unsized field.
	#[test]
	fn stores_through_an_unsized_struct_reach_its_fields() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			struct Pair(mut first: [u8], mut second: [u32]);
			struct Text(mut bytes: [u8]);
			struct Message(mut header: u32, mut payload: [u8]);
			struct Doc(mut title: Text, mut body: Message);
			func write(at: u32) {
				// `first` at 0, `second` at 4.
				local pair = ptr::from_flat_parts::<P = heap::*Pair>(
					at,
					(3, 2),
				);
				pair.first[0] = 7;
				pair.first[2] = 9;
				pair.second[0] = 100;
				pair.second[1] = 200;
				pair.second[1] += 5;
				// `header` at 16, `payload` from 20.
				local message = ptr::from_flat_parts::<P = heap::*Message>(
					at + 16,
					2,
				);
				message.header = 0x01020304;
				message.payload[1] = 42;
				// `title` at 32, `body` at 36: `header`, then `payload` from 40.
				local doc = ptr::from_flat_parts::<P = heap::*Doc>(
					at + 32,
					(2, 3),
				);
				doc.title.bytes[1] = 11;
				doc.body.header = 0x0A0B0C0D;
				doc.body.payload[2] = 33;
			}
			export { write as "write", heap as "heap" }
		"#;
		each_policy(source, |store, instance, memory| {
			let write = instance
				.get_typed_func::<u32, ()>(&mut *store, "write")
				.unwrap();
			write.call(&mut *store, 64).unwrap();
			let bytes = &memory.data(&*store)[64..];
			assert_eq!(bytes[0..3], [7, 0, 9]);
			assert_eq!(bytes[4..8], 100u32.to_le_bytes());
			assert_eq!(bytes[8..12], 205u32.to_le_bytes());
			assert_eq!(bytes[16..20], 0x01020304u32.to_le_bytes());
			assert_eq!(bytes[20..22], [0, 42]);
			assert_eq!(bytes[32..34], [0, 11]);
			assert_eq!(bytes[36..40], 0x0A0B0C0Du32.to_le_bytes());
			assert_eq!(bytes[40..43], [0, 0, 33]);
		});
	}

	/// A generic body reaches the fields of an unsized struct over its
	/// parameter: each instance lays the struct out for its own `T`, so the
	/// slice starts after a `u8` in one and after a `u64` in the other.
	#[test]
	fn a_generic_unsized_struct_is_laid_out_per_instance() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			struct Tagged<T>(value: T, name: [u8]);
			func read<M: Memory, T: Sized + Copy>(
				tagged: M::*Tagged<T>,
			) -> (T, M::Size, u8) {
				(tagged.value, tagged.name.&.len(), tagged.name[1])
			}
			func run() -> (u8, u32, u8, u64, u32, u8) {
				local &small: heap::*[u8] = [3, 10, 11];
				local &wide: heap::*[u8] = [9, 0, 0, 0, 0, 0, 0, 0, 20, 21, 22];
				local (a, b, c) = read(
					ptr::from_flat_parts::<P = heap::*Tagged<u8>>(
						ptr::address(&small),
						2,
					),
				);
				local (d, e, f) = read(
					ptr::from_flat_parts::<P = heap::*Tagged<u64>>(
						ptr::address(&wide),
						3,
					),
				);
				(a, b, c, d, e, f)
			}
			export { run }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let run = instance
				.get_typed_func::<(), (u32, u32, u32, u64, u32, u32)>(
					&mut store, "run",
				)
				.unwrap();
			assert_eq!(run.call(&mut store, ()).unwrap(), (3, 2, 11, 9, 3, 21));
		}
	}

	/// `Chars` walks from either end: `next_back` steps back over
	/// continuation bytes to the last character's start, `rev` turns it
	/// around, and the ends meet. `valid_up_to` is where validation stops.
	#[test]
	fn chars_walk_from_either_end_and_validation_says_where_it_stops() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			func code(c: Char) -> u32 { intrinsics::transmute(c) }
			func valid_up_to(bytes: heap::*[u8]) -> u32 { String::valid_up_to(&bytes) }
			/// The code points of `bytes` from the end, folded as
			/// `sum * 31 + c`, and how many there were.
			func backwards(bytes: heap::*[u8]) -> (u32, u32) {
				local mut it = String::from_utf8(&bytes).chars().rev();
				loop (n: u32 = 0, sum: u32 = 0) {
					local step = it.next();
					if (step.is_none()) { break (n, sum) };
					continue (n + 1, sum * 31 + code(step.unwrap()));
				}
			}
			/// The first and last characters, then whether the iterator
			/// left between them is done after one more from either end.
			func ends(bytes: heap::*[u8]) -> (u32, u32, u32, u32) {
				local mut it = String::from_utf8(&bytes).chars();
				local first = it.next();
				local last = it.next_back();
				local middle = it.next();
				local back = it.next_back();
				local after = it.next();
				(
					code(first.unwrap()),
					code(last.unwrap()),
					code(middle.unwrap()) * 10 + code(back.unwrap()),
					if (after.is_none()) { 1 } else { 0 },
				)
			}
			export { valid_up_to, backwards, ends, heap as "heap" }
		"#;
		let invalid: &[(&[u8], u32)] = &[
			(&[0xC0, 0x80], 0),
			(&[0xE0, 0x80, 0xAF], 0),
			(&[0xED, 0xA0, 0x80], 0),
			(&[0xF4, 0x90, 0x80, 0x80], 0),
			(&[0x61, 0xC2], 1),
			(&[0x61, 0x62, 0xE2, 0x82], 2),
			(&[0xF0, 0x9F, 0x98], 0),
			(&[0x80], 0),
			(&[0xE2, 0x28, 0xA1], 0),
			(&[0xF8, 0x88, 0x80, 0x80, 0x80], 0),
			(&[0xC1, 0xBF], 0),
			("aλ€🦀".as_bytes(), 10),
		];
		each_policy(source, |store, instance, memory| {
			let place = |store: &mut wasmtime::Store<()>, bytes: &[u8]| {
				memory.data_mut(&mut *store)[64..64 + bytes.len()]
					.copy_from_slice(bytes);
				(64u32, u32::try_from(bytes.len()).unwrap())
			};
			let valid_up_to = instance
				.get_typed_func::<(u32, u32), u32>(&mut *store, "valid_up_to")
				.unwrap();
			for &(bytes, expected) in invalid {
				let at = place(store, bytes);
				assert_eq!(
					valid_up_to.call(&mut *store, at).unwrap(),
					expected,
					"{bytes:x?}"
				);
			}
			let backwards = instance
				.get_typed_func::<(u32, u32), (u32, u32)>(
					&mut *store,
					"backwards",
				)
				.unwrap();
			let text = "aλ€🦀";
			let sum = text.chars().rev().fold(0u32, |sum, c| {
				sum.wrapping_mul(31).wrapping_add(u32::from(c))
			});
			let at = place(store, text.as_bytes());
			assert_eq!(backwards.call(&mut *store, at).unwrap(), (4, sum));
			let ends = instance
				.get_typed_func::<(u32, u32), (u32, u32, u32, u32)>(
					&mut *store,
					"ends",
				)
				.unwrap();
			let at = place(store, "a€🦀b".as_bytes());
			assert_eq!(
				ends.call(&mut *store, at).unwrap(),
				(0x61, 0x62, 0x20AC * 10 + 0x1F980, 1)
			);
		});
	}

	/// A `Builder` is a `WriteStr`: numbers write themselves in decimal
	/// through `Format`, with `-` before a negative one, and `write_str`
	/// copies text from the builder's memory.
	#[test]
	fn a_builder_writes_formatted_values_and_text() {
		let source = r#"
			use fmt::WriteStr;
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			func write(at: u32, capacity: u32) -> u32 {
				local zero: u32 = 0;
				local max: u64 = 0xFFFF_FFFF_FFFF_FFFF;
				local min: i64 = -0x7FFF_FFFF_FFFF_FFFF - 1;
				local small: i32 = -42;
				local narrow16: i16 = -32768;
				local narrow8: i8 = -128;
				local byte: u8 = 255;
				local accent: Char = 'é';
				local &near: heap::*[u8] = "|heap|";
				string::Builder::new(ptr::from_flat_parts::<P = heap::*[u8]>(
					at,
					capacity,
				))
					.write(zero)
					.write_char(' ')
					.write(max)
					.write_char(' ')
					.write(min)
					.write_char(' ')
					.write(small)
					.write_char(' ')
					.write(narrow16)
					.write_char(' ')
					.write(narrow8)
					.write_char(' ')
					.write(byte)
					.write(accent)
					.write_str(&String::from_utf8_unchecked(&near))
					.len()
			}
			export { write, heap as "heap" }
		"#;
		let expected = "0 18446744073709551615 -9223372036854775808 -42 -32768 -128 255é|heap|";
		each_policy(source, |store, instance, memory| {
			let write = instance
				.get_typed_func::<(u32, u32), u32>(&mut *store, "write")
				.unwrap();
			let len = u32::try_from(expected.len()).unwrap();
			assert_eq!(write.call(&mut *store, (64, 128)).unwrap(), len);
			assert_eq!(
				&memory.data(&*store)[64..64 + expected.len()],
				expected.as_bytes()
			);
			// The last text no longer fits.
			assert!(write.call(&mut *store, (64, len - 1)).is_err());
		});
	}

	/// `Bool` writes `true` or `false`, a literal in the sink's memory.
	#[test]
	fn a_builder_writes_a_bool() {
		let source = r#"
			use fmt::WriteStr;
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			func start() -> u32 { intrinsics::transmute(heap::DATA_END) }
			func write(yes: u32) -> u32 {
				local flag = yes != 0;
				string::Builder::new(ptr::from_flat_parts::<P = heap::*[u8]>(
					start(),
					64,
				))
					.write(flag)
					.write_char(' ')
					.write(!flag)
					.len()
			}
			export { start, write, heap as "heap" }
		"#;
		each_policy(source, |store, instance, memory| {
			let start = instance
				.get_typed_func::<(), u32>(&mut *store, "start")
				.unwrap();
			let write = instance
				.get_typed_func::<u32, u32>(&mut *store, "write")
				.unwrap();
			let start =
				usize::try_from(start.call(&mut *store, ()).unwrap()).unwrap();
			let len =
				usize::try_from(write.call(&mut *store, 1).unwrap()).unwrap();
			assert_eq!(
				&memory.data(&*store)[start..start + len],
				b"true false"
			);
		});
	}

	/// `.format_hex()` writes an integer of any width in lowercase hexadecimal
	/// without leading zeros, formatting a signed integer as its
	/// two's-complement bits at its own width.
	#[test]
	fn hex_writes_an_integer_in_lowercase_without_leading_zeros() {
		let source = r#"
			use fmt::WriteStr;
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			func write(at: u32) -> u32 {
				local zero: u32 = 0;
				local nine: u8 = 9;
				local ten: u16 = 10;
				local word: u32 = 0xDEAD_BEEF;
				local max: u64 = 0xFFFF_FFFF_FFFF_FFFF;
				local high: u64 = 0x1000_0000_0000_0000;
				local neg8: i8 = -1;
				local neg16: i16 = -1;
				local neg32: i32 = -1;
				local neg64: i64 = -1;
				string::Builder::new(ptr::from_flat_parts::<P = heap::*[u8]>(at, 128))
					.write(zero.format_hex())
					.write_char(' ')
					.write(nine.format_hex())
					.write_char(' ')
					.write(ten.format_hex())
					.write_char(' ')
					.write(word.format_hex())
					.write_char(' ')
					.write(max.format_hex())
					.write_char(' ')
					.write(high.format_hex())
					.write_char(' ')
					.write(neg8.format_hex())
					.write_char(' ')
					.write(neg16.format_hex())
					.write_char(' ')
					.write(neg32.format_hex())
					.write_char(' ')
					.write(neg64.format_hex())
					.len()
			}
			export { write, heap as "heap" }
		"#;
		let expected = "0 9 a deadbeef ffffffffffffffff 1000000000000000 ff ffff ffffffff ffffffffffffffff";
		each_policy(source, |store, instance, memory| {
			let write = instance
				.get_typed_func::<u32, u32>(&mut *store, "write")
				.unwrap();
			let len = write.call(&mut *store, 64).unwrap();
			assert_eq!(
				&memory.data(&*store)[64..64 + len as usize],
				expected.as_bytes()
			);
		});
	}

	/// `.format_octal()` writes an integer of any width in octal without leading
	/// zeros, formatting a signed integer as its two's-complement bits at its
	/// own width.
	#[test]
	fn octal_writes_an_integer_without_leading_zeros() {
		let source = r#"
			use fmt::WriteStr;
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			func write(at: u32) -> u32 {
				local zero: u32 = 0;
				local seven: u8 = 7;
				local eight: u16 = 8;
				local mode: u32 = 493;
				local max: u64 = 0xFFFF_FFFF_FFFF_FFFF;
				local high: u64 = 0x8000_0000_0000_0000;
				local neg8: i8 = -1;
				local neg16: i16 = -1;
				local neg32: i32 = -1;
				local neg64: i64 = -1;
				string::Builder::new(ptr::from_flat_parts::<P = heap::*[u8]>(at, 256))
					.write(zero.format_octal())
					.write_char(' ')
					.write(seven.format_octal())
					.write_char(' ')
					.write(eight.format_octal())
					.write_char(' ')
					.write(mode.format_octal())
					.write_char(' ')
					.write(max.format_octal())
					.write_char(' ')
					.write(high.format_octal())
					.write_char(' ')
					.write(neg8.format_octal())
					.write_char(' ')
					.write(neg16.format_octal())
					.write_char(' ')
					.write(neg32.format_octal())
					.write_char(' ')
					.write(neg64.format_octal())
					.len()
			}
			export { write, heap as "heap" }
		"#;
		let expected = "0 7 10 755 1777777777777777777777 1000000000000000000000 377 177777 37777777777 1777777777777777777777";
		each_policy(source, |store, instance, memory| {
			let write = instance
				.get_typed_func::<u32, u32>(&mut *store, "write")
				.unwrap();
			let len = write.call(&mut *store, 64).unwrap();
			assert_eq!(
				&memory.data(&*store)[64..64 + len as usize],
				expected.as_bytes()
			);
		});
	}

	/// `.format_binary()` writes an integer of any width in binary without leading
	/// zeros, formatting a signed integer as its two's-complement bits at its
	/// own width.
	#[test]
	fn binary_writes_an_integer_without_leading_zeros() {
		let source = r#"
			use fmt::WriteStr;
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			func write(at: u32) -> u32 {
				local zero: u32 = 0;
				local five: u8 = 5;
				local high: u64 = 0x8000_0000_0000_0000;
				local neg8: i8 = -1;
				local neg16: i16 = -1;
				local neg32: i32 = -1;
				local neg64: i64 = -1;
				string::Builder::new(ptr::from_flat_parts::<P = heap::*[u8]>(at, 256))
					.write(zero.format_binary())
					.write_char(' ')
					.write(five.format_binary())
					.write_char(' ')
					.write(high.format_binary())
					.write_char(' ')
					.write(neg8.format_binary())
					.write_char(' ')
					.write(neg16.format_binary())
					.write_char(' ')
					.write(neg32.format_binary())
					.write_char(' ')
					.write(neg64.format_binary())
					.len()
			}
			export { write, heap as "heap" }
		"#;
		let expected = format!(
			"0 101 1{} {} {} {} {}",
			"0".repeat(63),
			"1".repeat(8),
			"1".repeat(16),
			"1".repeat(32),
			"1".repeat(64),
		);
		each_policy(source, |store, instance, memory| {
			let write = instance
				.get_typed_func::<u32, u32>(&mut *store, "write")
				.unwrap();
			let len = write.call(&mut *store, 64).unwrap();
			assert_eq!(
				&memory.data(&*store)[64..64 + len as usize],
				expected.as_bytes()
			);
		});
	}

	/// `encode_utf8` packs a character's bytes into one value, the first
	/// lowest, across each length's boundaries; `byte` past them traps.
	#[test]
	fn a_char_encodes_its_utf8_bytes_into_one_value() {
		let source = r#"
			func encode(value: u32) -> (u32, u32, u32, u32, u32) {
				local sequence = Char::from_u32_unchecked(value).encode_utf8();
				(
					sequence.len(),
					byte(sequence, 0),
					byte(sequence, 1),
					byte(sequence, 2),
					byte(sequence, 3),
				)
			}
			func byte(sequence: string::Utf8Char, i: u32) -> u32 {
				if (i < sequence.len()) { intrinsics::transmute(sequence.byte(i)) } else { 0 }
			}
			func past_the_end() -> u8 {
				local a: Char = 'a';
				a.encode_utf8().byte(1)
			}
			export { encode, past_the_end }
		"#;
		let (mut store, instance) = instantiate(source);
		let encode = instance
			.get_typed_func::<u32, (u32, u32, u32, u32, u32)>(
				&mut store, "encode",
			)
			.unwrap();
		for value in [
			0, 0x41, 0x7F, 0x80, 0xE9, 0x7FF, 0x800, 0x20AC, 0xFFFF, 0x1_0000,
			0x1_F980, 0x10_FFFF,
		] {
			let c = char::from_u32(value).unwrap();
			let mut expected = [0u8; 4];
			let len = c.encode_utf8(&mut expected).len();
			let [a, b, c, d] = expected.map(u32::from);
			assert_eq!(
				encode.call(&mut store, value).unwrap(),
				(u32::try_from(len).unwrap(), a, b, c, d),
				"U+{value:04X}"
			);
		}
		let past_the_end = instance
			.get_typed_func::<(), u32>(&mut store, "past_the_end")
			.unwrap();
		assert!(past_the_end.call(&mut store, ()).is_err());
	}

	/// A string literal placed as a `String` is its bytes and their length,
	/// in the memory its context names: returned, held, passed, named by a
	/// constant, and in a memory a generic body is given.
	#[test]
	fn a_string_literal_is_placed_as_a_string() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			#[memory_limits{ min_pages = 1 }]
			memory wide: u64;
			const GREETING: heap::*String = "héllo";
			func count<M: Memory>() -> M::Size { local &s: M::*String = "wörld!"; s.char_count() }
			func run() -> (u32, u32, u32, u64, u32) {
				local last = GREETING.chars().rev().next();
				(
					GREETING.len(),
					GREETING.char_count(),
					count::<M = heap>(),
					count::<M = wide>(),
					intrinsics::transmute(last.unwrap()),
				)
			}
			func greeting() -> &{static} heap::*String { GREETING }
			export { run, greeting, heap as "heap" }
		"#;
		each_policy(source, |store, instance, memory| {
			let run = instance
				.get_typed_func::<(), (u32, u32, u32, u64, u32)>(
					&mut *store,
					"run",
				)
				.unwrap();
			assert_eq!(
				run.call(&mut *store, ()).unwrap(),
				(6, 5, 6, 6, u32::from('o'))
			);
			let greeting = instance
				.get_typed_func::<(), (u32, u32)>(&mut *store, "greeting")
				.unwrap();
			let (at, len) = greeting.call(&mut *store, ()).unwrap();
			let (at, len) = (at as usize, len as usize);
			assert_eq!(&memory.data(&*store)[at..at + len], "héllo".as_bytes());
		});
	}

	/// An `Option` holds a value or none, made by `Some` and `None`:
	/// `unwrap` returns the value and traps on none, `unwrap_or` falls back
	/// instead.
	#[test]
	fn an_option_holds_a_value_or_none() {
		let source = r#"
			func n(b: Bool) -> u32 { if (b) { 1 } else { 0 } }
			func run() -> (u32, u32, u32, u32, u64) {
				local seven: u32 = 7;
				local some = Some(seven);
				local none: Option<u64> = None();
				(
					some.unwrap(),
					n(some.is_some()) * 10 + n(some.is_none()),
					n(none.is_some()) * 10 + n(none.is_none()),
					some.unwrap_or(9),
					none.unwrap_or(9),
				)
			}
			func unwrap_none() -> u32 { Option::<T = u32>::none().unwrap() }
			export { run, unwrap_none }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), (u32, u32, u32, u32, u64)>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), (7, 10, 1, 7, 9));
		let unwrap_none = instance
			.get_typed_func::<(), u32>(&mut store, "unwrap_none")
			.unwrap();
		assert!(unwrap_none.call(&mut store, ()).is_err());
	}

	/// Every primitive has a `Default` value made from nothing: zero,
	/// `False`, or U+0000.
	#[test]
	fn primitives_have_a_default_value() {
		let source = r#"
			func run() -> (i32, u64, f64, u32, u32) {
				(
					i32::default(),
					u64::default(),
					f64::default(),
					if (Bool::default()) { 1 } else { 0 },
					intrinsics::transmute(Char::default()),
				)
			}
			export { run }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), (i32, u64, f64, u32, u32)>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), (0, 0, 0.0, 0, 0));
	}

	/// `String` reads its UTF-8 bytes through the pointer: lengths in bytes
	/// and characters, characters decoded at a boundary, substrings that keep
	/// to boundaries, searches, trimming and ASCII case, and validation.
	#[test]
	fn a_string_reads_its_utf8_through_the_pointer() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			func text(&bytes: heap::*[u8]) -> &{bytes} heap::*String {
				String::from_utf8(&bytes)
			}
			func n(b: Bool) -> u32 { if (b) { 1 } else { 0 } }
			func code(c: Char) -> u32 { intrinsics::transmute(c) }
			func measures() -> (u32, u32, u32, u32, u32, u32, u32) {
				local &s = text(" héllo wörld ");
				local &emoji = text("a😀");
				(
					s.len(),
					s.char_count(),
					code(s.char_at(2)),
					n(s.is_char_boundary(3)),
					code(emoji.char_at(1)),
					emoji.char_count() * 10 + emoji.char_at(1).len_utf8(),
					n(s.is_empty()),
				)
			}
			func searches() -> (u32, u32, u32, u32, u32, u32, u32, u32) {
				local &s = text(" héllo wörld ");
				local &trimmed = s.trim_ascii();
				local (&left, &right) = s.split_at(7);
				(
					trimmed.len(),
					n(trimmed.starts_with(&text("hé"))),
					n(trimmed.ends_with(&text("rld"))),
					n(s.contains(&text("wör"))),
					n(s.contains(&text("wor"))),
					n(s.substring(1, 6).equals(&text("héllo"))),
					left.len() * 100 + right.len(),
					n(text("HeLLo").eq_ignore_ascii_case(&text("hello"))),
				)
			}
			func checks() -> (u32, u32, u32, u32, u32) {
				(
					n(String::is_utf8::<M = heap>(&[0xC3, 0x28])),
					n(String::is_utf8::<M = heap>(&[0xED, 0xA0, 0x80])),
					n(String::is_utf8::<M = heap>(&[0xF0, 0x9F, 0x98, 0x80])),
					n(String::is_utf8::<M = heap>(&[0xE2, 0x82])),
					n(text("abc").is_ascii()) * 10 + n(text("é").is_ascii()),
				)
			}
			func split_inside() -> u32 { text("é").substring(0, 1).len() }
			func invalid() -> u32 { text([0xFF]).len() }
			export { measures, searches, checks, split_inside, invalid }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let measures = instance
				.get_typed_func::<(), (u32, u32, u32, u32, u32, u32, u32)>(
					&mut store, "measures",
				)
				.unwrap();
			assert_eq!(
				measures.call(&mut store, ()).unwrap(),
				(15, 13, 0xE9, 0, 0x1F600, 24, 0)
			);
			let searches = instance
				.get_typed_func::<(), (u32, u32, u32, u32, u32, u32, u32, u32)>(
					&mut store, "searches",
				)
				.unwrap();
			assert_eq!(
				searches.call(&mut store, ()).unwrap(),
				(13, 1, 1, 1, 0, 1, 708, 1)
			);
			let checks = instance
				.get_typed_func::<(), (u32, u32, u32, u32, u32)>(
					&mut store, "checks",
				)
				.unwrap();
			assert_eq!(checks.call(&mut store, ()).unwrap(), (0, 0, 1, 0, 10));
			for trapping in ["split_inside", "invalid"] {
				let run = instance
					.get_typed_func::<(), u32>(&mut store, trapping)
					.unwrap();
				assert!(run.call(&mut store, ()).is_err(), "{trapping}");
			}
		}
	}

	/// `Chars` iterates a string, returning the iterator after each
	/// character with the character, and none at the end, which traps on
	/// `unwrap`; a `Builder` writes characters, strings and
	/// ASCII case conversions after one another into the buffer it is given.
	#[test]
	fn strings_are_walked_by_chars_and_written_by_a_builder() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			func text(&bytes: heap::*[u8]) -> &{bytes} heap::*String {
				String::from_utf8(&bytes)
			}
			use fmt::WriteStr;
			func code(c: Char) -> u32 { intrinsics::transmute(c) }
			func walk() -> (u32, u32, u32, u32) {
				local mut it = text("hé😀!").chars();
				local (count, sum) = loop (count: u32 = 0, sum: u32 = 0) {
					local step = it.next();
					if (step.is_none()) { break (count, sum) };
					continue (count + 1, sum + code(step.unwrap()));
				};
				local mut after = text("hé😀!").chars();
				_ = after.next();
				local mut empty = text("").chars();
				local step = empty.next();
				local again = empty.next();
				local done: u32 = if (step.is_none() && again.is_none()) {
					1
				} else {
					0
				};
				(count, sum, after.rest().len(), done)
			}
			func past_the_end() -> u32 {
				code(text("").chars().next().unwrap())
			}
			func build(at: u32, capacity: u32) -> u32 {
				local buffer = ptr::from_flat_parts::<P = heap::*[u8]>(
					at,
					capacity,
				);
				local built = string::Builder::new(buffer)
					.write_char('[')
					.write_str(&text("wör"))
					.write_char('😀')
					.push_ascii_uppercase(&text("ld é"))
					.push_ascii_lowercase(&text("!AB"))
					.write_char(']')
					.finish();
				built.len()
			}
			export { walk, past_the_end, build, heap as "heap" }
		"#;
		let expected = "[wör😀LD é!ab]";
		each_policy(source, |store, instance, memory| {
			let walk = instance
				.get_typed_func::<(), (u32, u32, u32, u32)>(&mut *store, "walk")
				.unwrap();
			let sum = ['h', 'é', '😀', '!'].iter().map(|&c| u32::from(c)).sum();
			assert_eq!(walk.call(&mut *store, ()).unwrap(), (4, sum, 7, 1));
			let past_the_end = instance
				.get_typed_func::<(), u32>(&mut *store, "past_the_end")
				.unwrap();
			assert!(past_the_end.call(&mut *store, ()).is_err());
			let build = instance
				.get_typed_func::<(u32, u32), u32>(&mut *store, "build")
				.unwrap();
			let len = u32::try_from(expected.len()).unwrap();
			assert_eq!(build.call(&mut *store, (64, len)).unwrap(), len);
			assert_eq!(
				&memory.data(&*store)[64..64 + expected.len()],
				expected.as_bytes()
			);
			// One byte short: the last push does not fit.
			assert!(build.call(&mut *store, (64, len - 1)).is_err());
		});
	}

	/// A pointer to a struct whose one field is a slice carries the slice's
	/// length, so converting it to a pointer to the field keeps every byte.
	#[test]
	fn a_pointer_to_a_wrapped_slice_keeps_its_length() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			struct String(bytes: [u8]);
			func as_bytes<M: Memory>(s: M::*String) -> M::*[u8] { intrinsics::transmute(s) }
			func run() -> (u32, u8) {
				local &data: heap::*[u8] = "hello";
				local s = ptr::from_raw_parts::<P = heap::*String>(ptr::address(&data), ptr::metadata(&data));
				local bytes = as_bytes(s);
				(bytes.len(), bytes[4])
			}
			export { run }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let run = instance
				.get_typed_func::<(), (u32, u32)>(&mut store, "run")
				.unwrap();
			assert_eq!(run.call(&mut store, ()).unwrap(), (5, u32::from(b'o')));
		}
	}

	#[test]
	fn computed_argument_tuples_preserve_subpack_and_zero_sized_parameters() {
		let source = r#"
			struct Pair(a: i32, b: i32);
			func args(x: i32) -> (Pair, (), i32) { (Pair(x, 2), (), 3) }
			func sum(p: Pair, marker: (), c: i32) -> i32 { p.a + p.b + c }
			func units() -> ((), ()) { ((), ()) }
			func empty(a: (), b: ()) -> i32 { 7 }
			func run() -> i32 { sum(args(10)) + empty(units()) }
			export { run as "run" }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 22);
	}

	#[test]
	fn zero_sized_tuple_elements_execute_once_in_written_order() {
		let source = r#"
			func identity(value: ((), ())) -> ((), ()) { value }
			func run() -> i32 {
				local mut trace: i32 = 0;
				local _ = (
					block { trace = trace * 10 + 1; () },
					block { trace = trace * 10 + 2; () },
				);
				trace
			}
			export { run, identity }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let run = instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap();
			assert_eq!(run.call(&mut store, ()).unwrap(), 12);
			// Source fields keep their meaning but contribute no Wasm slots.
			instance
				.get_typed_func::<(), ()>(&mut store, "identity")
				.unwrap()
				.call(&mut store, ())
				.unwrap();
		}
	}

	#[test]
	fn zero_sized_tuple_elements_preserve_nested_effects() {
		let source = r#"
			struct Zero();
			func run() -> i32 {
				local mut trace: i32 = 0;
				local _ = (
					(
						block { trace = trace * 10 + 1; () },
						block { trace = trace * 10 + 2; Zero() },
					),
					block { trace = trace * 10 + 3; () },
				);
				trace
			}
			export { run }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let run = instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap();
			assert_eq!(run.call(&mut store, ()).unwrap(), 123);
		}
	}

	#[test]
	fn zero_sized_tuple_elements_preserve_traps_and_stop_later_effects() {
		let source = r#"
			global mut trace: i32 = 0;
			func mark(digit: i32) { trace.set(trace.get() * 10 + digit); }
			func fail() { core::trap() }
			func read() -> i32 { trace.get() }
			func run() -> i32 {
				local _ = (mark(1), fail(), mark(2));
				7
			}
			export { run, read }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let run = instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap();
			assert!(run.call(&mut store, ()).is_err());
			let read = instance
				.get_typed_func::<(), i32>(&mut store, "read")
				.unwrap();
			assert_eq!(read.call(&mut store, ()).unwrap(), 1);
		}
	}

	#[test]
	fn erased_zero_sized_values_still_execute_calls_and_can_trap() {
		for source in [
			r#"struct Zero(marker: ()); func fail() { core::trap() } func run() -> i32 { local z: Zero = Zero(fail()); _ = z; 7 } export { run as "run" }"#,
			r#"struct Zero(mut marker: ()); func fail() { core::trap() } func run() -> i32 { local mut z: Zero = Zero(()); z.marker = fail(); 7 } export { run as "run" }"#,
			r#"struct Zero(); func make() -> Zero { core::trap() } func run() -> i32 { _ = make(); 7 } export { run as "run" }"#,
		] {
			let (mut store, instance) = instantiate(source);
			let run = instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap();
			assert!(run.call(&mut store, ()).is_err());
		}
	}

	#[test]
	fn lowers_nested_field_access() {
		let source = r#"
            struct Inner(a: i32, b: i32);
            struct Outer(inner: Inner, c: i32);
            func pick(o: Outer) -> i32 { o.inner.b }
            func run() -> i32 { pick(Outer(Inner(1, 2), 3)) }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, ()).unwrap(), 2);
	}

	/// A struct's values stay in declaration order, as its Wasm parameters
	/// are, while its byte offsets are sorted by alignment (TIR's).
	#[test]
	fn mixed_alignment_aggregate_keeps_declaration_value_order() {
		let source = r#"
            struct Mixed(a: u8, b: i64, c: u8);
            func take(m: Mixed) -> i64 { m.b + 1 }
            func run() -> i64 { take(Mixed(1, 1000000000000, 2)) }
            export { run as "run", take as "take" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i64>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, ()).unwrap(), 1_000_000_000_001);
		let take = instance
			.get_typed_func::<(i32, i64, i32), i64>(&mut store, "take")
			.expect("a struct parameter is its scalars in declaration order");
		assert_eq!(take.call(&mut store, (1, 41, 2)).unwrap(), 42);
	}

	#[test]
	fn lowers_tuple_values_as_aggregates() {
		let source = r#"
            func identity(t: (i32, i32)) -> (i32, i32) { t }
            func run() -> (i32, i32) { identity((3, 4)) }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), (i32, i32)>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, ()).unwrap(), (3, 4));
	}

	#[test]
	fn every_instance_of_an_inline_function_is_flagged_inline() {
		let source = r#"
			#[inline]
			func twice<T: Add + Copy>(x: T) -> T { x + x }
			func small(a: u32) -> u32 { twice(a) }
			func big(b: u64) -> u64 { twice(b) }
			export { small as "small", big as "big" }
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("the source lowers");
		// `small`, `big`, `twice` for `u32` and `u64`, and core's `#[inline]`
		// `add` for each.
		assert_eq!(mir.functions.len(), 6);
		assert_eq!(mir.function_flags.len(), mir.functions.len());
		let exported: Vec<mir::FunctionId> = mir
			.exports
			.iter()
			.map(|export| match export.item {
				mir::Item::Function(id) => id,
				_ => unreachable!("only functions are exported"),
			})
			.collect();
		for (id, _) in mir.functions_with_ids() {
			assert_eq!(
				mir.flags(id).contains(mir::FunctionFlags::INLINE),
				!exported.contains(&id),
				"{id:?}"
			);
		}
	}

	#[test]
	fn instantiates_a_generic_struct_field_type() {
		let source = r#"
            struct Pair<T>(first: T, second: T);
            func sum(p: Pair<i32>) -> i32 { p.first + p.second }
            func run() -> i32 { sum(Pair{ first = 3, second = 4 }) }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, ()).unwrap(), 7);
	}

	#[test]
	fn a_generic_function_has_one_instance_per_argument_list() {
		// Inferred and written arguments name the same instance.
		let source = r#"
			func id<T: StackValue>(x: T) -> T { x }
			func run(a: i32, b: i64) -> (i32, i64) {
				(id(a) + id::<T = i32>(a), id(b))
			}
			export { run as "run" }
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("`id` must lower");
		assert_eq!(mir.functions.len(), 3, "`run`, `id<i32>` and `id<i64>`");
		drop(graph);
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(i32, i64), (i32, i64)>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (4, 9)).unwrap(), (8, 9));
	}

	#[test]
	fn a_generic_callee_receives_its_callers_arguments() {
		// `pair`'s call of `id` names `id<T>`, which is `id<u8>` and
		// `id<Wrap<u32>>` in the two instances of `pair`.
		let source = r#"
			struct Wrap<T>(value: T);
			impl<T: Copy> Wrap<T>: Copy;
			func id<T: StackValue>(x: T) -> T { x }
			func pair<T: Copy>(x: T) -> (T, T) { (id(x), id::<T>(x)) }
			func run(a: u8, b: u32) -> u32 {
				local (c, d) = pair(a);
				local (Wrap(e), Wrap(f)) = pair(Wrap(b));
				intrinsics::transmute::<From = u8, Into = u32>(c) + intrinsics::transmute::<From = u8, Into = u32>(d) + e * f
			}
			export { run as "run" }
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("`pair` must lower");
		assert_eq!(mir.functions.len(), 5, "`run`, two `pair`s, two `id`s");
		drop(graph);
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(i32, u32), u32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (2, 3)).unwrap(), 13);
	}

	#[test]
	fn a_generic_impl_method_runs_on_a_concrete_type() {
		let source = r#"
			struct Pair<T>(a: T, b: T);
			impl<T: StackValue> Pair<T> {
				pub func new(a: T, b: T) -> Pair<T> { Pair(a, b) }
				pub func swap(self: Self) -> Pair<T> { local Pair(a, b) = self; Pair(b, a) }
			}
			func run(x: u32, y: u32) -> u32 {
				local Pair(a, b) = Pair::new(x, y).swap();
				a * 10 + b
			}
			export { run as "run" }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(u32, u32), u32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (1, 2)).unwrap(), 21);
	}

	#[test]
	fn a_recursive_generic_call_with_the_same_arguments_is_one_instance() {
		let source = r#"
			func count<T: StackValue>(x: T, n: u32) -> u32 {
				if (n == 0) { 0 } else { count(x, n - 1) + 1 }
			}
			func run(n: u32) -> u32 { count((1: u8), n) }
			export { run as "run" }
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("`count` must lower");
		assert_eq!(mir.functions.len(), 2);
		drop(graph);
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<u32, u32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 5).unwrap(), 5);
	}

	#[test]
	fn an_operator_on_a_type_parameter_runs_each_instances_impl() {
		let source = r#"
			func sum<T: Add>(a: T, b: T) -> T { a + b }
			func small(x: u32) -> u32 { sum(x, 1) }
			func large(x: u64) -> u64 { sum(x, 2) }
			func float(x: f32) -> f32 { sum(x, 0.5) }
			export { small as "small", large as "large", float as "float" }
		"#;
		let (mut store, instance) = instantiate(source);
		let small = instance
			.get_typed_func::<u32, u32>(&mut store, "small")
			.unwrap();
		let large = instance
			.get_typed_func::<u64, u64>(&mut store, "large")
			.unwrap();
		let float = instance
			.get_typed_func::<f32, f32>(&mut store, "float")
			.unwrap();
		assert_eq!(small.call(&mut store, 4).unwrap(), 5);
		assert_eq!(large.call(&mut store, 1 << 40).unwrap(), (1 << 40) + 2);
		assert_eq!(float.call(&mut store, 1.0).unwrap(), 1.5);
	}

	#[test]
	fn lexical_trait_scope_selects_the_member_without_restricting_proofs() {
		let source = r#"
			struct S();
			mod a {
				pub trait A: StackValue {
					func extension(self: Self) -> u32 { 1 }
				}
				impl super::S: A {}
			}
			mod b {
				pub trait B: StackValue {
					func extension(self: Self) -> u32 { 2 }
				}
				impl super::S: B {}
			}
			use a::A as Imported;
			func bounded<T: b::B>(x: T) -> u32 { x.extension() }
			func run() -> u32 {
				S().extension() * 100
					+ <S as b::B>::extension(S()) * 10
					+ bounded(S())
			}
			export { run as "run" }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), u32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 122);
	}

	#[test]
	fn a_trait_method_on_a_type_parameter_runs_the_impl_its_type_selects() {
		let source = r#"
			trait Shape: StackValue { func area(&self: Self) -> u32; }
			struct Square(side: u32);
			struct Rect(w: u32, h: u32);
			impl Square: Shape {
				func area(&self: Self) -> u32 {
					self.side * self.side
				}
			}
			impl Rect: Shape {
				func area(&self: Self) -> u32 {
					self.w * self.h
				}
			}
			func twice<S: Shape>(s: S) -> u32 { s.area() + S::area(&s) }
			func run(a: u32, b: u32) -> u32 {
				twice(Square(a)) * 1000 + twice(Rect(a, b))
			}
			export { run as "run" }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(u32, u32), u32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (3, 4)).unwrap(), 18 * 1000 + 24);
	}

	#[test]
	fn an_inherited_default_runs_for_a_concrete_and_an_abstract_self() {
		let source = r#"
			trait Counter: StackValue {
				func base(self: Self) -> u32;
				func next(self: Self) -> u32 { self.base() + 1 }
			}
			struct A(v: u32);
			struct B(v: u32);
			impl A: Counter {
				func base(self: Self) -> u32 { local A(v) = self; v }
			}
			impl B: Counter {
				func base(self: Self) -> u32 { local B(v) = self; v }
				func next(self: Self) -> u32 { self.base() + 100 }
			}
			func through<C: Counter>(c: C) -> u32 { c.next() }
			func direct(x: u32) -> u32 { A(x).next() }
			func generic(x: u32) -> u32 { through(A(x)) * 1000 + through(B(x)) }
			export { direct as "direct", generic as "generic" }
		"#;
		let (mut store, instance) = instantiate(source);
		let direct = instance
			.get_typed_func::<u32, u32>(&mut store, "direct")
			.unwrap();
		let generic = instance
			.get_typed_func::<u32, u32>(&mut store, "generic")
			.unwrap();
		assert_eq!(direct.call(&mut store, 1).unwrap(), 2);
		assert_eq!(generic.call(&mut store, 1).unwrap(), 2 * 1000 + 101);
	}

	#[test]
	fn core_s_inherited_ne_runs_on_a_type_parameter() {
		let source = r#"
			func differ<T: PartialEq>(a: T, b: T) -> Bool { a != b }
			func run(a: u32, b: u32) -> u32 {
				if (differ(a, b)) { 1 } else { 0 }
			}
			export { run as "run" }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(u32, u32), u32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (1, 1)).unwrap(), 0);
		assert_eq!(run.call(&mut store, (1, 2)).unwrap(), 1);
	}

	#[test]
	fn an_associated_constant_is_read_per_instance() {
		let source = r#"
			trait Sized { const SIZE: u32; }
			struct Small();
			struct Big();
			impl Small: Sized { const SIZE: u32 = 4; }
			impl Big: Sized { const SIZE: u32 = 64; }
			func size<T: Sized>() -> u32 { T::SIZE }
			func run() -> u32 { size::<T = Small>() + size::<T = Big>() * 100 + Big::SIZE }
			export { run as "run" }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), u32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 4 + 6400 + 64);
	}

	/// Segments past `<T as Trait>::Assoc` are members its bounds declare,
	/// for a concrete receiver as for an abstract one.
	#[test]
	fn a_path_continues_past_a_trait_qualified_member() {
		let source = r#"
			trait Make: StackValue {
				const START: u32;
				func make() -> Self;
				func get(self: Self) -> u32;
			}
			trait Container { type Item: Make; }
			struct Counter(n: u32);
			impl Counter: Make {
				const START: u32 = 5;
				func make() -> Self { Counter(40) }
				func get(self: Self) -> u32 { local Counter(n) = self; n }
			}
			struct Bag();
			impl Bag: Container { type Item = Counter; }
			func build<C: Container>() -> u32 {
				<C as Container>::Item::make().get() + <C as Container>::Item::START
			}
			func run() -> u32 {
				<Bag as Container>::Item::make().get() + build::<C = Bag>()
			}
			export { run as "run" }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), u32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 40 + 40 + 5);
	}

	/// An impl's untyped constant takes each impl instance's value, read
	/// directly and through a representability bound.
	#[test]
	fn an_untyped_impl_constant_is_read_per_instance() {
		let source = r#"
			trait Count { const N: int; }
			struct One();
			struct Wrap<T>(value: T);
			impl One: Count { const N: int = 3; }
			impl<T: Sized> Wrap<T>: Count { const N: int = T::SIZE * 2; }
			impl<T: Sized> Wrap<T> { const K: int = T::SIZE - 2; }
			func count<C: Count::{ const N: u32 }>() -> u32 { C::N }
			func direct() -> u64 { <Wrap<u32> as Count>::N }
			func bounded() -> u32 { count::<C = One>() + count::<C = Wrap<u64>>() * 100 }
			func signed() -> i32 { Wrap::<T = u8>::K }
			export { direct as "direct", bounded as "bounded", signed as "signed" }
		"#;
		let (mut store, instance) = instantiate(source);
		let direct = instance
			.get_typed_func::<(), u64>(&mut store, "direct")
			.unwrap();
		let bounded = instance
			.get_typed_func::<(), u32>(&mut store, "bounded")
			.unwrap();
		let signed = instance
			.get_typed_func::<(), i32>(&mut store, "signed")
			.unwrap();
		assert_eq!(direct.call(&mut store, ()).unwrap(), 8);
		assert_eq!(bounded.call(&mut store, ()).unwrap(), 3 + 1600);
		assert_eq!(signed.call(&mut store, ()).unwrap(), -1);
	}

	/// A constant clause's constant reads each instance's value.
	#[test]
	fn a_constant_under_a_clause_is_read_per_instance() {
		let source = r#"
			struct Wrap<T>(value: T);
			impl<T: Sized> Wrap<T> { const SIZED: int = T::SIZE * 100; }
			func sized<T: Sized>() -> u32 where (const <Wrap<T>>::SIZED: u32) {
				Wrap::<T = T>::SIZED
			}
			func forwarded<T: Sized>() -> u32 where (const <Wrap<T>>::SIZED: u16) {
				sized::<T = T>()
			}
			func run() -> u32 { sized::<T = u8>() + forwarded::<T = u64>() * 1000 }
			export { run as "run" }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), u32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 100 + 800 * 1000);
	}

	#[test]
	fn an_untyped_const_int_parameter_runs_with_negative_and_wide_values() {
		let source = r#"
			func add_const<const N: int>(x: i32) -> i32
				where (const N >= -10, const N <= 10)
			{
				x + N
			}
			func as_u64<const N: int>() -> u64 where (const N: u64) { N }
			func run_i32() -> i32 {
				add_const::<N = -5>(20) * 100 + add_const::<N = 7>(10)
			}
			func run_u64() -> u64 { as_u64::<N = 18446744073709551615>() }
			export { run_i32 as "run_i32", run_u64 as "run_u64" }
		"#;
		let (mut store, instance) = instantiate(source);
		let run_i32 = instance
			.get_typed_func::<(), i32>(&mut store, "run_i32")
			.unwrap();
		assert_eq!(run_i32.call(&mut store, ()).unwrap(), 15 * 100 + 17);
		let run_u64 = instance
			.get_typed_func::<(), u64>(&mut store, "run_u64")
			.unwrap();
		assert_eq!(run_u64.call(&mut store, ()).unwrap(), u64::MAX);
	}

	#[test]
	fn char_const_comparison_clauses_run_with_char_and_byte_materialization() {
		let source = r#"
			func digit_value<const C: char>(c: const C) -> u8
				where (const C >= '0', const C <= '9')
			{
				local b: u8 = c;
				b - '0'
			}
			func is_seven<const C: Char>(c: const C) -> u32
				where (const C >= '0', const C <= '9')
			{
				local ch: Char = c;
				if (ch == '7') { 7 } else { 0 }
			}
			func run() -> u32 {
				digit_value('5').extend_u32() * 100 + is_seven('7')
			}
			export { run as "run" }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), u32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 507);
	}

	#[test]
	fn a_compound_assignment_on_a_type_parameter_runs_its_impl() {
		let source = r#"
			func triple<T: Add + Copy>(x: T) -> T {
				local mut acc = x;
				acc += x;
				acc += x;
				acc
			}
			func run(x: i64) -> i64 { triple(x) }
			export { run as "run" }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i64, i64>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, -7).unwrap(), -21);
	}

	#[test]
	fn a_generic_impl_method_dispatches_on_its_impl_s_parameter() {
		let source = r#"
			struct Pair<T>(a: T, b: T);
			impl<T: Add> Pair<T> {
				pub func total(self: Self) -> T {
					local Pair(a, b) = self;
					a + b
				}
			}
			func run(x: u32, y: u32) -> u32 { Pair(x, y).total() }
			export { run as "run" }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(u32, u32), u32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (2, 5)).unwrap(), 7);
	}

	#[test]
	fn a_function_item_value_is_called_as_its_function() {
		let source = r#"
			func double(x: u32) -> u32 { x * 2 }
			func add(a: u32, b: u32) -> u32 { a + b }
			func apply<F: Call::{ Args == u32, Result == u32 }>(f: F, x: u32) -> u32 {
				f(x)
			}
			func run(x: u32) -> u32 {
				local g = add;
				apply(double, x) + g(x, 1)
			}
			export { run as "run" }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<u32, u32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 5).unwrap(), 10 + 6);
	}

	/// The diagnostics with `code` that building `source` reports, which must
	/// emit no MIR.
	fn build_reports(
		source: &str,
		code: DiagnosticCode,
	) -> Vec<Diagnostic<FileId>> {
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mut sema = crate::tir::check(&graph, &mut strings);
		let mir = crate::tir::lower(&mut sema, &strings).ok();
		let diagnostics = sema.diagnostics();
		assert!(mir.is_none(), "a failed instantiation emits no MIR");
		diagnostics
			.iter()
			.filter(|d| d.code.as_deref() == Some(code.code()))
			.cloned()
			.collect()
	}

	#[test]
	fn a_doubling_type_reaches_the_slot_limit_first() {
		// Each level is one interned type and twice the values of the last,
		// so the slot limit stops it at about sixteen levels, long before the
		// recursion limit would.
		let source = r#"
			func grow<T: Copy>(x: T, n: u32) -> u32 {
				if (n == 0) { 0 } else { grow((x, x), n - 1) }
			}
			func run(n: u32) -> u32 { grow((1: u8), n) }
			export { run as "run" }
		"#;
		let reports = build_reports(source, DiagnosticCode::SlotLimit);
		assert_eq!(reports.len(), 1, "{reports:#?}");
		assert_eq!(
			reports[0].severity,
			codespan_reporting::diagnostic::Severity::Error
		);
		assert!(
			reports[0].message.starts_with("the type `((((")
				&& reports[0].message.ends_with(")` is too large to lower")
				&& reports[0].message.contains("...)"),
			"{}",
			reports[0].message
		);
		assert!(
			build_reports(source, DiagnosticCode::RecursionLimit).is_empty()
		);
	}

	#[test]
	fn a_doubling_zero_sized_type_reaches_the_recursion_limit() {
		// No slots, so only the recursion limit stops it, and its message
		// names a type of 2^128 leaves by printing only the start of it.
		let source = r#"
			func grow<T: Copy>(x: T, n: u32) -> u32 {
				if (n == 0) { 0 } else { grow((x, x), n - 1) }
			}
			func run(n: u32) -> u32 { grow((), n) }
			export { run as "run" }
		"#;
		let reports = build_reports(source, DiagnosticCode::RecursionLimit);
		assert_eq!(reports.len(), 1, "{reports:#?}");
		assert!(reports[0].message.len() < 200, "{}", reports[0].message);
		assert!(
			reports[0].message.contains("...)"),
			"{}",
			reports[0].message
		);
	}

	#[test]
	fn unbounded_polymorphic_recursion_reaches_the_recursion_limit() {
		// Directly, and through a second function, every call wraps its
		// argument once more, so no instance repeats.
		for source in [
			r#"
				struct Wrap<T>(value: T);
				func grow<T: StackValue>(x: T, n: u32) -> u32 {
					if (n == 0) { 0 } else { grow(Wrap(x), n - 1) }
				}
				func run(n: u32) -> u32 { grow((1: u8), n) }
				export { run as "run" }
			"#,
			r#"
				struct Wrap<T>(value: T);
				func ping<T: StackValue>(x: T, n: u32) -> u32 {
					if (n == 0) { 0 } else { pong(Wrap(x), n - 1) }
				}
				func pong<T: StackValue>(x: T, n: u32) -> u32 { ping(x, n) }
				func run(n: u32) -> u32 { ping((1: u8), n) }
				export { run as "run" }
			"#,
		] {
			let mut strings = crate::symbols::Keyword::create_interner();
			let graph = crate::tir::signatures::tests::source_graph(
				source,
				&mut strings,
			);
			let mut sema = crate::tir::check(&graph, &mut strings);
			let mir = crate::tir::lower(&mut sema, &strings).ok();
			let diagnostics = sema.diagnostics();
			assert!(mir.is_none(), "an unbounded instantiation emits no MIR");
			let reports: Vec<_> = diagnostics
				.iter()
				.filter(|d| {
					d.code.as_deref()
						== Some(DiagnosticCode::RecursionLimit.code())
				})
				.collect();
			assert_eq!(reports.len(), 1, "{diagnostics:#?}");
			let report = reports[0];
			assert_eq!(
				report.severity,
				codespan_reporting::diagnostic::Severity::Error
			);
			assert!(
				report.message.starts_with(
					"reached the recursion limit while instantiating `"
				) && report.message.contains("Wrap<Wrap<"),
				"{}",
				report.message
			);
			assert_eq!(report.labels.len(), 2);
		}
	}

	#[test]
	fn lowers_a_nested_generic_struct() {
		let source = r#"
            struct Wrapper<T>(value: T);
            struct Pair<T>(a: T, b: T);
            func pick(p: Pair<Wrapper<i32>>) -> i32 { p.b.value }
            func run() -> i32 { pick(Pair(Wrapper(1), Wrapper(2))) }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, ()).unwrap(), 2);
	}

	#[test]
	fn assigns_a_whole_aggregate_local() {
		let source = r#"
            struct Point(x: i32, y: i32);
            func run() -> i32 {
                local mut p: Point = Point(1, 2);
                p = Point(3, 4);
                p.x * 10 + p.y
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, ()).unwrap(), 34);
	}

	/// A tuple `local` pattern projects its elements from the value; a local
	/// initializer is read in place rather than copied first.
	#[test]
	fn destructures_a_tuple_local_from_a_parameter() {
		let source = r#"
            func run(pair: (i32, i32)) -> i32 {
                local (a, b) = pair;
                a * 10 + b
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (1, 2)).unwrap(), 12);
	}

	/// A structural `local` pattern spills a non-local initializer once and
	/// binds its fields from the temporary.
	#[test]
	fn destructures_a_struct_local_from_a_call() {
		let source = r#"
            struct Pair(a: i32, b: i32);
            struct Outer(pair: Pair, c: i32);
            func make() -> Outer { Outer(Pair(1, 2), 3) }
            func run() -> i32 {
                local Outer(Pair(a, _), c) = make();
                a * 10 + c
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 13);
	}

	/// A named struct pattern binds its fields in declaration order whatever
	/// names the pattern gives them.
	#[test]
	fn destructures_a_named_struct_local_with_field_renames() {
		let source = r#"
            struct Point(x: i32, y: i32);
            func run() -> i32 {
                local Point{ x as a, y as b } = Point{ x = 1, y = 2 };
                a * 10 + b
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 12);
	}

	/// Rest elements and zero-sized fields bind nothing and occupy no slot.
	#[test]
	fn destructures_nested_rest_and_zero_sized_local_fields() {
		let source = r#"
            struct Marker();
            struct Pair(a: i32, b: i32);
            struct Outer(pair: Pair, marker: Marker, c: i32);
            func run() -> i32 {
                local Outer(Pair(a, ..), .., c) = Outer(Pair(3, 2), Marker(), 4);
                a * 10 + c
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 34);
	}

	/// A local `|` pattern is irrefutable, so its first alternative binds.
	#[test]
	fn an_irrefutable_or_local_pattern_binds_its_first_alternative() {
		let source = r#"
            func run(pair: (i32, i32)) -> i32 {
                local (a, b) | (a, b) = pair;
                a * 10 + b
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (5, 6)).unwrap(), 56);
	}

	/// A destructuring initializer that diverges never binds anything.
	#[test]
	fn a_diverging_destructuring_initializer_is_unreachable() {
		let source = r#"
            use core::trap as stop;
            func run() -> i32 {
                local (a, b): (i32, i32) = stop();
                a + b
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert!(run.call(&mut store, ()).is_err());
	}

	/// Primitive compound assignment reads the target, applies the operator,
	/// and stores the result back.
	#[test]
	fn lowers_primitive_compound_assignment() {
		let source = r#"
            func run() -> i32 {
                local mut x: i32 = 1;
                x += 2;
                x *= 3;
                x <<= 1;
                x -= 4;
                x
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 14);
	}

	/// A nested field is projected to its flat slot range, updated there,
	/// and leaves the surrounding aggregate intact.
	#[test]
	fn compound_assignment_updates_a_nested_field_in_place() {
		let source = r#"
            struct Inner(mut a: i32, marker: (), mut b: i64);
            struct Outer(marker: (), mut inner: Inner, mut c: i32);
            func run() -> (i32, i64, i32) {
                local mut o: Outer = Outer((), Inner(1, (), 2), 3);
                o.inner.a += 4;
                o.inner.b *= 7;
                o.c += 2;
                (o.inner.a, o.inner.b, o.c)
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), (i32, i64, i32)>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), (5, 14, 5));
	}

	/// A concrete operator impl lowers to a direct call whose receiver is the
	/// target's current value and whose result is stored back.
	#[test]
	fn compound_assignment_through_a_concrete_operator_impl() {
		let source = r#"
            struct Total(value: i32);
            impl Total: Add {
                func add(self: Self, rhs: Self) -> Self {
                    Total(self.value + rhs.value)
                }
            }
            func run() -> i32 {
                local mut total = Total(1);
                total += Total(2);
                total.value
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 3);
	}

	/// A concrete compound assignment also evaluates its operand before
	/// reading the receiver target.
	#[test]
	fn a_concrete_compound_operand_runs_before_the_target_read() {
		let source = r#"
            struct Total(value: i32);
            impl Total: Add {
                func add(self: Self, rhs: Self) -> Self {
                    Total(self.value + rhs.value)
                }
            }
            func run() -> i32 {
                local mut total = Total(1);
                total += block { total = Total(10); Total(2) };
                total.value
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 12);
	}

	/// `target = target op value` evaluates the operand first, then reads
	/// the target. The operand can therefore overwrite the target before the
	/// read that the operator uses.
	#[test]
	fn a_compound_operand_runs_before_the_target_read() {
		let source = r#"
            func run() -> i32 {
                local mut x: i32 = 1;
                x += block { x = 10; 2 };
                x
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 12);
	}

	/// The operand still goes on the operator's right, so a non-commutative
	/// operator is not accidentally reversed when it is evaluated first.
	#[test]
	fn a_compound_operand_keeps_the_operator_order() {
		let source = r#"
            func run() -> i32 {
                local mut x: i32 = 1;
                x -= block { x = 10; 2 };
                x
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 8);
	}

	/// A diverging operand prevents the store and leaves the whole statement
	/// unreachable.
	#[test]
	fn a_diverging_compound_operand_is_unreachable() {
		let source = r#"
            use core::trap as stop;
            func run() -> i32 {
                local mut x: i32 = 1;
                x += stop();
                x
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert!(run.call(&mut store, ()).is_err());
	}

	#[test]
	fn lowers_a_zero_field_struct() {
		let source = r#"
            struct Marker();
            func make() -> Marker { Marker() }
            func run() -> i32 {
                local m: Marker = make();
                _ = m;
                5
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, ()).unwrap(), 5);
	}

	#[test]
	fn drops_a_multi_scalar_aggregate_value() {
		let source = r#"
            struct Point(x: i32, y: i32);
            func run() -> i32 {
                _ = Point(1, 2);
                5
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, ()).unwrap(), 5);
	}

	#[test]
	fn zero_sized_field_still_has_a_value_and_no_slot() {
		let source = r#"
            struct HasUnit(a: u8, u: (), b: u8);
            func last(w: HasUnit) -> u8 { w.b }
            func run() -> u8 { last(HasUnit(3, (), 4)) }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, ()).unwrap(), 4);
	}

	/// A call whose argument diverges never reaches the callee. The optimizer
	/// must stop at the argument's `unreachable` instead of materializing a
	/// value for it.
	#[test]
	fn a_diverging_call_argument_makes_the_call_unreachable() {
		let source = r#"
            use core::trap as stop;
            func identity(x: i32) -> i32 { x }
            func run() -> i32 { identity(stop()) }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert!(run.call(&mut store, ()).is_err());
	}

	/// A call whose declared result is `!` runs for its effects but never
	/// hands control back. The caller must be terminated rather than falling
	/// through as if the call were a unit expression.
	#[test]
	fn a_call_to_a_diverging_function_never_returns() {
		let source = r#"
            use core::trap as stop;
            func fail() -> ! { stop() }
            func run() -> i32 { fail() }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert!(run.call(&mut store, ()).is_err());
	}

	/// Divergence propagates out of both operand positions, and the operand
	/// written first is the one evaluated first.
	#[test]
	fn a_diverging_binary_operand_makes_the_operation_unreachable() {
		let source = r#"
            use core::trap as stop;
            func left(x: i32) -> i32 { stop() + x }
            func right(x: i32) -> i32 { x + stop() }
            func both(x: i32) -> i32 { stop() + stop() }
            export { left as "left", right as "right", both as "both" }
        "#;
		let (mut store, instance) = instantiate(source);
		for name in ["left", "right", "both"] {
			let run = instance
				.get_typed_func::<i32, i32>(&mut store, name)
				.unwrap_or_else(|_| panic!("`{name}` must be exported"));
			assert!(run.call(&mut store, 0).is_err(), "{name}");
		}
	}

	/// A diverging unary operand makes the unary expression unreachable in
	/// either the arithmetic or the logical form.
	#[test]
	fn a_diverging_unary_operand_makes_the_operation_unreachable() {
		let source = r#"
            use core::trap as stop;
            func negate(x: i32) -> i32 { -stop() }
            func logical(x: Bool) -> Bool { !stop() }
            export { negate as "negate", logical as "logical" }
        "#;
		let (mut store, instance) = instantiate(source);
		for name in ["negate", "logical"] {
			let run = instance
				.get_typed_func::<i32, i32>(&mut store, name)
				.unwrap_or_else(|_| panic!("`{name}` must be exported"));
			assert!(run.call(&mut store, 0).is_err(), "{name}");
		}
	}

	/// A diverging initializer leaves its local unbound and the rest of the
	/// block unreachable.
	#[test]
	fn a_diverging_local_initializer_is_unreachable() {
		let source = r#"
            use core::trap as stop;
            func run() -> i32 {
                local x = stop();
                x
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert!(run.call(&mut store, ()).is_err());
	}

	/// Dropping a diverging value is still divergence; the drop itself does
	/// not turn the expression into a unit value.
	#[test]
	fn a_diverging_drop_is_unreachable() {
		let source = r#"
            use core::trap as stop;
            func run() -> i32 {
                _ = stop();
                7
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert!(run.call(&mut store, ()).is_err());
	}

	/// A diverging statement makes the rest of the body unreachable even
	/// when a later expression gives the block a non-`Never` type. The
	/// function still needs an explicit terminator after the divergence.
	#[test]
	fn a_diverging_statement_before_a_result_still_terminates_the_body() {
		let source = r#"
            use core::trap as stop;
            func fail() -> ! { stop() }
            func run() -> i32 { fail(); 1 }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert!(run.call(&mut store, ()).is_err());
	}

	/// A return whose value diverges never performs the return.
	#[test]
	fn a_diverging_return_value_is_unreachable() {
		let source = r#"
            use core::trap as stop;
            func run() -> i32 { return stop() }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert!(run.call(&mut store, ()).is_err());
	}

	// ── loops, breaks, continues and labelled blocks ──────────────────────

	#[test]
	fn exit_results_capture_a_computed_break_before_carried_updates() {
		let source = r#"
			func sum() -> i32 {
				local mut i: i32 = 1;
				local mut total: i32 = 0;
				loop {
					total += i;
					if (i == 3) { break total; }
					i += 1;
				}
			}
			func later() -> i32 {
				local mut x: i32 = 1;
				local result = loop { x += 1; break x * 10; };
				x = 100;
				result + x
			}
			export { sum, later }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			for (name, expected) in [("sum", 6), ("later", 120)] {
				let run = instance
					.get_typed_func::<(), i32>(&mut store, name)
					.unwrap();
				assert_eq!(run.call(&mut store, ()).unwrap(), expected);
			}
		}
	}

	#[test]
	fn exit_results_do_not_recompute_identical_values_from_multiple_exits() {
		let source = r#"
			func sum(stop: i32) -> i32 {
				local mut i: i32 = 1;
				local mut total: i32 = 0;
				loop {
					total += i;
					if (i == stop) { break total; }
					if (i == 3) { break total; }
					i += 1;
				}
			}
			export { sum }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let sum = instance
				.get_typed_func::<i32, i32>(&mut store, "sum")
				.unwrap();
			for (stop, expected) in [(1, 1), (2, 3), (3, 6), (4, 6)] {
				assert_eq!(sum.call(&mut store, stop).unwrap(), expected);
			}
		}
	}

	#[test]
	fn exit_results_capture_aggregate_slots_and_block_fallthrough() {
		let source = r#"
			struct Result(total: i32, marker: (), tail: (i32, i32));
			func aggregate(stop: i32) -> Result {
				local mut i: i32 = 1;
				local mut total: i32 = 0;
				loop {
					total += i;
					if (i == stop) { break Result(total, (), (i, total + 1)); }
					if (i == 3) { break Result(total + 10, (), (i, total + 11)); }
					i += 1;
				}
			}
			func block_result(flag: Bool) -> (i32, i32) {
				local mut total: i32 = 1;
				local result = block :done {
					total += 1;
					if (flag) { break :done total * 10; }
					total += 1;
					total * 10
				};
				(result, total)
			}
			export { aggregate, block_result }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let aggregate = instance
				.get_typed_func::<i32, (i32, i32, i32)>(&mut store, "aggregate")
				.unwrap();
			assert_eq!(aggregate.call(&mut store, 2).unwrap(), (3, 2, 4));
			assert_eq!(aggregate.call(&mut store, 4).unwrap(), (16, 3, 17));
			let block = instance
				.get_typed_func::<i32, (i32, i32)>(&mut store, "block_result")
				.unwrap();
			assert_eq!(block.call(&mut store, 1).unwrap(), (20, 2));
			assert_eq!(block.call(&mut store, 0).unwrap(), (30, 3));
		}
	}

	#[test]
	fn exit_results_capture_aggregate_block_breaks_and_fallthrough() {
		let source = r#"
			global mut counter: i32 = 0;
			func run(flag: Bool) -> (i32, (), (i32, i32)) {
				counter.set(1);
				local result: (i32, (), (i32, i32)) = block :done {
					local before = counter.get();
					counter.set(2);
					if (flag) { break :done (before, (), (counter.get(), 3)); }
					counter.set(4);
					(before, (), (counter.get(), 5))
				};
				counter.set(9);
				result
			}
			export { run }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let run = instance
				.get_typed_func::<i32, (i32, i32, i32)>(&mut store, "run")
				.unwrap();
			assert_eq!(run.call(&mut store, 1).unwrap(), (1, 2, 3));
			assert_eq!(run.call(&mut store, 0).unwrap(), (1, 4, 5));
		}
	}

	/// A loop leaves through its `break`, carrying the value it gives.
	#[test]
	fn a_loop_break_carries_the_loop_result() {
		let source = r#"
            func run() -> i32 { loop { break 42; } }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.expect("`run` must be exported")
				.call(&mut store, ())
				.unwrap(),
			42
		);
	}

	/// C05: `x * x` is one node for the `||` operand and the update, so the
	/// back edge reads it after the iteration where `i == 1` skipped the
	/// operand. Placed in the operand's branch only, that iteration read the
	/// previous one's square (f(2) was 4, f(3) 16).
	#[test]
	fn a_back_edge_value_shared_with_a_skipped_operand_is_computed_every_iteration()
	 {
		let source = r#"
            func run(n: i32) -> f64 {
                local mut x: f64 = 2;
                local mut i: i32 = 0;
                local mut hits: i32 = 0;
                loop {
                    if (i >= n) { break x; }
                    if (i == 1 || x * x > 1000) { hits += 1; }
                    x = x * x;
                    i += 1;
                }
            }
            export { run as "run" }
        "#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let run = instance
				.get_typed_func::<i32, f64>(&mut store, "run")
				.expect("`run` must be exported");
			for (n, expected) in [(1, 4.0), (2, 16.0), (3, 256.0), (4, 65536.0)]
			{
				assert_eq!(
					run.call(&mut store, n).unwrap(),
					expected,
					"n = {n}"
				);
			}
		}
	}

	/// C05's original reproducer: the escape-time loop shares `zr * zr` and
	/// `zi * zi` between the `||` operand and the next iteration's values.
	#[test]
	fn an_escape_time_loop_with_a_short_circuit_condition_runs() {
		let source = r#"
            func escape(real: f64, imag: f64, limit: i32) -> i32 {
                local mut zr: f64 = 0;
                local mut zi: f64 = 0;
                local mut iterations: i32 = 0;
                loop {
                    if (iterations >= limit || zr * zr + zi * zi > 4) {
                        break iterations;
                    }
                    local next_real = zr * zr - zi * zi + real;
                    zi = 2 * zr * zi + imag;
                    zr = next_real;
                    iterations += 1;
                }
            }
            export { escape as "escape" }
        "#;
		fn reference(real: f64, imag: f64, limit: i32) -> i32 {
			let (mut zr, mut zi, mut iterations) = (0.0f64, 0.0f64, 0);
			loop {
				if iterations >= limit || zr * zr + zi * zi > 4.0 {
					break iterations;
				}
				let next_real = zr * zr - zi * zi + real;
				zi = 2.0 * zr * zi + imag;
				zr = next_real;
				iterations += 1;
			}
		}
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let escape = instance
				.get_typed_func::<(f64, f64, i32), i32>(&mut store, "escape")
				.expect("`escape` must be exported");
			for y in -12..=12 {
				for x in -20..=8 {
					let (real, imag) = (x as f64 / 8.0, y as f64 / 8.0);
					assert_eq!(
						escape.call(&mut store, (real, imag, 50)).unwrap(),
						reference(real, imag, 50),
						"({real}, {imag})"
					);
				}
			}
		}
	}

	/// A bare `break` gives the loop the unit value.
	#[test]
	fn a_bare_break_leaves_the_loop_with_unit() {
		let source = r#"
            func run() { loop { break; } }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		instance
			.get_typed_func::<(), ()>(&mut store, "run")
			.expect("`run` must be exported")
			.call(&mut store, ())
			.unwrap();
	}

	/// A loop result is an ordinary value: it initializes a local like any
	/// other expression.
	#[test]
	fn a_loop_result_initializes_a_local() {
		let source = r#"
            func run() -> i32 {
                local n: i32 = loop { break 3; };
                n + 1
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			4
		);
	}

	/// Each loop owns its scope: an unlabelled break leaves the innermost
	/// loop, not any outer one.
	#[test]
	fn nested_loops_break_their_own_scopes() {
		let source = r#"
            func run() -> i32 {
                loop {
                    loop { break; }
                    break 7;
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			7
		);
	}

	/// A labelled break can leave an outer loop from an inner one.
	#[test]
	fn a_labelled_break_leaves_the_named_outer_loop() {
		let source = r#"
            func run() -> i32 {
                loop :outer {
                    loop {
                        break :outer 8;
                    }
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			8
		);
	}

	/// A labelled block is a break target of its own; its value comes from
	/// the break, not from falling off the end.
	#[test]
	fn a_labelled_block_takes_its_value_from_break() {
		let source = r#"
            func run() -> i32 {
                block :done { break :done 9; }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			9
		);
	}

	/// A labelled block that simply falls through still yields its last
	/// expression: its label does not create a join by itself.
	#[test]
	fn a_labelled_block_falls_through_like_any_block() {
		let source = r#"
            func run() -> i32 {
                block :done { 6 }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			6
		);
	}

	/// A break inside a loop can leave an enclosing labelled block instead
	/// of the loop, skipping the rest of the loop body.
	#[test]
	fn a_break_can_leave_a_loop_for_an_enclosing_labelled_block() {
		let source = r#"
            func run() -> i32 {
                block :done {
                    loop {
                        break :done 4;
                    }
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			4
		);
	}

	/// A multi-scalar value crosses a loop join like it crosses an `if`'s:
	/// every scalar needs its own carried result.
	#[test]
	fn an_aggregate_break_value_crosses_the_loop_join() {
		let source = r#"
            func run() -> (i32, i32) { loop { break (1, 2); } }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), (i32, i32)>(&mut store, "run")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			(1, 2)
		);
	}

	/// An empty loop has no exit at all; it must still encode as valid
	/// Wasm. Instantiating does not run it.
	#[test]
	fn an_empty_loop_encodes() {
		let source = r#"
            func run() -> ! { loop {} }
            export { run as "run" }
        "#;
		let _ = instantiate(source);
	}

	// ── constants ────────────────────────────────────────────────────────

	/// `True` and `False` are `Bool`'s variants, and a `const` of that type
	/// reads the same way.
	#[test]
	fn bool_literals_and_constants_lower() {
		let source = r#"
            const YES: Bool = True;
            func yes() -> Bool { True }
            func no() -> Bool { False }
            func named() -> Bool { YES }
            export { yes as "yes", no as "no", named as "named" }
        "#;
		let (mut store, instance) = instantiate(source);
		for (name, expected) in [("yes", 1), ("no", 0), ("named", 1)] {
			let run = instance
				.get_typed_func::<(), i32>(&mut store, name)
				.unwrap_or_else(|_| panic!("`{name}` must be exported"));
			assert_eq!(run.call(&mut store, ()).unwrap(), expected, "{name}");
		}
	}

	/// A constant keeps the checked width, signedness and float precision,
	/// including values that do not fit `i64`.
	#[test]
	fn scalar_constants_keep_their_checked_type() {
		let source = r#"
            const TWO: i32 = 2;
            const SIX: i32 = TWO * 3;
            const NEG: i8 = -5;
            const BIG: u64 = 18446744073709551615;
            const HALF: f64 = 0.5;
            const NFLAG: f32 = -1.5;
            func six() -> i32 { SIX }
            func neg() -> i8 { NEG }
            func big() -> u64 { BIG }
            func half() -> f64 { HALF }
            func nflag() -> f32 { NFLAG }
            export {
                six as "six", neg as "neg", big as "big",
                half as "half", nflag as "nflag",
            }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "six")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			6
		);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "neg")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			-5
		);
		assert_eq!(
			instance
				.get_typed_func::<(), u64>(&mut store, "big")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			u64::MAX
		);
		assert_eq!(
			instance
				.get_typed_func::<(), f64>(&mut store, "half")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			0.5
		);
		assert_eq!(
			instance
				.get_typed_func::<(), f32>(&mut store, "nflag")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			-1.5
		);
	}

	#[test]
	fn enum_initializers_use_the_surrounding_scope_not_variant_bindings() {
		let source = r#"
			const Base: u32 = 7;
			enum Value(value: u32) { Base = 2, Result = Base }
			func run() -> Value { Value::Result }
			export { run as "run" }
		"#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), u32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 7);
	}

	/// A variant written without a value counts on from the one before it;
	/// the checker evaluates that when it reads the constant.
	#[test]
	fn enum_variant_constants_include_implicit_discriminants() {
		let source = r#"
            enum Color(value: u8) { Red = 3, Green, Blue }
            func green() -> Color { Color::Green }
            func blue() -> Color { Color::Blue }
            export { green as "green", blue as "blue" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "green")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			4
		);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "blue")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			5
		);
	}

	/// An aggregate constant is already flat in declaration order; each
	/// scalar becomes its own leaf node and the whole is assembled once.
	#[test]
	fn aggregate_constants_are_assembled_from_flat_scalars() {
		let source = r#"
            struct Point(x: i32, y: i32);
            struct Flags(on: Bool, off: Bool);
            const P: Point = Point(3, 4);
            const F: Flags = Flags(True, False);
            func sum() -> i32 { P.x + P.y }
            func on() -> Bool { F.on }
            func off() -> Bool { F.off }
            export { sum as "sum", on as "on", off as "off" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "sum")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			7
		);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "on")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			1
		);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "off")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			0
		);
	}

	/// Nesting is already flattened in the constant's value, so a nested
	/// aggregate constant assembles in one go too.
	#[test]
	fn a_nested_aggregate_constant_is_flat() {
		let source = r#"
            struct Inner(a: i32, b: i32);
            struct Outer(inner: Inner, c: i32);
            const O: Outer = Outer(Inner(1, 2), 3);
            func run() -> i32 { O.inner.a + O.inner.b + O.c }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			6
		);
	}

	/// A constant is a value wherever any other expression is, including an
	/// `if` condition.
	#[test]
	fn a_bool_constant_drives_control_flow() {
		let source = r#"
            const YES: Bool = True;
            func run() -> i32 { if (YES) { 1 } else { 2 } }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			1
		);
	}

	/// A unit-valued constant has no slots, so it becomes a no-op.
	#[test]
	fn a_unit_constant_is_a_noop() {
		let source = r#"
            const NOTHING: () = ();
            func run() { NOTHING }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		instance
			.get_typed_func::<(), ()>(&mut store, "run")
			.unwrap()
			.call(&mut store, ())
			.unwrap();
	}

	// ── method calls ─────────────────────────────────────────────────────

	/// An inherent method lowers to a direct call whose first argument is
	/// its receiver; the method body itself is lowered as its own function.
	#[test]
	fn an_inherent_method_call_reaches_its_body() {
		let source = r#"
            struct Point(x: i32, y: i32);
            impl Point {
                func sum(self: Self) -> i32 { self.x + self.y }
                func scaled(self: Self, k: i32) -> i32 { self.sum() * k }
            }
            func run() -> i32 { Point(2, 3).scaled(4) }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			20
		);
	}

	/// An inherent method whose impl's bounds hold is called ahead of a
	/// trait's member of the same name.
	#[test]
	fn an_inherent_method_with_bounds_runs_ahead_of_a_trait_member() {
		let source = r#"
            struct Open();
            struct Conn<S>(fd: i32);
            trait CanSend {}
            impl Open: CanSend {}
            trait Fallback: StackValue { func send(self: Self) -> i32; }
            impl<S> Conn<S>: Fallback { func send(self: Self) -> i32 { 99 } }
            impl<S: CanSend> Conn<S> { func send(self: Self) -> i32 { self.fd + 1 } }
            func run() -> i32 { Conn::<S = Open>{ fd = 41 }.send() }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			42
		);
	}

	/// Named arguments are reordered into the callee's order; the receiver
	/// still runs before the reordered argument evaluations.
	#[test]
	fn named_method_arguments_keep_written_order() {
		let source = r#"
            struct Point(x: i32, y: i32);
            impl Point {
                func combine(self: Self, a: i32, b: i32) -> i32 { a - b }
            }
            func run() -> i32 {
                Point(0, 0).combine{ b = 5, a = 10 }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			5
		);
	}

	/// A zero-sized receiver occupies no argument slot, even when the
	/// remaining arguments are reordered through temporaries.
	#[test]
	fn a_zero_sized_receiver_survives_argument_reordering() {
		let source = r#"
            struct Marker();
            impl Marker {
                func combine(self: Self, a: i32, b: i32) -> i32 { a - b }
            }
            func run() -> i32 {
                Marker().combine{ b = 2, a = 9 }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			7
		);
	}

	/// A method may return an aggregate, which is then an ordinary value.
	#[test]
	fn a_method_can_return_an_aggregate() {
		let source = r#"
            struct Point(x: i32, y: i32);
            impl Point {
                func swap(self: Self) -> Point {
                    Point(self.y, self.x)
                }
            }
            func run() -> i32 { Point(1, 2).swap().x }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			2
		);
	}

	/// A concrete trait impl's own method is directly callable, not just
	/// through its operator.
	#[test]
	fn a_trait_impl_method_is_a_direct_call() {
		let source = r#"
            struct P(value: i32);
            impl P: Add {
                func add(self: Self, rhs: Self) -> P {
                    P(self.value + rhs.value)
                }
            }
            func run() -> i32 { P(2).add(P(3)).value }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			5
		);
	}

	/// A core inherent method whose body calls an intrinsic works too.
	#[test]
	fn a_core_method_reaches_its_intrinsic_body() {
		let source = r#"
            func run(x: f32) -> f32 { x.abs() }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<f32, f32>(&mut store, "run")
				.unwrap()
				.call(&mut store, -3.5)
				.unwrap(),
			3.5
		);
	}

	/// An enum's inherent method reads its receiver by value.
	#[test]
	fn an_enum_method_call_compares_its_receiver() {
		let source = r#"
            func run() -> Bool { Ordering::Less.is_lt() }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		assert_eq!(
			instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap()
				.call(&mut store, ())
				.unwrap(),
			1
		);
	}

	/// `==` on a structurally equal type is the compiler's comparison, scalar
	/// by scalar: on a struct with an `Eq` impl, a tuple and `Char`, and
	/// through a generic `T: PartialEq` instantiated with an integer, an
	/// enum and an `Eq` struct, which nothing supplied before.
	#[test]
	fn structural_equality_compares_every_scalar() {
		let source = r#"
            enum Color(value: u8) { Red = 0, Green = 1 }
            struct P(x: i32, y: u64);
            impl P: Eq {}
            struct Pair<T>(a: T, b: T);
            impl<T: Eq> Pair<T>: Eq {}
            struct Unit();
            impl Unit: Eq {}
            func same<T: PartialEq>(a: T, b: T) -> Bool { a == b }
            func structs(x: i32) -> Bool { P(1, 2) == P(x, 2) && P(1, 2) != P(1, 3) }
            func tuples(x: i32) -> Bool { (x, x) == (1, 1) }
            func chars(x: Char) -> Bool { x == 'a' }
            func generic_int(x: i32) -> Bool { same(x, 7) }
            func generic_enum(x: i32) -> Bool {
                local c = if (x == 0) { Color::Red } else { Color::Green };
                same(c, Color::Green)
            }
            func generic_struct(x: u32) -> Bool { same(Pair(1, x), Pair(1, 2)) }
            func by_path(x: i32) -> Bool { <P as PartialEq>::eq(&P(x, 0), &P(4, 0)) }
            func units() -> Bool { Unit() == Unit() }
            export {
                structs as "structs", tuples as "tuples", chars as "chars",
                generic_int as "generic_int", generic_enum as "generic_enum",
                generic_struct as "generic_struct", by_path as "by_path",
                units as "units",
            }
        "#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let mut call = |name: &str, args: (i32, i32)| -> i32 {
				let func = instance.get_func(&mut store, name).unwrap();
				let ty = func.ty(&store);
				let params: Vec<_> = [args.0, args.1]
					.into_iter()
					.take(ty.params().len())
					.map(wasmtime::Val::I32)
					.collect();
				let mut results = [wasmtime::Val::I32(0)];
				func.call(&mut store, &params, &mut results).unwrap();
				results[0].unwrap_i32()
			};
			assert_eq!(call("structs", (1, 0)), 1);
			assert_eq!(call("structs", (2, 0)), 0);
			assert_eq!(call("tuples", (1, 0)), 1);
			assert_eq!(call("tuples", (2, 0)), 0);
			assert_eq!(call("chars", ('a' as i32, 0)), 1);
			assert_eq!(call("chars", ('b' as i32, 0)), 0);
			assert_eq!(call("generic_int", (7, 0)), 1);
			assert_eq!(call("generic_int", (8, 0)), 0);
			assert_eq!(call("generic_enum", (1, 0)), 1);
			assert_eq!(call("generic_enum", (0, 0)), 0);
			assert_eq!(call("generic_struct", (2, 0)), 1);
			assert_eq!(call("generic_struct", (3, 0)), 0);
			assert_eq!(call("by_path", (4, 0)), 1);
			assert_eq!(call("by_path", (5, 0)), 0);
			assert_eq!(call("units", (0, 0)), 1);
		}
	}

	/// A diverging receiver prevents the method from running.
	#[test]
	fn a_diverging_receiver_never_calls_the_method() {
		let source = r#"
            use core::trap as stop;
            struct Point(x: i32, y: i32);
            impl Point {
                func sum(self: Self) -> i32 { self.x + self.y }
            }
            func make() -> Point { stop() }
            func run() -> i32 { make().sum() }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert!(run.call(&mut store, ()).is_err());
	}

	// ── match ────────────────────────────────────────────────────────────
	/// A scalar match with a wildcard lowers to MIR `Switch`; the wildcard
	/// is the default arm, not a case.
	#[test]
	fn a_scalar_match_selects_the_first_matching_arm() {
		let source = r#"
            func run(x: i32) -> i32 {
                match (x) {
                    0 => { 10 },
                    1 => { 20 },
                    _ => { 30 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 0).unwrap(), 10);
		assert_eq!(run.call(&mut store, 1).unwrap(), 20);
		assert_eq!(run.call(&mut store, 2).unwrap(), 30);
	}

	/// Every arm's own value for a binding the arms change is live, not only
	/// the two its join's placeholder Phi names: a third arm's division
	/// (a trapping result) is stored at its exit, so it must be captured.
	#[test]
	fn a_third_arms_trapping_value_reaches_the_join() {
		let source = r#"
            func run(d: i32, w: i32) -> i32 {
                local mut x: i32 = 7;
                local mut y: i32 = 7;
                match (d) {
                    0 => x = x / w,
                    1 => y = y / w,
                    2 => x = x % w,
                    _ => {},
                }
                x * 10 + y
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (0, 2)).unwrap(), 37);
		assert_eq!(run.call(&mut store, (1, 2)).unwrap(), 73);
		assert_eq!(run.call(&mut store, (2, 4)).unwrap(), 37);
		assert_eq!(run.call(&mut store, (3, 2)).unwrap(), 77);
	}

	/// An arm body need not be a block; a bare expression is its value.
	#[test]
	fn a_match_arm_body_may_be_an_expression() {
		let source = r#"
            func run(x: i32) -> i32 {
                match (x) {
                    0 => 10,
                    1 => { local y: i32 = 20; y },
                    n => n + 1,
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 0).unwrap(), 10);
		assert_eq!(run.call(&mut store, 1).unwrap(), 20);
		assert_eq!(run.call(&mut store, 2).unwrap(), 3);
	}

	/// Untyped arms before a typed one all take its type, including the
	/// ones the typed arm did not meet directly.
	#[test]
	fn untyped_arms_before_a_typed_arm_lower_at_its_type() {
		let source = r#"
            func g() -> u8 { 5 }
            func run(x: u32) -> u8 {
                match (x) { 0 => 10, 1 => 11, 2 => 12, _ => g() }
            }
            func digit(c: Char) -> u8 {
                match (c) {
                    'a' | 'e' => 0,
                    ' ' => 1,
                    _ => if (c.is_ascii_digit()) { 2 } else { 3 },
                }
            }
            export { run as "run", digit as "digit" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<u32, i32>(&mut store, "run")
			.unwrap();
		for (x, expected) in [(0, 10), (1, 11), (2, 12), (3, 5)] {
			assert_eq!(run.call(&mut store, x).unwrap(), expected);
		}
		let digit = instance
			.get_typed_func::<u32, i32>(&mut store, "digit")
			.unwrap();
		for (c, expected) in [('e', 0), (' ', 1), ('7', 2), ('z', 3)] {
			assert_eq!(digit.call(&mut store, c as u32).unwrap(), expected);
		}
	}

	/// Every enum variant covered without `_` is exhaustive; there is no
	/// default body and reaching one would be unreachable.
	#[test]
	fn an_exhaustive_enum_match_has_no_default() {
		let source = r#"
            enum Color(value: u8) { Red = 0, Green, Blue }
            func run(c: Color) -> i32 {
                match (c) {
                    Color::Red => { 1 },
                    Color::Green => { 2 },
                    Color::Blue => { 3 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 0).unwrap(), 1);
		assert_eq!(run.call(&mut store, 1).unwrap(), 2);
		assert_eq!(run.call(&mut store, 2).unwrap(), 3);
	}

	/// `True` and `False` are constants of the bool enum.
	#[test]
	fn a_bool_match_compares_bool_constants() {
		let source = r#"
            func run(b: Bool) -> i32 {
                match (b) {
                    const True => { 1 },
                    const False => { 0 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 1).unwrap(), 1);
		assert_eq!(run.call(&mut store, 0).unwrap(), 0);
	}

	/// A binding wildcard needs the scrutinee after the selector was read,
	/// so it is spilled first. The bound enum is used again by a nested
	/// match.
	#[test]
	fn a_binding_default_receives_the_scrutinee() {
		let source = r#"
            enum Color(value: u8) { Red = 0, Green, Blue }
            func run(c: Color) -> i32 {
                match (c) {
                    Color::Red => { 1 },
                    other => {
                        match (other) {
                            Color::Green => { 2 },
                            Color::Blue => { 3 },
                            _ => { 4 },
                        }
                    },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 0).unwrap(), 1);
		assert_eq!(run.call(&mut store, 1).unwrap(), 2);
		assert_eq!(run.call(&mut store, 2).unwrap(), 3);
	}

	/// A tuple pattern projects its elements from the stored scrutinee and
	/// binds only on the matching arm.
	#[test]
	fn a_tuple_match_projects_and_binds() {
		let source = r#"
            func run(a: i32, b: i32) -> i32 {
                local pair = (a, b);
                match (pair) {
                    (0, y) => { y },
                    (x, _) => { x },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (0, 5)).unwrap(), 5);
		assert_eq!(run.call(&mut store, (3, 4)).unwrap(), 3);
	}

	/// A positional struct pattern uses the struct's fields as its flat
	/// product; the first arm tests a field, the second is irrefutable.
	#[test]
	fn a_struct_match_projects_and_binds() {
		let source = r#"
            struct Point(x: i32, y: i32);
            func run(a: i32, b: i32) -> i32 {
                local p = Point(a, b);
                match (p) {
                    Point(0, y) => { y },
                    Point(x, _) => { x },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (0, 5)).unwrap(), 5);
		assert_eq!(run.call(&mut store, (3, 4)).unwrap(), 3);
	}

	/// A named struct pattern has one child per field in declaration order,
	/// whatever the source wrote.
	#[test]
	fn a_named_struct_match_uses_declaration_order() {
		let source = r#"
            struct Point(x: i32, y: i32);
            func run(a: i32, b: i32) -> i32 {
                local p = Point{ x = a, y = b };
                match (p) {
                    Point{ x = 0, y } => { y },
                    Point{ x, .. } => { x },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (0, 5)).unwrap(), 5);
		assert_eq!(run.call(&mut store, (3, 4)).unwrap(), 3);
	}

	/// The alternatives of `|` bind the same local, so the binding selector
	/// must pick the alternative that actually matched.
	#[test]
	fn an_or_pattern_selects_the_matching_alternative_binding() {
		let source = r#"
            func run(a: i32, b: i32) -> i32 {
                local pair = (a, b);
                match (pair) {
                    (0, x) | (x, 1) => { x },
                    _ => { 99 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (0, 5)).unwrap(), 5);
		assert_eq!(run.call(&mut store, (3, 1)).unwrap(), 3);
		assert_eq!(run.call(&mut store, (3, 4)).unwrap(), 99);
	}

	/// A nested `|` inside a tuple contributes a disjunction to the arm
	/// condition without losing the structural tests around it.
	#[test]
	fn a_nested_or_pattern_is_a_condition() {
		let source = r#"
            func run(a: i32, b: i32) -> i32 {
                local pair = (a, b);
                match (pair) {
                    ((0 | 1), y) => { y },
                    _ => { 9 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (0, 5)).unwrap(), 5);
		assert_eq!(run.call(&mut store, (1, 6)).unwrap(), 6);
		assert_eq!(run.call(&mut store, (2, 7)).unwrap(), 9);
	}

	/// An aggregate-typed match result crosses the decision tree's joins.
	#[test]
	fn a_match_result_may_be_an_aggregate() {
		let source = r#"
            func run(a: i32) -> (i32, i32) {
                match (a) {
                    0 => { (1, 2) },
                    _ => { (3, 4) },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, (i32, i32)>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 0).unwrap(), (1, 2));
		assert_eq!(run.call(&mut store, 1).unwrap(), (3, 4));
	}

	/// A diverging scrutinee prevents every arm from running.
	#[test]
	fn a_diverging_scrutinee_never_matches() {
		let source = r#"
            func make() -> i32 { core::trap() }
            func run() -> i32 {
                match (make()) {
                    0 => { 1 },
                    _ => { 2 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.unwrap();
		assert!(run.call(&mut store, ()).is_err());
	}

	/// A diverging arm does not disturb the other arms' joins.
	#[test]
	fn a_diverging_arm_does_not_change_the_other_results() {
		let source = r#"
            func run(x: i32) -> i32 {
                match (x) {
                    0 => { core::trap() },
                    _ => { 7 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert!(run.call(&mut store, 0).is_err());
		assert_eq!(run.call(&mut store, 1).unwrap(), 7);
	}

	/// A duplicate scalar case is unreachable; the earlier arm wins even on
	/// the `br_table` path, where duplicate discriminants would otherwise
	/// map to the later body.
	#[test]
	fn a_duplicate_case_keeps_the_first_arm() {
		let source = r#"
            func run(x: i32) -> i32 {
                match (x) {
                    0 => { 1 },
                    0 => { 2 },
                    1 => { 3 },
                    _ => { 4 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 0).unwrap(), 1);
		assert_eq!(run.call(&mut store, 1).unwrap(), 3);
		assert_eq!(run.call(&mut store, 2).unwrap(), 4);
	}

	/// Enum variants with a signed narrow representation keep their
	/// negative discriminants through the constant query.
	#[test]
	fn an_enum_with_negative_discriminants_matches() {
		let source = r#"
            enum Sign(value: i8) { Neg = -1, Zero = 0, Pos = 1 }
            func run(s: Sign) -> i32 {
                match (s) {
                    Sign::Neg => { 1 },
                    Sign::Zero => { 2 },
                    Sign::Pos => { 3 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, -1).unwrap(), 1);
		assert_eq!(run.call(&mut store, 0).unwrap(), 2);
		assert_eq!(run.call(&mut store, 1).unwrap(), 3);
	}

	/// Narrow signed pattern bits are sign-extended before comparing with a
	/// runtime value.
	#[test]
	fn narrow_signed_patterns_compare_with_sign_extension() {
		let source = r#"
            func run(x: i8) -> i32 {
                match (x) {
                    -1 => { 1 },
                    0 => { 2 },
                    1 => { 3 },
                    _ => { 4 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, -1).unwrap(), 1);
		assert_eq!(run.call(&mut store, 0).unwrap(), 2);
		assert_eq!(run.call(&mut store, 1).unwrap(), 3);
		assert_eq!(run.call(&mut store, 5).unwrap(), 4);
	}

	/// A free constant is a scalar pattern; it needs `const` so the parser
	/// does not read the name as a binding.
	#[test]
	fn a_free_constant_is_a_scalar_pattern() {
		let source = r#"
            const ZERO: i32 = 0;
            func run(x: i32) -> i32 {
                match (x) {
                    const ZERO => { 1 },
                    _ => { 2 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 0).unwrap(), 1);
		assert_eq!(run.call(&mut store, 1).unwrap(), 2);
	}

	/// A char pattern compares the codepoint field of the `Char` struct.
	#[test]
	fn a_char_match_compares_codepoints() {
		let source = r#"
            func run(c: Char) -> i32 {
                match (c) {
                    'a' => { 1 },
                    'b' => { 2 },
                    _ => { 3 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 'a' as i32).unwrap(), 1);
		assert_eq!(run.call(&mut store, 'b' as i32).unwrap(), 2);
		assert_eq!(run.call(&mut store, 'z' as i32).unwrap(), 3);
	}

	/// A named `Char` constant is an aggregate value. Matching it calls the
	/// `PartialEq` impl that `Eq` requires, just like `==` does.
	#[test]
	fn a_named_char_constant_matches_through_eq() {
		let source = r#"
            const A: Char = 'a';
            const B: Char = 'b';
            func run(c: Char) -> i32 {
                match (c) {
                    const A => 1,
                    const B => 2,
                    _ => 3,
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 'a' as i32).unwrap(), 1);
		assert_eq!(run.call(&mut store, 'b' as i32).unwrap(), 2);
		assert_eq!(run.call(&mut store, 'z' as i32).unwrap(), 3);
	}

	/// A struct constant pattern compares the subject's structure with the
	/// constant's, field by field: an `Eq` type's equality is its fields'.
	#[test]
	fn a_struct_constant_pattern_compares_its_fields() {
		let source = r#"
            struct P(x: i32, y: u64);
            impl P: Eq {}
            const TEN: P = P(10, 1);
            func run(x: i32) -> i32 {
                match (P(x, 1)) {
                    const TEN => 1,
                    _ => 2,
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 10).unwrap(), 1);
		assert_eq!(run.call(&mut store, 20).unwrap(), 2);
	}

	/// A multi-scalar aggregate constant is materialized flat and passed to
	/// the equality method as one aggregate argument.
	#[test]
	fn a_multi_field_aggregate_constant_matches_through_eq() {
		let source = r#"
            struct Pair(a: i32, b: i32);
            impl Pair: Eq {}
            const ORIGIN: Pair = Pair(0, 0);
            func run(p: Pair) -> i32 {
                match (p) {
                    const ORIGIN => 1,
                    _ => 2,
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (0, 0)).unwrap(), 1);
		assert_eq!(run.call(&mut store, (0, 1)).unwrap(), 2);
	}

	/// An aggregate constant nested in a structural pattern compares the
	/// projected field through its own equality.
	#[test]
	fn a_nested_aggregate_constant_compares_its_projection() {
		let source = r#"
            struct Wrapper(value: Char);
            const A: Char = 'a';
            func run(c: Char) -> i32 {
                local w = Wrapper(c);
                match (w) {
                    Wrapper(const A) => 1,
                    Wrapper(_) => 2,
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 'a' as i32).unwrap(), 1);
		assert_eq!(run.call(&mut store, 'b' as i32).unwrap(), 2);
	}

	/// A char pattern nested in a struct projects through the field to the
	/// codepoint.
	#[test]
	fn a_nested_char_pattern_projects_to_the_codepoint() {
		let source = r#"
            struct Wrapper(value: Char);
            func run(c: Char) -> i32 {
                local w = Wrapper(c);
                match (w) {
                    Wrapper('a') => { 1 },
                    Wrapper(_) => { 2 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 'a' as i32).unwrap(), 1);
		assert_eq!(run.call(&mut store, 'b' as i32).unwrap(), 2);
	}

	/// A character literal materializes the one-scalar `Char` aggregate.
	#[test]
	fn a_char_literal_materializes_its_codepoint() {
		let source = r#"
            func run() -> Char { 'a' }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 'a' as i32);
	}

	/// A `()` scrutinee has no slots; the match still evaluates it and runs
	/// its irrefutable arm.
	#[test]
	fn a_unit_scrutinee_matches_its_arm() {
		let source = r#"
            func run() -> i32 {
                match () {
                    _ => { 5 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 5);
	}

	/// A character literal coerces to an integer its codepoint fits.
	#[test]
	fn a_character_literal_can_coerce_to_an_integer() {
		let source = r#"
            func wide() -> u32 { 'a' }
            func narrow() -> i8 { 'b' }
            export { wide as "wide", narrow as "narrow" }
        "#;
		let (mut store, instance) = instantiate(source);
		let wide = instance
			.get_typed_func::<(), i32>(&mut store, "wide")
			.unwrap();
		assert_eq!(wide.call(&mut store, ()).unwrap(), 'a' as i32);
		let narrow = instance
			.get_typed_func::<(), i32>(&mut store, "narrow")
			.unwrap();
		assert_eq!(narrow.call(&mut store, ()).unwrap(), 'b' as i32);
	}

	/// A zero-sized struct pattern is irrefutable and binds nothing.
	#[test]
	fn a_zero_sized_struct_pattern_is_irrefutable() {
		let source = r#"
            struct Marker();
            func run() -> i32 {
                local m = Marker();
                match (m) {
                    Marker() => { 7 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 7);
	}

	/// A non-local aggregate scrutinee is evaluated once into a temporary
	/// before any field test reads it.
	#[test]
	fn a_non_local_aggregate_scrutinee_is_spilled_once() {
		let source = r#"
            struct Point(x: i32, y: i32);
            func make(a: i32, b: i32) -> Point { Point(a, b) }
            func run(a: i32, b: i32) -> i32 {
                match (make(a, b)) {
                    Point(0, y) => { y },
                    Point(x, _) => { x },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (0, 5)).unwrap(), 5);
		assert_eq!(run.call(&mut store, (3, 4)).unwrap(), 3);
	}

	/// A one-field named struct pattern matches its field's own type, not a
	/// tuple of one.
	#[test]
	fn a_one_field_named_struct_match_projects_the_field() {
		let source = r#"
            struct Wrapper(value: i32);
            func run(a: i32) -> i32 {
                local w = Wrapper{ value = a };
                match (w) {
                    Wrapper{ value = 0 } => { 1 },
                    Wrapper{ value } => { value },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 0).unwrap(), 1);
		assert_eq!(run.call(&mut store, 7).unwrap(), 7);
	}

	/// A one-field aggregate field is retyped as that field's aggregate,
	/// preserving the scalar layout.
	#[test]
	fn a_one_field_aggregate_match_projects_nested_fields() {
		let source = r#"
            struct Pair(a: i32, b: i32);
            struct Holder(pair: Pair);
            func run(a: i32, b: i32) -> i32 {
                local h = Holder{ pair = Pair(a, b) };
                match (h) {
                    Holder{ pair = Pair(0, y) } => { y },
                    Holder{ pair } => { pair.a },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (0, 5)).unwrap(), 5);
		assert_eq!(run.call(&mut store, (3, 4)).unwrap(), 3);
	}

	/// Nested struct patterns project through both levels and bind a field
	/// from the inner struct.
	#[test]
	fn a_nested_struct_match_projects_through_both_levels() {
		let source = r#"
            struct Point(x: i32, y: i32);
            struct Segment(a: Point, b: Point);
            func run(a: i32, b: i32, c: i32, d: i32) -> i32 {
                local s = Segment(Point(a, b), Point(c, d));
                match (s) {
                    Segment(Point(0, y), Point(_, z)) => { y + z },
                    Segment(Point(x, _), _) => { x },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(i32, i32, i32, i32), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (0, 5, 6, 7)).unwrap(), 12);
		assert_eq!(run.call(&mut store, (3, 4, 5, 6)).unwrap(), 3);
	}

	/// Binding a whole aggregate keeps all of its flat slots, so field reads
	/// still find their values.
	#[test]
	fn a_pattern_can_bind_a_whole_aggregate() {
		let source = r#"
            struct Pair(a: i32, b: i32);
            func run(a: i32, b: i32) -> i32 {
                local pair = Pair(a, b);
                match (pair) {
                    whole => { whole.a + whole.b },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, (3, 4)).unwrap(), 7);
	}

	/// `i16` patterns also sign-extend into the canonical scalar.
	#[test]
	fn a_narrow_signed_switch_uses_the_selector_width() {
		let source = r#"
            func run(x: i16) -> i32 {
                match (x) {
                    -2 => { 1 },
                    -1 => { 2 },
                    0 => { 3 },
                    _ => { 4 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, -2).unwrap(), 1);
		assert_eq!(run.call(&mut store, -1).unwrap(), 2);
		assert_eq!(run.call(&mut store, 0).unwrap(), 3);
		assert_eq!(run.call(&mut store, 5).unwrap(), 4);
	}

	/// Unsigned narrow pattern bits are not sign-extended.
	#[test]
	fn an_unsigned_narrow_pattern_keeps_its_value() {
		let source = r#"
            func run(x: u8) -> i32 {
                match (x) {
                    255 => { 1 },
                    0 => { 2 },
                    1 => { 3 },
                    _ => { 4 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 255).unwrap(), 1);
		assert_eq!(run.call(&mut store, 0).unwrap(), 2);
		assert_eq!(run.call(&mut store, 1).unwrap(), 3);
		assert_eq!(run.call(&mut store, 7).unwrap(), 4);
	}

	/// An `i64` selector uses the compare chain but keeps all 64 bits.
	#[test]
	fn a_64_bit_selector_keeps_its_width() {
		let source = r#"
            func run(x: i64) -> i32 {
                match (x) {
                    -1 => { 1 },
                    0 => { 2 },
                    _ => { 3 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i64, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, -1).unwrap(), 1);
		assert_eq!(run.call(&mut store, 0).unwrap(), 2);
		assert_eq!(run.call(&mut store, 1 << 40).unwrap(), 3);
	}

	/// A float constant pattern has no total equality, so it is rejected by
	/// checking before lowering.
	#[test]
	fn a_float_constant_pattern_is_rejected_by_the_eq_bound() {
		let source = r#"
            const ZERO: f64 = 0.0;
            func run(x: f64) -> i32 {
                match (x) {
                    const ZERO => { 1 },
                    _ => { 2 },
                }
            }
            export { run as "run" }
        "#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mut sema = crate::tir::check(&graph, &mut strings);
		let mir = crate::tir::lower(&mut sema, &strings).ok();
		let diagnostics = sema.diagnostics();
		assert!(mir.is_none(), "a float constant pattern has no equality");
		assert!(
			diagnostics.iter().any(|d| {
				d.message.contains("`f64: Eq` is not satisfied")
					&& d.code.as_deref()
						== Some(DiagnosticCode::TraitBoundViolation.code())
			}),
			"expected an Eq trait-bound diagnostic, got {diagnostics:#?}"
		);
	}

	/// A float can still be bound; only equality tests are rejected.
	#[test]
	fn a_float_can_be_bound_in_a_match() {
		let source = r#"
            func run(x: f64) -> f64 {
                match (x) {
                    whole => { whole + 1.0 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<f64, f64>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 1.5).unwrap(), 2.5);
	}

	/// A structural match can be exhaustive without an irrefutable arm; the
	/// final `Unreachable` base is never actually reached.
	#[test]
	fn a_tree_match_can_be_exhaustive_without_a_wildcard() {
		let source = r#"
            struct Wrapper(value: Bool);
            func run(value: Bool) -> i32 {
                local w = Wrapper(value);
                match (w) {
                    Wrapper(const True) => { 1 },
                    Wrapper(const False) => { 2 },
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 1).unwrap(), 1);
		assert_eq!(run.call(&mut store, 0).unwrap(), 2);
	}

	/// A `break` inside an arm leaves the enclosing loop, not the match.
	#[test]
	fn a_break_in_a_match_arm_leaves_the_loop() {
		let source = r#"
            func run(n: i32) -> i32 {
                local mut i: i32 = 0;
                loop {
                    match (i) {
                        3 => { break 7 },
                        _ => { i = i + 1 },
                    }
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 0).unwrap(), 7);
	}

	// ── loop state ───────────────────────────────────────────────────────

	/// Lowered MIR for `source`, which must check.
	fn lowered(source: &str) -> (mir::MIR, crate::ast::StringInterner) {
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mut sema = crate::tir::check(&graph, &mut strings);
		let mir = crate::tir::lower(&mut sema, &strings);
		let messages: Vec<_> = sema
			.diagnostics()
			.iter()
			.map(|d| d.message.clone())
			.collect();
		(
			mir.unwrap_or_else(|()| panic!("must lower: {messages:?}")),
			strings,
		)
	}

	/// `export`ed `name: fn(u32) -> u32` of `source`, run on each input,
	/// both as `wx build` emits it and linearized directly from lowering,
	/// where a loop's state is its Wasm parameters.
	fn assert_runs(source: &str, name: &str, cases: &[(u32, u32)]) {
		let (direct, strings) = lowered(source);
		let direct =
			crate::codegen::Builder::build_linearized(&direct, &strings)
				.expect("lowered MIR must encode")
				.encode();
		let (mut built, strings) = lowered(source);
		let built = crate::backend::emit(
			&mut built,
			&strings,
			Some(opt::inline::Policy::DEFAULT),
		)
		.expect("lowered MIR must encode")
		.encode();
		for bytes in [direct, built] {
			let engine = engine();
			let module = wasmtime::Module::new(&engine, &bytes)
				.expect("lowered MIR must be valid Wasm");
			let mut store = wasmtime::Store::new(&engine, ());
			let instance =
				wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
			let function = instance
				.get_typed_func::<u32, u32>(&mut store, name)
				.unwrap();
			for &(input, output) in cases {
				assert_eq!(function.call(&mut store, input).unwrap(), output);
			}
		}
	}

	/// A loop's parameters are the locals each iteration sets them into,
	/// which its `Loop` names.
	#[test]
	fn a_loop_state_is_the_loops_parameters() {
		let source = r#"
            func count(n: u32) -> u32 {
                loop (i: u32 = 0) {
                    if (i == n) { break i * 2 };
                    i + 1
                }
            }
            export { count as "count" }
        "#;
		let (mir, _) = lowered(source);
		let code = mir.code(mir::FunctionId::new(0));
		assert_eq!(code.locals.len(), 2, "`n`, then `i`");
		let (signature, params) = (0..code.body.len() as u32)
			.find_map(|at| match code.body.kind(mir::ExprId::new(at)) {
				mir::ExprKind::Loop {
					signature, params, ..
				} => Some((signature, params)),
				_ => None,
			})
			.unwrap();
		assert_eq!(mir.signatures.params(signature), [mir::ValueType::I32]);
		assert_eq!(params, mir::LocalIndex::new(1));
		assert_runs(source, "count", &[(0, 0), (5, 10)]);
	}

	#[test]
	fn a_named_state_sums_and_a_continue_skips() {
		let source = r#"
            func sum(n: u32) -> u32 {
                loop (i: u32 = 0, total: u32 = 0) {
                    if (i == n) { break total };
                    if (i == 2) { continue { total, i = i + 1 } };
                    continue { i = i + 1, total = total + i }
                }
            }
            export { sum as "sum" }
        "#;
		// 0 + 1 + 3 + 4, skipping 2.
		assert_runs(source, "sum", &[(0, 0), (2, 1), (5, 8)]);
	}

	/// The next state is computed whole before the loop restarts with it.
	#[test]
	fn a_next_state_is_given_at_once() {
		let source = r#"
            func fib(n: u32) -> u32 {
                loop (a: u32 = 0, b: u32 = 1, k = n) {
                    if (k == 0) { break a };
                    (b, a + b, k - 1)
                }
            }
            export { fib as "fib" }
        "#;
		assert_runs(source, "fib", &[(0, 0), (1, 1), (2, 1), (10, 55)]);
	}

	/// A `mut` parameter is a local set from the Wasm parameters, assigned
	/// within the iteration and handed on.
	#[test]
	fn a_mut_parameter_is_assigned_within_an_iteration() {
		let source = r#"
            func steps(n: u32) -> u32 {
                loop (mut at: u32 = 0, taken: u32 = 0) {
                    if (at >= n) { break taken };
                    at += 1;
                    if (at % 3 == 0) { at += 1 };
                    continue { at, taken = taken + 1 }
                }
            }
            export { steps as "steps" }
        "#;
		assert_runs(source, "steps", &[(0, 0), (2, 2), (7, 5)]);
	}

	/// A labelled `continue` restarts the loop it names with that loop's
	/// state, and the inner loop's header runs again on each outer iteration.
	#[test]
	fn nested_loops_restart_with_their_own_state() {
		let source = r#"
            func cells(n: u32) -> u32 {
                loop :rows (row: u32 = 0, seen: u32 = 0) {
                    if (row == n) { break seen };
                    loop (col: u32 = 0, here: u32 = seen) {
                        if (col == row) { continue :rows (row + 1, here) };
                        (col + 1, here + 1)
                    }
                }
            }
            export { cells as "cells" }
        "#;
		// 0 + 1 + .. + (n - 1) cells under the diagonal.
		assert_runs(source, "cells", &[(0, 0), (1, 0), (4, 6)]);
	}

	/// A parameter of a struct type is several Wasm parameters; its fields
	/// read them.
	#[test]
	fn a_struct_parameter_is_read_by_its_fields() {
		let source = r#"
            struct Range(start: u32, end: u32);
            func width(n: u32) -> u32 {
                loop (r: Range = Range(0, n), steps: u32 = 0) {
                    if (r.start == r.end) { break steps };
                    (Range(r.start + 1, r.end), steps + 1)
                }
            }
            export { width as "width" }
        "#;
		assert_runs(source, "width", &[(0, 0), (3, 3)]);
	}

	// ── short-circuiting ─────────────────────────────────────────────────

	/// A false left operand decides `&&`, so a right one that would trap is
	/// never evaluated.
	#[test]
	fn and_skips_a_right_operand_it_does_not_need() {
		let source = r#"
            use core::trap as stop;
            func run(a: i32) -> Bool { (a != a) && stop() }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, 7).unwrap(), 0);
	}

	/// A true left operand leaves `&&` to the right one, trap included.
	#[test]
	fn and_evaluates_a_right_operand_it_needs() {
		let source = r#"
            use core::trap as stop;
            func run(a: i32) -> Bool { (a == a) && stop() }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert!(run.call(&mut store, 7).is_err());
	}

	/// A true left operand decides `||`, so a right one that would trap is
	/// never evaluated.
	#[test]
	fn or_skips_a_right_operand_it_does_not_need() {
		let source = r#"
            use core::trap as stop;
            func run(a: i32) -> Bool { (a == a) || stop() }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, 7).unwrap(), 1);
	}

	/// A false left operand leaves `||` to the right one, trap included.
	#[test]
	fn or_evaluates_a_right_operand_it_needs() {
		let source = r#"
            use core::trap as stop;
            func run(a: i32) -> Bool { (a != a) || stop() }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert!(run.call(&mut store, 7).is_err());
	}

	/// Chains short-circuit left to right: one deciding operand stops the
	/// rest of the chain.
	#[test]
	fn logical_chains_stop_at_the_deciding_operand() {
		let source = r#"
            use core::trap as stop;
            func and_chain(a: i32, b: i32) -> Bool {
                (a != a) && (b == b) && stop()
            }
            func or_chain(a: i32, b: i32) -> Bool {
                (a == a) || (b != b) || stop()
            }
            export { and_chain as "and_chain", or_chain as "or_chain" }
        "#;
		let (mut store, instance) = instantiate(source);
		let and_chain = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "and_chain")
			.expect("`and_chain` must be exported");
		assert_eq!(and_chain.call(&mut store, (0, 0)).unwrap(), 0);
		let or_chain = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "or_chain")
			.expect("`or_chain` must be exported");
		assert_eq!(or_chain.call(&mut store, (0, 0)).unwrap(), 1);
	}

	/// Constants short-circuit too, so `False && trap()` does not trap.
	#[test]
	fn constant_operands_short_circuit() {
		let source = r#"
            use core::trap as stop;
            func and_false() -> Bool { False && stop() }
            func and_true() -> Bool { True && True }
            func or_true() -> Bool { True || stop() }
            func or_false() -> Bool { False || False }
            export {
                and_false as "and_false", and_true as "and_true",
                or_true as "or_true", or_false as "or_false",
            }
        "#;
		let (mut store, instance) = instantiate(source);
		for (name, expected) in [
			("and_false", 0),
			("and_true", 1),
			("or_true", 1),
			("or_false", 0),
		] {
			let run = instance
				.get_typed_func::<(), i32>(&mut store, name)
				.unwrap_or_else(|_| panic!("`{name}` must be exported"));
			assert_eq!(run.call(&mut store, ()).unwrap(), expected, "{name}");
		}
	}

	/// A diverging left operand prevents either logical operator from
	/// evaluating its right one.
	#[test]
	fn a_diverging_left_operand_stops_both_operators() {
		let source = r#"
            use core::trap as stop;
            func and(a: i32) -> Bool { stop() && (a == a) }
            func or(a: i32) -> Bool { stop() || (a == a) }
            export { and as "and", or as "or" }
        "#;
		let (mut store, instance) = instantiate(source);
		for name in ["and", "or"] {
			let run = instance
				.get_typed_func::<i32, i32>(&mut store, name)
				.unwrap_or_else(|_| panic!("`{name}` must be exported"));
			assert!(run.call(&mut store, 7).is_err(), "{name}");
		}
	}

	/// A short-circuit result is an ordinary `Bool` condition.
	#[test]
	fn a_short_circuit_drives_an_if() {
		let source = r#"
            func run(a: i32, b: i32) -> i32 {
                if (a == a && b != b) { 1 } else { 2 }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, (0, 0)).unwrap(), 2);
	}

	// ── if / else ─────────────────────────────────────────────────────────

	/// Both branches are reachable and the chosen one supplies the value.
	#[test]
	fn an_if_chooses_its_branch_value() {
		let source = r#"
            func run(c: Bool) -> i32 { if (c) { 1 } else { 2 } }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, 1).unwrap(), 1);
		assert_eq!(run.call(&mut store, 0).unwrap(), 2);
	}

	/// An `if` without an `else` is a `()` expression whose branch may
	/// still update locals.
	#[test]
	fn an_if_without_else_is_a_unit_statement() {
		let source = r#"
            func run(c: Bool) -> i32 {
                local mut x: i32 = 0;
                if (c) { x = 1; }
                x
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, 1).unwrap(), 1);
		assert_eq!(run.call(&mut store, 0).unwrap(), 0);
	}

	/// An if result is an ordinary value: it initializes a local like any
	/// other expression.
	#[test]
	fn an_if_result_initializes_a_local() {
		let source = r#"
            func run(c: Bool) -> i32 {
                local x: i32 = if (c) { 3 } else { 4 };
                x + 1
            }
			export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, 1).unwrap(), 4);
		assert_eq!(run.call(&mut store, 0).unwrap(), 5);
	}

	/// A chain of `else if` nests `if`s in the else position; MIR requires
	/// every branch to be a block, so the nested `if` is wrapped.
	#[test]
	fn an_else_if_chain_selects_the_first_matching_branch() {
		let source = r#"
            func grade(n: i32) -> i32 {
                if (n < 0) { 0 }
                else if (n < 10) { 1 }
                else if (n < 100) { 2 }
                else { 3 }
            }
            export { grade as "grade" }
        "#;
		let (mut store, instance) = instantiate(source);
		let grade = instance
			.get_typed_func::<i32, i32>(&mut store, "grade")
			.expect("`grade` must be exported");
		for (n, expected) in [(-1, 0), (5, 1), (50, 2), (500, 3)] {
			assert_eq!(grade.call(&mut store, n).unwrap(), expected, "n = {n}");
		}
	}

	/// A branch may leave the function; the `if` itself is then only a
	/// unit statement and the code after it still runs on the other path.
	#[test]
	fn a_return_in_a_branch_leaves_the_rest_of_the_body() {
		let source = r#"
            func run(c: Bool) -> i32 {
                if (c) { return 1; }
                2
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, 1).unwrap(), 1);
		assert_eq!(run.call(&mut store, 0).unwrap(), 2);
	}

	/// A diverging branch contributes nothing: the other branch supplies
	/// the result, and taking the diverging one traps.
	#[test]
	fn a_diverging_branch_contributes_no_value() {
		let source = r#"
            use core::trap as stop;
            func then(c: Bool) -> i32 { if (c) { stop() } else { 2 } }
            func otherwise(c: Bool) -> i32 { if (c) { 1 } else { stop() } }
            export { then as "then", otherwise as "otherwise" }
        "#;
		let (mut store, instance) = instantiate(source);
		let then = instance
			.get_typed_func::<i32, i32>(&mut store, "then")
			.expect("`then` must be exported");
		assert!(then.call(&mut store, 1).is_err());
		assert_eq!(then.call(&mut store, 0).unwrap(), 2);
		let otherwise = instance
			.get_typed_func::<i32, i32>(&mut store, "otherwise")
			.expect("`otherwise` must be exported");
		assert_eq!(otherwise.call(&mut store, 1).unwrap(), 1);
		assert!(otherwise.call(&mut store, 0).is_err());
	}

	/// A diverging condition never enters either branch.
	#[test]
	fn a_diverging_if_condition_never_enters_a_branch() {
		let source = r#"
            use core::trap as stop;
            func run(c: Bool) -> i32 { if (stop()) { 1 } else { 2 } }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert!(run.call(&mut store, 1).is_err());
		assert!(run.call(&mut store, 0).is_err());
	}

	/// An `if` without `else` whose branch diverges still has unit type on
	/// the fallthrough path.
	#[test]
	fn an_if_without_else_may_take_a_diverging_branch() {
		let source = r#"
            use core::trap as stop;
            func run(c: Bool) { if (c) { stop() } }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, ()>(&mut store, "run")
			.expect("`run` must be exported");
		assert!(run.call(&mut store, 1).is_err());
		run.call(&mut store, 0).unwrap();
	}

	/// A break inside an `if` branch targets the enclosing loop.
	#[test]
	fn a_break_in_an_if_branch_leaves_the_loop() {
		let source = r#"
            func run(c: Bool) -> i32 {
                loop {
                    if (c) { break 1; } else { break 2; }
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, 1).unwrap(), 1);
		assert_eq!(run.call(&mut store, 0).unwrap(), 2);
	}

	/// Multi-scalar branch values cross the if join like scalars do.
	#[test]
	fn an_aggregate_if_value_crosses_the_join() {
		let source = r#"
            func run(c: Bool) -> (i32, i32) {
                if (c) { (1, 2) } else { (3, 4) }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, (i32, i32)>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, 1).unwrap(), (1, 2));
		assert_eq!(run.call(&mut store, 0).unwrap(), (3, 4));
	}

	/// Empty branches are unit-valued and have nothing to merge.
	#[test]
	fn empty_if_branches_are_unit() {
		let source = r#"
            func run(c: Bool) { if (c) {} else {} }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		instance
			.get_typed_func::<i32, ()>(&mut store, "run")
			.expect("`run` must be exported")
			.call(&mut store, 1)
			.unwrap();
	}

	/// Both branches diverging makes the whole `if` diverge.
	#[test]
	fn an_if_whose_branches_both_diverge_is_never() {
		let source = r#"
            use core::trap as stop;
            func run(c: Bool) -> ! {
                if (c) { stop() } else { stop() }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, ()>(&mut store, "run")
			.expect("`run` must be exported");
		assert!(run.call(&mut store, 1).is_err());
		assert!(run.call(&mut store, 0).is_err());
	}

	/// A diverging branch of an aggregate-valued `if` contributes no slots;
	/// the other branch still supplies the whole aggregate.
	#[test]
	fn a_diverging_branch_leaves_an_aggregate_value_intact() {
		let source = r#"
            use core::trap as stop;
            func run(c: Bool) -> (i32, i32) {
                if (c) { (1, 2) } else { stop() }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, (i32, i32)>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, 1).unwrap(), (1, 2));
		assert!(run.call(&mut store, 0).is_err());
	}

	/// `continue` in an `if` branch restarts the enclosing loop; the other
	/// branch reaches the loop's break. Only the terminating input is run.
	#[test]
	fn a_continue_in_an_if_branch_restarts_the_loop() {
		let source = r#"
            func run(c: Bool) -> i32 {
                loop {
                    if (c) { continue; }
                    break 1;
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, 0).unwrap(), 1);
	}

	/// A break inside an `if` branch can leave an enclosing labelled block,
	/// with the block's fallthrough as the other exit.
	#[test]
	fn a_break_in_an_if_branch_leaves_a_labelled_block() {
		let source = r#"
            func run(c: Bool) -> i32 {
                block :done {
                    if (c) { break :done 3; }
                    4
                }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, 1).unwrap(), 3);
		assert_eq!(run.call(&mut store, 0).unwrap(), 4);
	}

	/// A nested `else if` may itself diverge on one branch.
	#[test]
	fn a_diverging_else_if_branch_still_joins_the_chain() {
		let source = r#"
            use core::trap as stop;
            func run(a: Bool, b: Bool) -> i32 {
                if (a) { 1 } else if (b) { stop() } else { 2 }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, (1, 0)).unwrap(), 1);
		assert!(run.call(&mut store, (0, 1)).is_err());
		assert_eq!(run.call(&mut store, (0, 0)).unwrap(), 2);
	}

	/// Aggregates travel through a wrapped `else if` branch like through a
	/// plain block branch.
	#[test]
	fn an_else_if_chain_joins_aggregate_values() {
		let source = r#"
            func run(a: Bool, b: Bool) -> (i32, i32) {
                if (a) { (1, 2) } else if (b) { (3, 4) } else { (5, 6) }
            }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(i32, i32), (i32, i32)>(&mut store, "run")
			.expect("`run` must be exported");
		assert_eq!(run.call(&mut store, (1, 0)).unwrap(), (1, 2));
		assert_eq!(run.call(&mut store, (0, 1)).unwrap(), (3, 4));
		assert_eq!(run.call(&mut store, (0, 0)).unwrap(), (5, 6));
	}

	/// A loop whose only exit is `continue` never returns; the module must
	/// still be valid Wasm. Instantiating does not run it.
	#[test]
	fn an_endless_loop_with_continue_encodes() {
		let source = r#"
            func run() -> ! { loop { continue; } }
            export { run as "run" }
        "#;
		let _ = instantiate(source);
	}

	/// A break whose value diverges never leaves the loop: the value traps
	/// first.
	#[test]
	fn a_diverging_break_value_never_breaks() {
		let source = r#"
            use core::trap as stop;
            func run() -> i32 { loop { break stop(); } }
            export { run as "run" }
        "#;
		let (mut store, instance) = instantiate(source);
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.expect("`run` must be exported");
		assert!(run.call(&mut store, ()).is_err());
	}

	/// `continue` restarts the loop its label names, not the innermost loop.
	/// It always diverges, so this loop has no reachable break: the test
	/// builds the module and checks the resolved target rather than running
	/// it.
	#[test]
	fn continue_targets_the_loop_its_label_names() {
		let source = r#"
            func run() -> ! {
                loop :outer {
                    loop {
                        continue :outer;
                    }
                }
            }
            export { run as "run" }
        "#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("`continue` must lower");
		let function = mir.code(mir::FunctionId::new(0));
		let body = &function.body;
		let only = |list: mir::ExprList| -> mir::ExprId { body.list(list)[0] };
		let mut at = function.root;
		if let mir::ExprKind::Sequence { statements } = body.kind(at) {
			at = only(statements);
		}
		let mir::ExprKind::Loop {
			label: outer,
			body: outer_body,
			..
		} = body.kind(at)
		else {
			panic!("the body must contain the outer loop")
		};
		let mir::ExprKind::Sequence { statements } = body.kind(outer_body)
		else {
			panic!("a loop's body is a sequence")
		};
		let mir::ExprKind::Loop {
			label: inner,
			body: inner_body,
			..
		} = body.kind(only(statements))
		else {
			panic!("the outer loop must contain the inner loop")
		};
		let mir::ExprKind::Sequence { statements } = body.kind(inner_body)
		else {
			panic!("a loop's body is a sequence")
		};
		let mir::ExprKind::Continue { label, .. } = body.kind(only(statements))
		else {
			panic!("the inner loop must contain the continue")
		};

		assert_ne!(outer, inner, "each loop needs its own scope");
		assert_eq!(
			label, outer,
			"`continue :outer` must restart the outer loop"
		);
	}

	#[test]
	fn edge_wrapped_constants_agree_with_runtime_arithmetic() {
		let source = r#"
		func folded() -> (Bool, Bool, Bool, Bool) {
			((2147483647: i32) + 1 == (-2147483647 - 1),
			 (4294967295: u32) + 1 == 0,
			 (2147483647: i32) * 2 == -2,
			 (0: u32) - 1 == 4294967295)
		}
		func runtime(a: i32, b: u32) -> (Bool, Bool, Bool, Bool) {
			(a + 1 == (-2147483647 - 1), b + 1 == 0,
			 a * 2 == -2, (0: u32) - (1: u32) == b)
		}
		export { folded, runtime }
	"#;
		let mut results = Vec::new();
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let runtime = instance
				.get_typed_func::<(i32, u32), (i32, i32, i32, i32)>(
					&mut store, "runtime",
				)
				.unwrap();
			assert_eq!(
				runtime.call(&mut store, (i32::MAX, u32::MAX)).unwrap(),
				(1, 1, 1, 1)
			);
			let folded = instance
				.get_typed_func::<(), (i32, i32, i32, i32)>(
					&mut store, "folded",
				)
				.unwrap();
			results.push(folded.call(&mut store, ()).unwrap());
		}
		assert_eq!(results, vec![(1, 1, 1, 1); 2]);
	}
	#[test]
	fn edge_integer_intrinsics_match_host_reference() {
		let source = r#"
		func signed(a: i32, b: i32) -> (i32, i32, i32, i32, i32, i32) {
			(a + b, a - b, a * b, a << b, a >> b, a % b)
		}
		func unsigned(a: u64, b: u64) -> (u64, u64, u64, u64, u64, u64) {
			(a + b, a - b, a * b, a << b, a >> b, a % b)
		}
		export { signed, unsigned }
	"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let signed = instance
				.get_typed_func::<(i32, i32), (i32, i32, i32, i32, i32, i32)>(
					&mut store, "signed",
				)
				.unwrap();
			let unsigned = instance
				.get_typed_func::<(u64, u64), (u64, u64, u64, u64, u64, u64)>(
					&mut store, "unsigned",
				)
				.unwrap();
			let mut seed = 0x1234_5678_9abc_def0_u64;
			for _ in 0..1024 {
				seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
				let a = seed;
				seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
				let b = seed | 1;
				let (x, y) = (a as i32, b as i32);
				assert_eq!(
					signed.call(&mut store, (x, y)).unwrap(),
					(
						x.wrapping_add(y),
						x.wrapping_sub(y),
						x.wrapping_mul(y),
						x.wrapping_shl(y as u32),
						x.wrapping_shr(y as u32),
						x.wrapping_rem(y)
					)
				);
				assert_eq!(
					unsigned.call(&mut store, (a, b)).unwrap(),
					(
						a.wrapping_add(b),
						a.wrapping_sub(b),
						a.wrapping_mul(b),
						a.wrapping_shl(b as u32),
						a.wrapping_shr(b as u32),
						a % b
					)
				);
			}
		}
	}

	#[test]
	fn edge_float_special_values_preserve_ieee_behavior() {
		let source = r#"
		func run(x: f64) -> (f64, f64, f64, Bool, Bool) {
			(x + 0.0, x * 0.0, x / x, x == x, x != x)
		}
		func bits(x: f64) -> i64 { core::intrinsics::i64_reinterpret_f64(-x) }
		export { run, bits }
	"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let run = instance
				.get_typed_func::<f64, (f64, f64, f64, i32, i32)>(
					&mut store, "run",
				)
				.unwrap();
			let bits = instance
				.get_typed_func::<f64, i64>(&mut store, "bits")
				.unwrap();
			for x in [
				0.0,
				-0.0,
				1.0,
				-1.0,
				f64::INFINITY,
				f64::NEG_INFINITY,
				f64::NAN,
				f64::MIN_POSITIVE,
				f64::from_bits(1),
			] {
				let (add, mul, div, eq, ne) = run.call(&mut store, x).unwrap();
				for (actual, expected) in
					[(add, x + 0.0), (mul, x * 0.0), (div, x / x)]
				{
					assert!(
						if expected.is_nan() {
							actual.is_nan()
						} else {
							actual.to_bits() == expected.to_bits()
						},
						"x={x:?}: {actual:?} != {expected:?}"
					);
				}
				assert_eq!((eq, ne), ((!x.is_nan()) as i32, x.is_nan() as i32));
				assert_eq!(
					bits.call(&mut store, x).unwrap() as u64,
					(-x).to_bits()
				);
			}
		}
	}

	#[test]
	fn edge_loop_rotations_and_continues_preserve_parallel_updates() {
		let source = r#"
		func run(n: i32) -> (i32, i32, i32) {
			local mut p: (i32, i32, i32) = (1, 2, 3);
			local mut i: i32 = 0;
			loop :outer {
				if (i >= n) { break p; }
				local (a, b, c) = p;
				p = (b, c, a);
				i += 1;
				if (i % 2 == 0) {
					loop { continue :outer; }
				}
			}
		}
		export { run }
	"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let run = instance
				.get_typed_func::<i32, (i32, i32, i32)>(&mut store, "run")
				.unwrap();
			for n in 0..40 {
				let expected = match n % 3 {
					0 => (1, 2, 3),
					1 => (2, 3, 1),
					_ => (3, 1, 2),
				};
				assert_eq!(run.call(&mut store, n).unwrap(), expected, "n={n}");
			}
		}
	}

	#[test]
	fn edge_dense_and_sparse_matches_preserve_exit_depths_and_state() {
		let source = r#"
		func run(n: i32) -> (i32, i32) {
			local mut i: i32 = 0;
			local mut sum: i32 = 0;
			loop {
				if (i >= n) { break (i, sum); }
				i += 1;
				match (i % 7) {
					4 => { sum += 40; },
					0 => continue,
					2 => { sum += 20; },
					1 => { sum += 10; },
					3 => { sum += 30; },
					_ => { sum += 1; },
				};
				match (i) {
					11 => break (i, sum),
					1000 => { sum += 100; },
					_ => {},
				};
			}
		}
		export { run }
	"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let run = instance
				.get_typed_func::<i32, (i32, i32)>(&mut store, "run")
				.unwrap();
			for n in 0..25 {
				let mut sum = 0;
				let end = n.min(11);
				for i in 1..=end {
					sum += match i % 7 {
						0 => 0,
						1 => 10,
						2 => 20,
						3 => 30,
						4 => 40,
						_ => 1,
					};
				}
				assert_eq!(
					run.call(&mut store, n).unwrap(),
					(end, sum),
					"n={n}"
				);
			}
		}
	}

	#[test]
	fn edge_recursive_generic_aggregate_results_cross_calls_and_joins() {
		let source = r#"
		struct Pair<T>(a: T, empty: (), b: T);
		impl<T: StackValue> Pair<T> {
			pub func swap(self: Self) -> Self { local Pair(a, (), b) = self; Pair(b, (), a) }
		}
		func rotate<T: StackValue>(p: Pair<T>, n: i32) -> Pair<T> {
			if (n == 0) { p } else { rotate(p.swap(), n - 1) }
		}
		func run(a: i32, b: i32, n: i32) -> (i32, (), i32) {
			local Pair(x, (), y) = rotate(Pair(a, (), b), n);
			(x, (), y)
		}
		export { run }
	"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let run = instance
				.get_typed_func::<(i32, i32, i32), (i32, i32)>(
					&mut store, "run",
				)
				.unwrap();
			for n in 0..20 {
				assert_eq!(
					run.call(&mut store, (17, -23, n)).unwrap(),
					if n % 2 == 0 { (17, -23) } else { (-23, 17) }
				);
			}
		}
	}

	#[test]
	fn edge_named_construction_and_method_calls_preserve_effect_order() {
		let source = r#"
		global mut log: i32 = 0;
		func mark(x: i32) -> i32 { log.set(log.get() * 10 + x); x }
		func unit(x: i32) { local _ = mark(x); }
		struct P(a: i32, empty: (), b: i32);
		impl P {
			pub func combine(self: Self, x: i32, empty: (), y: i32) -> i32 {
				self.a * 1000 + self.b * 100 + x * 10 + y
			}
		}
		func run() -> (i32, i32) {
			log.set(0);
			local value = P{ b = mark(1), empty = unit(2), a = mark(3) }
				.combine{ y = mark(4), empty = unit(5), x = mark(6) };
			(value, log.get())
		}
		export { run }
	"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let run = instance
				.get_typed_func::<(), (i32, i32)>(&mut store, "run")
				.unwrap();
			assert_eq!(run.call(&mut store, ()).unwrap(), (3164, 123456));
		}
	}

	#[test]
	fn edge_named_arguments_stop_at_a_diverging_zero_sized_field() {
		let source = r#"
		global mut log: i32 = 0;
		func mark(x: i32) -> i32 { log.set(log.get() * 10 + x); x }
		func fail() { local _ = mark(2); core::trap(); }
		func combine(a: i32, empty: (), b: i32) -> i32 { mark(9) }
		func run() -> i32 {
			log.set(0);
			combine{ b = mark(1), empty = fail(), a = mark(3) }
		}
		func read() -> i32 { log.get() }
		export { run, read }
	"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let run = instance
				.get_typed_func::<(), i32>(&mut store, "run")
				.unwrap();
			let read = instance
				.get_typed_func::<(), i32>(&mut store, "read")
				.unwrap();
			assert!(run.call(&mut store, ()).is_err());
			assert_eq!(read.call(&mut store, ()).unwrap(), 12);
		}
	}

	#[test]
	fn edge_inlined_early_returns_keep_aggregate_values_and_effects() {
		let source = r#"
		global mut log: i32 = 0;
		#[inline]
		func choose(x: i32) -> (i32, (), i32) {
			log.set(log.get() + 1);
			if (x < 0) { return (x - 1, (), x + 1); }
			local p: (i32, (), i32) = block :done {
				if (x == 0) { break :done (7, (), 8); };
				(x * 2, (), x * 3)
			};
			log.set(log.get() + 10);
			p
		}
		func run(x: i32) -> (i32, i32, i32, i32, i32) {
			log.set(0);
			local (a, (), b) = choose(x);
			local (c, (), d) = choose(-x);
			(a, b, c, d, log.get())
		}
		export { run }
	"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let run = instance
				.get_typed_func::<i32, (i32, i32, i32, i32, i32)>(
					&mut store, "run",
				)
				.unwrap();
			for x in -10..=10 {
				let choose = |v| {
					if v < 0 {
						(v - 1, v + 1, 1)
					} else if v == 0 {
						(7, 8, 11)
					} else {
						(v * 2, v * 3, 11)
					}
				};
				let (a, b, left) = choose(x);
				let (c, d, right) = choose(-x);
				assert_eq!(
					run.call(&mut store, x).unwrap(),
					(a, b, c, d, left + right)
				);
			}
		}
	}

	#[test]
	fn edge_euclid_and_bitwise_crc_match_reference_algorithms() {
		let source = r#"
		func gcd(a: u32, b: u32) -> u32 {
			local mut x = a;
			local mut y = b;
			loop {
				if (y == 0) { break x; }
				local remainder = x % y;
				x = y;
				y = remainder;
			}
		}
		func crc(word: u32) -> u32 {
			local mut value = word;
			local mut result: u32 = 4294967295;
			local mut i: i32 = 0;
			loop {
				if (i == 32) { break ^result; }
				local low: u32 = (result ^ value) & 1;
				result = result >> 1;
				if (low != 0) { result = result ^ 3988292384; }
				value = value >> 1;
				i += 1;
			}
		}
		export { gcd, crc }
	"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let gcd = instance
				.get_typed_func::<(u32, u32), u32>(&mut store, "gcd")
				.unwrap();
			let crc = instance
				.get_typed_func::<u32, u32>(&mut store, "crc")
				.unwrap();
			for word in [0, 1, 0x12345678, 0x80000000, u32::MAX] {
				let mut expected = u32::MAX;
				let mut bits = word;
				for _ in 0..32 {
					let low = (expected ^ bits) & 1;
					expected >>= 1;
					if low != 0 {
						expected ^= 0xedb88320;
					}
					bits >>= 1;
				}
				assert_eq!(crc.call(&mut store, word).unwrap(), !expected);
				for b in [0, 1, 12, 255, 65535, u32::MAX] {
					let (mut x, mut y) = (word, b);
					while y != 0 {
						(x, y) = (y, x % y);
					}
					assert_eq!(gcd.call(&mut store, (word, b)).unwrap(), x);
				}
			}
		}
	}

	#[test]
	fn import_block_reexports_do_not_create_host_import_entries() {
		let source = r#"
			mod helpers { pub func add_one(value: i32) -> i32 { value + 1 } }
			import "host" as host {
				pub use super::helpers::add_one as prepare;
				func exchange(value: i32) -> i32;
			}
			func run(value: i32) -> i32 { host::exchange(host::prepare(value)) }
			export { run }
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mut mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("re-exported function lowers");
		mir.verify_imports().unwrap();
		let bytes = crate::backend::emit(&mut mir, &strings, None)
			.unwrap()
			.encode();
		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, bytes).unwrap();
		let imports: Vec<_> = module
			.imports()
			.map(|item| (item.module().to_string(), item.name().to_string()))
			.collect();
		assert_eq!(imports, [("host".to_string(), "exchange".to_string())]);
		let mut store = wasmtime::Store::new(&engine, ());
		let host = wasmtime::Func::wrap(&mut store, |value: i32| value * 2);
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[host.into()])
				.unwrap();
		let run = instance
			.get_typed_func::<i32, i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, 5).unwrap(), 12);
	}

	#[test]
	fn edge_imported_multivalue_calls_erase_only_zero_sized_slots() {
		let source = r#"
		import "host" as host {
			func exchange(p: (i32, (), i64), token: ()) -> (i64, (), i32);
		}
		func run(a: i32, b: i64) -> (i64, i32) {
			local (x, (), y) = host::exchange((a, (), b), ());
			(x + 1, y + 2)
		}
		export { run }
	"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let mut strings = crate::symbols::Keyword::create_interner();
			let graph = crate::tir::signatures::tests::source_graph(
				source,
				&mut strings,
			);
			let mut mir = crate::tir::lower(
				&mut crate::tir::check(&graph, &mut strings),
				&strings,
			)
			.expect("import must lower");
			let bytes = crate::backend::emit(&mut mir, &strings, policy)
				.unwrap()
				.encode();
			let engine = wasmtime::Engine::default();
			let module = wasmtime::Module::new(&engine, bytes).unwrap();
			let mut store = wasmtime::Store::new(&engine, 0);
			let host = wasmtime::Func::wrap(
				&mut store,
				|mut caller: wasmtime::Caller<'_, i32>,
				 a: i32,
				 b: i64|
				 -> (i64, i32) {
					*caller.data_mut() += 1;
					(b * 2, a * 3)
				},
			);
			let instance =
				wasmtime::Instance::new(&mut store, &module, &[host.into()])
					.unwrap();
			let run = instance
				.get_typed_func::<(i32, i64), (i64, i32)>(&mut store, "run")
				.unwrap();
			assert_eq!(
				run.call(&mut store, (7, 1_i64 << 40)).unwrap(),
				((1_i64 << 41) + 1, 23)
			);
			assert_eq!(*store.data(), 1);
		}
	}

	/// Both inlining modes, each with the exported memory `heap` alongside
	/// the instance.
	fn each_policy(
		source: &str,
		check: impl Fn(
			&mut wasmtime::Store<()>,
			&wasmtime::Instance,
			wasmtime::Memory,
		),
	) {
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let memory = instance.get_memory(&mut store, "heap").unwrap();
			check(&mut store, &instance, memory);
		}
	}

	/// A body generic over a function, a global or a memory reaches the item
	/// through its trait's `SELF`, with no value passed in.
	#[test]
	fn an_item_type_parameter_reaches_its_item_through_self() {
		let source = r#"
			#[memory_limits{ min_pages = 2 }]
			memory heap: u32;
			global mut counter: i32 = 0;
			func double(x: i32) -> i32 { x * 2 }
			func apply<F: Function::{ Args == (i32,), Result == i32 }>(
				x: i32,
			) -> i32 {
				F::SELF.call((x,))
			}
			func bump<G: GlobalMut::{ Value == i32 }>() -> i32 {
				G::SELF.set(G::SELF.get() + 1);
				G::SELF.get()
			}
			func pages<M: Memory::{ Size == u32 }>() -> u32 {
				M::SELF.size_pages()
			}
			func called() -> i32 { apply::<F = double>(21) }
			func bumped() -> i32 { bump::<G = counter>() * 10 + bump::<G = counter>() }
			func sized() -> u32 { pages::<M = heap>() }
			export { called, bumped, sized, heap as "heap" }
		"#;
		each_policy(source, |store, instance, _| {
			let call = |store: &mut wasmtime::Store<()>, name| {
				instance
					.get_typed_func::<(), i32>(&mut *store, name)
					.unwrap()
					.call(&mut *store, ())
					.unwrap()
			};
			assert_eq!(call(store, "called"), 42);
			assert_eq!(call(store, "bumped"), 12);
			assert_eq!(call(store, "sized"), 2);
		});
	}

	/// A constant parameter's value is its instance's argument.
	#[test]
	fn a_constant_parameter_is_its_arguments_value() {
		let source = r#"
			const NEG: i32 = -1;
			func add<const N: u32>(x: u32) -> u32 { x + N }
			func neg<const N: i64>() -> i64 { N }
			func pick<const F: Bool>(a: i32, b: i32) -> i32 { if (F) { a } else { b } }
			func letter<const C: Char>() -> Char { C }
			func narrow<const N: i32>() -> i32 { N }
			func sum() -> u32 { add::<N = 3>(4) * 100 + add::<N = 10>(0) }
			func wide() -> i64 { neg::<N = -5>() }
			func picked() -> i32 { pick::<F = True>(1, 2) * 10 + pick::<F = False>(1, 2) }
			func code() -> u32 { intrinsics::transmute(letter::<C = 'a'>()) }
			func named() -> i32 { narrow::<N = -1>() * 10 + narrow::<N = NEG>() }
			export { sum, wide, picked, code, named }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let call_i32 = |store: &mut wasmtime::Store<()>, name| {
				instance
					.get_typed_func::<(), i32>(&mut *store, name)
					.unwrap()
					.call(&mut *store, ())
					.unwrap()
			};
			assert_eq!(call_i32(&mut store, "sum"), 710);
			assert_eq!(call_i32(&mut store, "picked"), 12);
			assert_eq!(call_i32(&mut store, "code"), 97);
			assert_eq!(call_i32(&mut store, "named"), -11);
			let wide = instance
				.get_typed_func::<(), i64>(&mut store, "wide")
				.unwrap();
			assert_eq!(wide.call(&mut store, ()).unwrap(), -5);
		}
	}

	/// A literal argument and a named constant of the same value give one
	/// instance: a literal's bits are its value's in the parameter's type.
	#[test]
	fn equal_constant_arguments_are_one_instance() {
		let source = r#"
			const NEG: i32 = -1;
			func narrow<const N: i32>() -> i32 { N }
			func both() -> i32 { narrow::<N = -1>() + narrow::<N = NEG>() }
			export { both }
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("the instances lower");
		// `both` and one instance of `narrow`.
		assert_eq!(mir.functions.len(), 2);
	}

	/// A constant parameter as an array's length, inferred from an argument,
	/// and in a struct and the impls over it.
	#[test]
	fn a_constant_parameter_is_an_arrays_length() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			struct Buf<const N: u32>(data: heap::*[u8; N]);
			trait Count: StackValue { func count(&self: Self) -> u32; }
			impl<const N: u32> Buf<N>: Count {
				func count(&self: Self) -> u32 { N * 2 }
			}
			impl<const N: u32> Buf<N> {
				func capacity(&self: Self) -> u32 { N + 100 }
			}
			func len_of<const N: u32>(&p: heap::*[u8; N]) -> u32 { N }
			func inferred() -> u32 {
				local p: heap::*[u8; 5] = intrinsics::transmute::<From = u32>(16);
				local n = len_of(&p);
				local b = Buf(p);
				n * 100000 + b.count() * 1000 + b.capacity()
			}
			func explicit() -> u32 {
				local p: heap::*[u8; 3] = intrinsics::transmute::<From = u32>(16);
				len_of::<N = 3>(&p)
			}
			export { inferred, explicit, heap as "heap" }
		"#;
		each_policy(source, |store, instance, _| {
			let call = |store: &mut wasmtime::Store<()>, name| {
				instance
					.get_typed_func::<(), u32>(&mut *store, name)
					.unwrap()
					.call(&mut *store, ())
					.unwrap()
			};
			assert_eq!(call(store, "inferred"), 510105);
			assert_eq!(call(store, "explicit"), 3);
		});
	}

	/// A typed constant is the length of an array in a wider memory, and a
	/// repeat count, as a constant parameter is.
	#[test]
	fn a_typed_length_fits_a_wider_memory() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory wide: u64;
			const TYPED: u32 = 4;
			func typed() -> u64 {
				local p: wide::*[u8; TYPED] = intrinsics::transmute::<From = u64>(16);
				p.len()
			}
			func typed_repeat() -> u64 {
				local &a: wide::*[u8; TYPED] = [7; TYPED];
				a.len()
			}
			func repeat<const N: u32>() -> u64 {
				local &a: wide::*[u8; N] = [7; N];
				local &b: wide::*[u8; N] = [8; _];
				a.len() * 10 + b.len()
			}
			func repeated() -> u64 { repeat::<N = 5>() }
			export { typed, typed_repeat, repeated, wide as "wide" }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let call = |store: &mut wasmtime::Store<()>, name| {
				instance
					.get_typed_func::<(), i64>(&mut *store, name)
					.unwrap()
					.call(&mut *store, ())
					.unwrap()
			};
			assert_eq!(call(&mut store, "typed"), 4);
			assert_eq!(call(&mut store, "typed_repeat"), 4);
			assert_eq!(call(&mut store, "repeated"), 55);
		}
	}

	/// `SELF` named on a concrete item, and through a constant holding it.
	#[test]
	fn a_concrete_item_self_is_the_item() {
		let source = r#"
			func double(x: i32) -> i32 { x * 2 }
			const D: double = double::SELF;
			func direct() -> i32 {
				double::SELF.call((4,)) * 100
					+ <double as Function>::SELF.call((3,)) * 10
					+ D.call((1,))
			}
			export { direct }
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let direct = instance
				.get_typed_func::<(), i32>(&mut store, "direct")
				.unwrap();
			assert_eq!(direct.call(&mut store, ()).unwrap(), 862);
		}
	}

	#[test]
	fn a_value_stored_through_a_pointer_is_read_back() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			func run(address: u32, value: i32) -> i32 {
				local p: heap::*i32 = intrinsics::transmute(address);
				p.* = value;
				p.*
			}
			export { run as "run", heap as "heap" }
		"#;
		each_policy(source, |store, instance, memory| {
			let run = instance
				.get_typed_func::<(u32, i32), i32>(&mut *store, "run")
				.unwrap();
			assert_eq!(run.call(&mut *store, (12, -7)).unwrap(), -7);
			assert_eq!(&memory.data(&*store)[12..16], (-7i32).to_le_bytes());
		});
	}

	#[test]
	fn a_struct_in_memory_sits_at_tirs_offsets_and_a_bool_is_one_byte() {
		// Sorted by alignment: `value` at 0, `flag` at 4, `tag` at 5,
		// padding to 8.
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			struct Pixel(mut flag: Bool, value: u32, tag: u8);
			impl Pixel: Copy;
			func write(address: u32) {
				local p: heap::*Pixel = intrinsics::transmute(address);
				p.* = Pixel(True, 0x01020304, 7);
			}
			func clear(address: u32) {
				local p: heap::*Pixel = intrinsics::transmute(address);
				p.flag = False;
			}
			func read(address: u32) -> u32 {
				local p: heap::*Pixel = intrinsics::transmute(address);
				local Pixel{ value, tag, flag } = p.*;
				if (flag) { value + intrinsics::transmute::<Into = u32>(tag) } else { 0 }
			}
			export {
				write as "write",
				clear as "clear",
				read as "read",
				heap as "heap",
			}
		"#;
		each_policy(source, |store, instance, memory| {
			memory.data_mut(&mut *store)[..16].fill(0xFF);
			let call = |store: &mut wasmtime::Store<()>, name: &str| {
				instance
					.get_typed_func::<u32, ()>(&mut *store, name)
					.unwrap()
					.call(&mut *store, 8)
					.unwrap()
			};
			call(store, "write");
			assert_eq!(
				memory.data(&*store)[8..16],
				[4, 3, 2, 1, 1, 7, 0xFF, 0xFF],
				"each field at its offset, the padding untouched"
			);
			let read = instance
				.get_typed_func::<u32, u32>(&mut *store, "read")
				.unwrap();
			assert_eq!(read.call(&mut *store, 8).unwrap(), 0x0102030B);
			call(store, "clear");
			assert_eq!(
				memory.data(&*store)[8..16],
				[4, 3, 2, 1, 0, 7, 0xFF, 0xFF],
				"a `Bool` field is written as its one byte"
			);
			assert_eq!(read.call(&mut *store, 8).unwrap(), 0);
		});
	}

	#[test]
	fn an_enums_repr_in_memory_is_a_place_at_the_enums_address() {
		// `Slot` is laid out `signal` at 0, `tag` at 2: the repr is read and
		// addressed where the enum is, not loaded as a whole first.
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			enum Signal(number: i16) { Hangup = 1, Interrupt = 258 }
			struct Slot(tag: u8, signal: Signal);
			func write(address: u32) {
				local p: heap::*Slot = intrinsics::transmute(address);
				p.* = Slot(7, Signal::Interrupt);
			}
			func read(address: u32) -> i32 {
				local p: heap::*Slot = intrinsics::transmute(address);
				intrinsics::transmute::<From = i16, Into = i32>(p.signal.number)
			}
			func through_address(address: u32) -> i32 {
				local p: heap::*Slot = intrinsics::transmute(address);
				local &number: heap::*i16 = p.signal.number.&;
				intrinsics::transmute::<From = i16, Into = i32>(number.*)
			}
			func address(address: u32) -> u32 {
				local p: heap::*Slot = intrinsics::transmute(address);
				intrinsics::transmute_copy(p.signal.number.&)
			}
			export {
				write as "write",
				read as "read",
				through_address as "through_address",
				address as "address",
				heap as "heap",
			}
		"#;
		each_policy(source, |store, instance, memory| {
			memory.data_mut(&mut *store)[..16].fill(0xFF);
			instance
				.get_typed_func::<u32, ()>(&mut *store, "write")
				.unwrap()
				.call(&mut *store, 8)
				.unwrap();
			assert_eq!(memory.data(&*store)[8..11], [2, 1, 7]);
			for name in ["read", "through_address"] {
				let f = instance
					.get_typed_func::<u32, i32>(&mut *store, name)
					.unwrap();
				assert_eq!(f.call(&mut *store, 8).unwrap(), 258, "{name}");
			}
			let address = instance
				.get_typed_func::<u32, u32>(&mut *store, "address")
				.unwrap();
			assert_eq!(address.call(&mut *store, 8).unwrap(), 8);
		});
	}

	#[test]
	fn a_compound_store_and_a_fields_address_go_through_the_place() {
		// `Pair` is laid out `b` at 0, `a` at 8.
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			struct Pair(mut a: u32, b: u64);
			func bump(address: u32, by: u32) -> u32 {
				local p: heap::*Pair = intrinsics::transmute(address);
				p.a += by;
				p.a *= 2;
				p.a
			}
			func offset_of_a(address: u32) -> u32 {
				local p: heap::*Pair = intrinsics::transmute(address);
				intrinsics::transmute_copy::<Into = u32>(p.a.&) - address
			}
			export {
				bump as "bump",
				offset_of_a as "offset_of_a",
				heap as "heap",
			}
		"#;
		each_policy(source, |store, instance, memory| {
			memory.data_mut(&mut *store)[24..28]
				.copy_from_slice(&5u32.to_le_bytes());
			let bump = instance
				.get_typed_func::<(u32, u32), u32>(&mut *store, "bump")
				.unwrap();
			assert_eq!(bump.call(&mut *store, (16, 2)).unwrap(), 14);
			assert_eq!(memory.data(&*store)[24..28], 14u32.to_le_bytes());
			let offset = instance
				.get_typed_func::<u32, u32>(&mut *store, "offset_of_a")
				.unwrap();
			assert_eq!(offset.call(&mut *store, 16).unwrap(), 8);
		});
	}

	#[test]
	fn a_store_evaluates_its_value_before_its_address() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			global mut trace: u32 = 0;
			func address(at: u32) -> heap::*u32 {
				trace.set(trace.get() * 10 + 1);
				intrinsics::transmute(at)
			}
			func value() -> u32 {
				trace.set(trace.get() * 10 + 2);
				5
			}
			func store() -> u32 {
				address(4).* = value();
				trace.get()
			}
			func compound() -> u32 {
				trace.set(0);
				address(4).* += value();
				trace.get() * 100 + address(4).*
			}
			export { store as "store", compound as "compound", heap as "heap" }
		"#;
		each_policy(source, |store, instance, _| {
			let run = |store: &mut wasmtime::Store<()>, name: &str| {
				instance
					.get_typed_func::<(), u32>(&mut *store, name)
					.unwrap()
					.call(&mut *store, ())
					.unwrap()
			};
			assert_eq!(run(store, "store"), 21);
			// The value, then the address once; the result reads the trace
			// before `address` runs again.
			assert_eq!(run(store, "compound"), 21 * 100 + 10);
		});
	}

	#[test]
	fn memory_intrinsics_and_limits_reach_the_module() {
		let source = r#"
			#[memory_limits{ min_pages = 1, max_pages = 3 }]
			memory heap: u32;
			struct Pair(a: u32, b: u64);
			func grow() -> i32 { heap.grow(1) }
			func pages() -> u32 { heap.size_pages() }
			func fill_and_copy() -> u32 {
				intrinsics::memory_fill(intrinsics::transmute::<From = u32, Into = heap::*u8>(0), 7, 4);
				intrinsics::memory_copy(
					intrinsics::transmute::<From = u32, Into = heap::*u8>(16),
					intrinsics::transmute::<From = u32, Into = heap::*u8>(0),
					4: u32,
				);
				local p: heap::*u32 = intrinsics::transmute(16: u32);
				p.*
			}
			func sizes() -> u32 {
				<Pair as Sized>::SIZE * 100 + <Pair as Sized>::ALIGN
			}
			export {
				grow as "grow",
				pages as "pages",
				fill_and_copy as "fill_and_copy",
				sizes as "sizes",
				heap as "heap",
			}
		"#;
		each_policy(source, |store, instance, memory| {
			assert_eq!(memory.ty(&*store).minimum(), 1);
			assert_eq!(memory.ty(&*store).maximum(), Some(3));
			let call = |store: &mut wasmtime::Store<()>, name: &str| {
				instance.get_func(&mut *store, name).unwrap()
			};
			let grow = call(store, "grow").typed::<(), i32>(&*store).unwrap();
			let pages = call(store, "pages").typed::<(), u32>(&*store).unwrap();
			assert_eq!(grow.call(&mut *store, ()).unwrap(), 1);
			assert_eq!(grow.call(&mut *store, ()).unwrap(), 2);
			assert_eq!(
				grow.call(&mut *store, ()).unwrap(),
				-1,
				"past the maximum"
			);
			assert_eq!(pages.call(&mut *store, ()).unwrap(), 3);
			let fill = call(store, "fill_and_copy")
				.typed::<(), u32>(&*store)
				.unwrap();
			assert_eq!(fill.call(&mut *store, ()).unwrap(), 0x07070707);
			let sizes = call(store, "sizes").typed::<(), u32>(&*store).unwrap();
			assert_eq!(sizes.call(&mut *store, ()).unwrap(), 16 * 100 + 8);
		});
	}

	#[test]
	fn a_memory_without_limits_starts_empty_and_is_unbounded() {
		let source = r#"
			memory heap: u32;
			func grow() -> i32 { heap.grow(2) }
			export { grow as "grow", heap as "heap" }
		"#;
		each_policy(source, |store, instance, memory| {
			assert_eq!(memory.ty(&*store).minimum(), 0);
			assert_eq!(memory.ty(&*store).maximum(), None);
			let grow = instance
				.get_typed_func::<(), i32>(&mut *store, "grow")
				.unwrap();
			assert_eq!(grow.call(&mut *store, ()).unwrap(), 0);
			assert_eq!(memory.size(&*store), 2);
		});
	}

	#[test]
	fn a_pointer_into_a_64_bit_memory_is_an_i64() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u64;
			struct Pair(a: u32, mut b: u64);
			func run(address: u64, value: u64) -> u64 {
				local p: heap::*Pair = intrinsics::transmute(address);
				p.* = Pair(1, value);
				p.b += 1;
				p.b + intrinsics::transmute_copy::<Into = u64>(p.a.&) - address
			}
			export { run as "run", heap as "heap" }
		"#;
		each_policy(source, |store, instance, memory| {
			assert!(memory.ty(&*store).is_64());
			let run = instance
				.get_typed_func::<(u64, u64), u64>(&mut *store, "run")
				.unwrap();
			assert_eq!(run.call(&mut *store, (32, 41)).unwrap(), 42 + 8);
		});
	}

	#[test]
	fn an_imported_memory_is_an_import_entry_the_host_fills() {
		let source = r#"
			import "env" as env { memory mem: u32; }
			func read(address: u32) -> u8 {
				local p: env::mem::*u8 = intrinsics::transmute(address);
				p.*
			}
			export { read as "read" }
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mut mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("memories lower");
		let [import] = mir.imports.as_slice() else {
			panic!("one import entry")
		};
		assert_eq!(strings.resolve(import.module), Some("env"));
		assert_eq!(strings.resolve(import.name), Some("mem"));
		assert_eq!(import.item, mir::Item::Memory(mir::MemoryId::new(0)));
		mir.verify_imports().unwrap();
		let bytes = crate::backend::emit(&mut mir, &strings, None)
			.expect("lowered MIR must encode")
			.encode();
		let engine = engine();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let memory = wasmtime::Memory::new(
			&mut store,
			wasmtime::MemoryType::new(1, None),
		)
		.unwrap();
		memory.data_mut(&mut store)[3] = 42;
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[memory.into()])
				.unwrap();
		let read = instance
			.get_typed_func::<u32, u32>(&mut store, "read")
			.unwrap();
		assert_eq!(read.call(&mut store, 3).unwrap(), 42);
	}

	/// `len` bytes of `memory` at `address`.
	fn read_bytes(
		store: &wasmtime::Store<()>,
		memory: wasmtime::Memory,
		address: u64,
		len: u64,
	) -> Vec<u8> {
		memory.data(store)[address as usize..][..len as usize].to_vec()
	}

	#[test]
	fn a_constant_slice_is_static_data_the_host_reads() {
		let source = r#"
			memory heap: u32;
			const GREETING: heap::*[u8] = "hello";
			func greeting() -> &{static} heap::*[u8] { GREETING }
			export { greeting as "greeting", heap as "heap" }
		"#;
		each_policy(source, |store, instance, memory| {
			let greeting = instance
				.get_typed_func::<(), (u32, u32)>(&mut *store, "greeting")
				.unwrap();
			let (address, len) = greeting.call(&mut *store, ()).unwrap();
			assert_eq!(len, 5);
			assert_eq!(
				read_bytes(store, memory, address.into(), len.into()),
				b"hello"
			);
		});
	}

	#[test]
	fn a_global_holds_the_address_of_static_data() {
		let source = r#"
			memory heap: u32;
			global name: heap::*[u8; 2] = "wx";
			func name_address() -> heap::*[u8; 2] { name.get() }
			export { name_address as "name", heap as "heap" }
		"#;
		each_policy(source, |store, instance, memory| {
			let name = instance
				.get_typed_func::<(), u32>(&mut *store, "name")
				.unwrap();
			let address = name.call(&mut *store, ()).unwrap();
			assert_eq!(read_bytes(store, memory, address.into(), 2), b"wx");
		});
	}

	/// Data that points at data: the outer slice's elements are relocated
	/// to wherever their strings are placed, at the width of the memory.
	#[test]
	fn a_slice_of_slices_points_at_its_relocated_elements() {
		for (size, width) in [("u32", 4), ("u64", 8)] {
			let source = format!(
				r#"
				memory heap: {size};
				const WORDS: heap::*[heap::*[u8]] = ["ab", "cde"];
				func words() -> &{{static}} heap::*[heap::*[u8]] {{ WORDS }}
				export {{ words as "words", heap as "heap" }}
				"#
			);
			each_policy(&source, |store, instance, memory| {
				let words = instance.get_func(&mut *store, "words").unwrap();
				let mut results =
					[wasmtime::Val::I32(0), wasmtime::Val::I32(0)];
				words.call(&mut *store, &[], &mut results).unwrap();
				let number = |value: &wasmtime::Val| match value {
					wasmtime::Val::I32(n) => *n as u32 as u64,
					wasmtime::Val::I64(n) => *n as u64,
					_ => panic!("an address or a count"),
				};
				let (address, len) = (number(&results[0]), number(&results[1]));
				assert_eq!(len, 2);
				let element = |at: u64| {
					let bytes = read_bytes(store, memory, address + at, width);
					let mut number = [0; 8];
					number[..width as usize].copy_from_slice(&bytes);
					u64::from_le_bytes(number)
				};
				for (at, expected) in [(0, &b"ab"[..]), (1, &b"cde"[..])] {
					let pointer = element(at * 2 * width);
					let len = element(at * 2 * width + width);
					assert_eq!(
						read_bytes(store, memory, pointer, len),
						expected
					);
				}
			});
		}
	}

	#[test]
	fn identical_static_data_is_one_entry() {
		let source = r#"
			memory heap: u32;
			const A: heap::*[u8] = "same";
			const B: heap::*[u8] = "same";
			func both() -> &{static} (heap::*[u8], heap::*[u8]) { (A, B) }
			export { both as "both", heap as "heap" }
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mir = crate::tir::lower(
			&mut crate::tir::check(&graph, &mut strings),
			&strings,
		)
		.expect("static data lowers");
		assert_eq!(mir.static_entries.len(), 1);
		each_policy(source, |store, instance, _| {
			let both = instance
				.get_typed_func::<(), (u32, u32, u32, u32)>(&mut *store, "both")
				.unwrap();
			let (a, _, b, _) = both.call(&mut *store, ()).unwrap();
			assert_eq!(a, b);
		});
	}

	/// `(address, len)` of a slice `name` returns, in a 32-bit memory.
	fn slice_result(
		store: &mut wasmtime::Store<()>,
		instance: &wasmtime::Instance,
		name: &str,
	) -> (u64, u64) {
		let (address, len) = instance
			.get_typed_func::<(), (u32, u32)>(&mut *store, name)
			.unwrap()
			.call(&mut *store, ())
			.unwrap();
		(address.into(), len.into())
	}

	#[test]
	fn literals_in_a_function_are_placed_as_static_data() {
		let source = r#"
			memory heap: u32;
			const WORD: [u8; 3] = "xyz";
			func string() -> &{static} heap::*[u8] { "hi" }
			func array() -> &{static} heap::*[u16; 3] { [1, 2, 3] }
			func repeat() -> &{static} heap::*[u8] { [7; 4] }
			func placed() -> &{static} heap::*[u8] { WORD }
			func words() -> &{static} heap::*[heap::*[u8]] { ["ab", WORD] }
			export {
				string as "string", array as "array", repeat as "repeat",
				placed as "placed", words as "words", heap as "heap"
			}
		"#;
		each_policy(source, |store, instance, memory| {
			let (address, len) = slice_result(store, instance, "string");
			assert_eq!(read_bytes(store, memory, address, len), b"hi");
			let address = instance
				.get_typed_func::<(), u32>(&mut *store, "array")
				.unwrap()
				.call(&mut *store, ())
				.unwrap();
			assert_eq!(
				read_bytes(store, memory, address.into(), 6),
				[1, 0, 2, 0, 3, 0]
			);
			let (address, len) = slice_result(store, instance, "repeat");
			assert_eq!(read_bytes(store, memory, address, len), [7; 4]);
			let (placed, len) = slice_result(store, instance, "placed");
			assert_eq!(read_bytes(store, memory, placed, len), b"xyz");
			// The constant placed inside the slice is the same data.
			let (address, len) = slice_result(store, instance, "words");
			assert_eq!(len, 2);
			let second = read_bytes(store, memory, address + 8, 4);
			assert_eq!(
				u32::from_le_bytes(second.try_into().unwrap()),
				placed as u32
			);
		});
	}

	/// A memory parameter is known per instance: each instance places its own
	/// copy, as wide as its memory's addresses.
	#[test]
	fn a_generic_memory_places_a_copy_per_instance() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			#[memory_limits{ min_pages = 1 }]
			memory wide: u64;
			func hello<M: Memory>() -> &{static} M::*[u8] { "hello" }
			func narrow() -> &{static} heap::*[u8] { hello::<M = heap>() }
			func broad() -> &{static} wide::*[u8] { hello::<M = wide>() }
			export { narrow as "narrow", broad as "broad", heap as "heap", wide as "wide" }
		"#;
		each_policy(source, |store, instance, memory| {
			let (address, len) = slice_result(store, instance, "narrow");
			assert_eq!(read_bytes(store, memory, address, len), b"hello");
			let wide = instance.get_memory(&mut *store, "wide").unwrap();
			let (address, len) = instance
				.get_typed_func::<(), (u64, u64)>(&mut *store, "broad")
				.unwrap()
				.call(&mut *store, ())
				.unwrap();
			assert_eq!(read_bytes(store, wide, address, len), b"hello");
		});
	}

	/// A generic function's static data is evaluated per instance, so what
	/// fails in it is reported where the instance is lowered.
	#[test]
	fn a_generic_instance_reports_its_static_data_when_lowered() {
		let source = r#"
			memory heap: u32;
			func one() -> u8 { 1 }
			func data<T>() -> &{static} heap::*[u8] { [one()] }
			func run() -> &{static} heap::*[u8] { data::<T = u8>() }
			export { run as "run" }
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mut sema = crate::tir::check(&graph, &mut strings);
		let mir = crate::tir::lower(&mut sema, &strings).ok();
		let diagnostics = sema.diagnostics();
		assert!(mir.is_none());
		crate::testing::DiagnosticView::new("lower", diagnostics, &graph.files)
			.assert_codes(&[DiagnosticCode::NotConstEvaluatable]);
	}

	/// `Memory::DATA_END` is the address right after the memory's static
	/// data, aligned to 16, wherever it is read: in a function, as a global's
	/// initializer, and written in data.
	#[test]
	fn data_end_is_the_address_after_the_static_data() {
		for (size, number) in [("u32", "i32"), ("u64", "i64")] {
			let source = format!(
				r#"
				memory heap: {size};
				memory empty: {size};
				global mut bump: heap::*u8 = heap::DATA_END;
				const TEXT: heap::*[u8] = "hello";
				const ENDS: heap::*[heap::*u8; 1] = [heap::DATA_END];
				func end() -> heap::*u8 {{ heap::DATA_END }}
				func next() -> heap::*u8 {{ bump.get() }}
				func text() -> &{{static}} heap::*[u8] {{ TEXT }}
				func ends() -> &{{static}} heap::*[heap::*u8; 1] {{ ENDS }}
				func nothing() -> empty::*u8 {{ empty::DATA_END }}
				export {{
					end as "end", next as "next", text as "text",
					ends as "ends", nothing as "nothing", heap as "heap"
				}}
				"#
			);
			each_policy(&source, |store, instance, memory| {
				let mut call = |name: &str, results: &mut [wasmtime::Val]| {
					let function =
						instance.get_func(&mut *store, name).unwrap();
					function.call(&mut *store, &[], results).unwrap();
				};
				let number_of = |value: &wasmtime::Val| match value {
					wasmtime::Val::I32(n) => *n as u32 as u64,
					wasmtime::Val::I64(n) => *n as u64,
					_ => panic!("an address or a count, as `{number}`"),
				};
				let zero = || wasmtime::Val::I32(0);
				let mut end = [zero()];
				call("end", &mut end);
				let end = number_of(&end[0]);
				// The data is `ENDS`'s one address and `"hello"`.
				let width = if size == "u32" { 4 } else { 8 };
				assert_eq!(end, (width + 5u64).next_multiple_of(16));
				let mut next = [zero()];
				call("next", &mut next);
				assert_eq!(number_of(&next[0]), end);
				let mut ends = [zero()];
				call("ends", &mut ends);
				let stored =
					read_bytes(store, memory, number_of(&ends[0]), width);
				let mut bytes = [0; 8];
				bytes[..width as usize].copy_from_slice(&stored);
				assert_eq!(u64::from_le_bytes(bytes), end);
				let mut text = [zero(), zero()];
				let function = instance.get_func(&mut *store, "text").unwrap();
				function.call(&mut *store, &[], &mut text).unwrap();
				let (address, len) = (number_of(&text[0]), number_of(&text[1]));
				assert!(address + len <= end);
				assert_eq!(read_bytes(store, memory, address, len), b"hello");
				// A memory with no static data ends at 0.
				let mut nothing = [zero()];
				let function =
					instance.get_func(&mut *store, "nothing").unwrap();
				function.call(&mut *store, &[], &mut nothing).unwrap();
				assert_eq!(number_of(&nothing[0]), 0);
			});
		}
	}

	/// An element is read through a slice, whose length is its metadata, or
	/// an array, whose length is its type's; an index past it traps. A field
	/// after the element is a constant offset past it, and `.&` is its
	/// address.
	#[test]
	fn an_element_is_read_within_its_length() {
		let source = r#"
			memory heap: u32;
			struct P(a: u8, b: u32);
			func slice(i: u32) -> u16 {
				local &s: heap::*[u16] = [10, 20, 30];
				s[i]
			}
			func array(i: u32) -> u8 {
				local &a: heap::*[u8; 3] = "abc";
				a[i]
			}
			func field(i: u32) -> u32 {
				local &ps: heap::*[P] = [P(1, 2), P(3, 4)];
				ps[i].b
			}
			func base() -> &{static} heap::*[u16] { [10, 20, 30] }
			func element_address(i: u32) -> u32 {
				local &s: heap::*[u16] = [10, 20, 30];
				ptr::address(&s[i].&)
			}
			export {
				slice as "slice", array as "array", field as "field",
				base as "base", element_address as "address", heap as "heap"
			}
		"#;
		each_policy(source, |store, instance, _| {
			let call = |store: &mut wasmtime::Store<()>, name, i: u32| {
				instance
					.get_typed_func::<u32, u32>(&mut *store, name)
					.unwrap()
					.call(&mut *store, i)
			};
			for (i, value) in [10, 20, 30].into_iter().enumerate() {
				assert_eq!(call(store, "slice", i as u32).unwrap(), value);
			}
			for (i, value) in b"abc".iter().enumerate() {
				assert_eq!(
					call(store, "array", i as u32).unwrap(),
					*value as u32
				);
			}
			assert_eq!(call(store, "field", 0).unwrap(), 2);
			assert_eq!(call(store, "field", 1).unwrap(), 4);
			let (base, _) = slice_result(store, instance, "base");
			assert_eq!(call(store, "address", 2).unwrap() as u64, base + 4);
			assert!(call(store, "slice", 3).is_err());
			assert!(call(store, "array", 3).is_err());
			assert!(call(store, "field", 2).is_err());
			assert!(call(store, "address", u32::MAX).is_err());
		});
	}

	/// An element is written, and read, combined and written back, through
	/// an exclusive pointer; the pointer and the index each run once, in
	/// order, before the bounds check.
	#[test]
	fn an_element_is_written_through_an_exclusive_pointer() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			global mut calls: u32 = 0;
			func words() -> heap::*[u32; 4] {
				calls.set(calls.get() * 10 + 1);
				intrinsics::transmute(heap::DATA_END)
			}
			func at(i: u32) -> u32 {
				calls.set(calls.get() * 10 + 2);
				i
			}
			func write(i: u32, v: u32) {
				words()[at(i)] = v;
				words()[at(i)] += 1;
			}
			func read(i: u32) -> u32 { words()[i] }
			func trace() -> u32 { calls.get() }
			func slice(n: u32) -> heap::*[u32] {
				intrinsics::transmute((intrinsics::transmute::<Into = u32>(heap::DATA_END), n))
			}
			func write_slice(n: u32, i: u32, v: u32) { slice(n)[i] = v; }
			export {
				write as "write", read as "read", trace as "trace",
				write_slice as "write_slice", heap as "heap"
			}
		"#;
		each_policy(source, |store, instance, _| {
			let write = instance
				.get_typed_func::<(u32, u32), ()>(&mut *store, "write")
				.unwrap();
			let read = instance
				.get_typed_func::<u32, u32>(&mut *store, "read")
				.unwrap();
			let trace = instance
				.get_typed_func::<(), u32>(&mut *store, "trace")
				.unwrap();
			write.call(&mut *store, (2, 41)).unwrap();
			assert_eq!(trace.call(&mut *store, ()).unwrap(), 1212);
			assert_eq!(read.call(&mut *store, 2).unwrap(), 42);
			assert!(write.call(&mut *store, (4, 0)).is_err());
			let write_slice = instance
				.get_typed_func::<(u32, u32, u32), ()>(
					&mut *store,
					"write_slice",
				)
				.unwrap();
			write_slice.call(&mut *store, (3, 1, 7)).unwrap();
			assert_eq!(read.call(&mut *store, 1).unwrap(), 7);
			assert!(write_slice.call(&mut *store, (1, 1, 7)).is_err());
		});
	}

	/// In a 64-bit memory the index, the length and the address are 64
	/// bits wide.
	#[test]
	fn an_element_of_a_wide_memory_is_indexed_in_64_bits() {
		let source = r#"
			memory heap: u32;
			memory wide: u64;
			func at(i: u64) -> u8 {
				local &s: wide::*[u8] = "xyz";
				s[i]
			}
			func array(i: u64) -> u8 {
				local &a: wide::*[u8; 3] = "xyz";
				a[i]
			}
			export { at as "at", array as "array", heap as "heap" }
		"#;
		each_policy(source, |store, instance, _| {
			for name in ["at", "array"] {
				let f = instance
					.get_typed_func::<u64, u32>(&mut *store, name)
					.unwrap();
				assert_eq!(f.call(&mut *store, 1).unwrap(), u32::from(b'y'));
				assert!(f.call(&mut *store, 3).is_err());
				assert!(f.call(&mut *store, 1 << 32).is_err());
			}
		});
	}

	/// `len` is supplied from the receiver's type: a slice's length is its
	/// pointer's second half, an array's length is its type's. The methods
	/// with bodies (`first`, `last`, `as_slice`, `as_slice`) are their
	/// defaults, instantiated with the slice or array as `Self`.
	#[test]
	fn slice_and_array_methods_lower() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			func slice_len(s: heap::*[u32]) -> u32 { s.len() }
			func by_path(s: heap::*[u32]) -> u32 { <[u32] as Slice>::len(&s) }
			func array_len() -> u32 {
				local &a: heap::*[u16; 3] = [1, 2, 3];
				a.len()
			}
			func first(s: heap::*[u32]) -> u32 { s.first().* }
			func last(s: heap::*[u32]) -> u32 { s.last().* }
			func second() -> u16 {
				local &a: heap::*[u16; 3] = [4, 5, 6];
				a.as_slice()[1]
			}
			func slice_of_array_len() -> u32 {
				local &a: heap::*[u16; 3] = [4, 5, 6];
				a.as_slice().len()
			}
			func overwrite(address: u32, v: u8) {
				local a: heap::*[u8; 2] = intrinsics::transmute(address);
				// TODO(borrow-bindings 5.3): a `&mut` result instead.
				local slice: heap::*[u8] = intrinsics::transmute_copy(&a.as_slice());
				slice[1] = v;
			}
			export {
				slice_len as "slice_len", by_path as "by_path",
				array_len as "array_len", first as "first", last as "last",
				second as "second", slice_of_array_len as "slice_of_array_len",
				overwrite as "overwrite", heap as "heap"
			}
		"#;
		each_policy(source, |store, instance, memory| {
			memory
				.write(&mut *store, 64, &[5, 0, 0, 0, 6, 0, 0, 0, 7, 0, 0, 0])
				.unwrap();
			let slice = |store: &mut wasmtime::Store<()>, name, len: u32| {
				instance
					.get_typed_func::<(u32, u32), u32>(&mut *store, name)
					.unwrap()
					.call(&mut *store, (64, len))
			};
			let nullary = |store: &mut wasmtime::Store<()>, name| {
				instance
					.get_typed_func::<(), u32>(&mut *store, name)
					.unwrap()
					.call(&mut *store, ())
					.unwrap()
			};
			assert_eq!(slice(store, "slice_len", 3).unwrap(), 3);
			assert_eq!(slice(store, "by_path", 3).unwrap(), 3);
			assert_eq!(slice(store, "first", 3).unwrap(), 5);
			assert_eq!(slice(store, "last", 3).unwrap(), 7);
			assert_eq!(slice(store, "last", 2).unwrap(), 6);
			assert!(slice(store, "first", 0).is_err());
			assert!(slice(store, "last", 0).is_err());
			assert_eq!(nullary(store, "array_len"), 3);
			assert_eq!(nullary(store, "second"), 5);
			assert_eq!(nullary(store, "slice_of_array_len"), 3);
			instance
				.get_typed_func::<(u32, u32), ()>(&mut *store, "overwrite")
				.unwrap()
				.call(&mut *store, (64, 9))
				.unwrap();
			assert_eq!(read_bytes(store, memory, 64, 2), [5, 9]);
		});
	}

	/// `RawPtr::from_slice`, `subslice` and `subslice` compute element-strided
	/// pointers, accept empty subslices at the end without indexing past it,
	/// and trap on out-of-bounds or overflowing ranges.
	#[test]
	fn slice_as_mut_and_subslice_lower() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			func write_first(s: heap::*[u32], v: u32) {
				ptr::RawPtr::from_slice(&s).as_ptr().* = v;
			}
			func write_array_first(address: u32, v: u16) {
				local a: heap::*[u16; 3] = intrinsics::transmute(address);
				ptr::RawPtr::from_slice(&a.as_slice()).as_ptr().* = v;
			}
			func sub_get(s: heap::*[u32], start: u32, len: u32, idx: u32) -> u32 {
				s.subslice(start, len)[idx]
			}
			func sub_len(s: heap::*[u32], start: u32, len: u32) -> u32 {
				s.subslice(start, len).len()
			}
			func sub_mut_set(
				s: heap::*[u32],
				start: u32,
				len: u32,
				idx: u32,
				v: u32,
			) {
				// TODO(borrow-bindings 5.3): a `&mut` result instead.
				local sub: heap::*[u32] =
					intrinsics::transmute_copy(&s.subslice(start, len));
				sub[idx] = v;
			}
			func arr_sub() -> u16 {
				local &a: heap::*[u16; 4] = [10, 20, 30, 40];
				local &sub = a.subslice(1, 2);
				sub[0] + sub[1]
			}
			func arr_sub_mut(address: u32, v: u16) {
				local a: heap::*[u16; 3] = intrinsics::transmute(address);
				// TODO(borrow-bindings 5.3): a `&mut` result instead.
				local sub: heap::*[u16] =
					intrinsics::transmute_copy(&a.subslice(1, 2));
				sub[1] = v;
			}
			export {
				write_first as "write_first",
				write_array_first as "write_array_first",
				sub_get as "sub_get",
				sub_len as "sub_len",
				sub_mut_set as "sub_mut_set",
				arr_sub as "arr_sub",
				arr_sub_mut as "arr_sub_mut",
				heap as "heap"
			}
		"#;
		each_policy(source, |store, instance, memory| {
			// Four u32s at offset 64: [10, 20, 30, 40].
			memory
				.write(
					&mut *store,
					64,
					&[10, 0, 0, 0, 20, 0, 0, 0, 30, 0, 0, 0, 40, 0, 0, 0],
				)
				.unwrap();
			let sub_get = instance
				.get_typed_func::<(u32, u32, u32, u32, u32), u32>(
					&mut *store,
					"sub_get",
				)
				.unwrap();
			let sub_len = instance
				.get_typed_func::<(u32, u32, u32, u32), u32>(
					&mut *store,
					"sub_len",
				)
				.unwrap();
			let sub_mut_set = instance
				.get_typed_func::<(u32, u32, u32, u32, u32, u32), ()>(
					&mut *store,
					"sub_mut_set",
				)
				.unwrap();

			// Multi-byte element subslice: elements [20, 30].
			assert_eq!(
				sub_get.call(&mut *store, (64, 4, 1, 2, 0)).unwrap(),
				20
			);
			assert_eq!(
				sub_get.call(&mut *store, (64, 4, 1, 2, 1)).unwrap(),
				30
			);

			// Empty subslice at the very end succeeds without trapping.
			assert_eq!(sub_len.call(&mut *store, (64, 4, 4, 0)).unwrap(), 0);
			assert_eq!(sub_len.call(&mut *store, (64, 0, 0, 0)).unwrap(), 0);

			// Out-of-bounds and overflow-prone ranges trap.
			assert!(sub_len.call(&mut *store, (64, 4, 5, 0)).is_err());
			assert!(sub_len.call(&mut *store, (64, 4, 2, 3)).is_err());
			assert!(sub_len.call(&mut *store, (64, 4, u32::MAX, 1)).is_err());
			assert!(sub_len.call(&mut *store, (64, 4, 1, u32::MAX)).is_err());

			// Mutable subslice writes at (base + (start + idx) * 4).
			sub_mut_set.call(&mut *store, (64, 4, 1, 2, 1, 99)).unwrap();
			assert_eq!(
				sub_get.call(&mut *store, (64, 4, 0, 4, 2)).unwrap(),
				99
			);

			// Slice::as_mut writes the first element.
			instance
				.get_typed_func::<(u32, u32, u32), ()>(
					&mut *store,
					"write_first",
				)
				.unwrap()
				.call(&mut *store, (64, 4, 77))
				.unwrap();
			assert_eq!(
				sub_get.call(&mut *store, (64, 4, 0, 4, 0)).unwrap(),
				77
			);

			// Array subslice, array subslice, and array as_mut.
			let arr_sub = instance
				.get_typed_func::<(), u32>(&mut *store, "arr_sub")
				.unwrap();
			assert_eq!(arr_sub.call(&mut *store, ()).unwrap(), 50);

			memory.write(&mut *store, 128, &[1, 0, 2, 0, 3, 0]).unwrap();
			instance
				.get_typed_func::<(u32, u32), ()>(
					&mut *store,
					"write_array_first",
				)
				.unwrap()
				.call(&mut *store, (128, 11))
				.unwrap();
			instance
				.get_typed_func::<(u32, u32), ()>(&mut *store, "arr_sub_mut")
				.unwrap()
				.call(&mut *store, (128, 33))
				.unwrap();
			assert_eq!(read_bytes(store, memory, 128, 6), [11, 0, 2, 0, 33, 0]);
		});
	}

	/// `fill` writes every value; `copy_from` is a `memory.copy` with
	/// memmove semantics, from the same memory or another one, and traps
	/// when the lengths differ.
	#[test]
	fn slice_fill_and_copy_from_lower() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			#[memory_limits{ min_pages = 1 }]
			memory other: u32;
			func at<M: Memory>(address: M::Size, len: M::Size) -> M::*[u32] {
				ptr::slice_from_parts(intrinsics::transmute(address), len)
			}
			func fill(value: u32) { at::<M = heap>(64, 3).fill(value); }
			func copy_across() {
				local src = at::<M = other>(64, 4);
				src[0] = 1;
				src[1] = 2;
				src[2] = 3;
				src[3] = 4;
				at::<M = heap>(128, 4).copy_from(&src);
			}
			func shift_right() {
				local s = at::<M = heap>(128, 5);
				s.subslice(1, 4).copy_from(&s.subslice(0, 4));
			}
			func mismatch() { at::<M = heap>(128, 5).copy_from(&at::<M = heap>(128, 4)); }
			export {
				fill as "fill",
				copy_across as "copy_across",
				shift_right as "shift_right",
				mismatch as "mismatch",
				heap as "heap"
			}
		"#;
		let words = |bytes: Vec<u8>| -> Vec<u32> {
			bytes
				.chunks_exact(4)
				.map(|w| u32::from_le_bytes(w.try_into().unwrap()))
				.collect()
		};
		each_policy(source, |store, instance, memory| {
			let call = |store: &mut wasmtime::Store<()>, name: &str| {
				instance
					.get_typed_func::<(), ()>(&mut *store, name)
					.unwrap()
					.call(&mut *store, ())
			};
			instance
				.get_typed_func::<u32, ()>(&mut *store, "fill")
				.unwrap()
				.call(&mut *store, 9)
				.unwrap();
			assert_eq!(words(read_bytes(store, memory, 64, 16)), [9, 9, 9, 0]);

			call(store, "copy_across").unwrap();
			assert_eq!(
				words(read_bytes(store, memory, 128, 20)),
				[1, 2, 3, 4, 0]
			);
			call(store, "shift_right").unwrap();
			assert_eq!(
				words(read_bytes(store, memory, 128, 20)),
				[1, 1, 2, 3, 4]
			);
			assert!(call(store, "mismatch").is_err());
		});
	}

	/// `as_chunks` views a slice as chunks over the same bytes, with the
	/// values left over after them, and traps on a zero length;
	/// `as_flattened` gives the chunks back as one slice, from a slice of
	/// slices or of arrays, in either memory width.
	#[test]
	fn slice_as_chunks_and_as_flattened_lower() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			#[memory_limits{ min_pages = 1 }]
			memory wide: u64;
			func chunks(len: u32, chunk: u32) -> (u32, u32, u32) {
				local flat: heap::*[u16] =
					ptr::slice_from_parts(intrinsics::transmute::<From = u32, Into = heap::*u16>(64), len);
				local (&m, &rest) = flat.as_chunks(chunk);
				(m.len(), rest.len(), m.as_flattened().len())
			}
			// Writes through the chunks and the rest land in the flat slice.
			func write(chunk: u32) -> (u16, u16) {
				local flat: heap::*[u16] =
					ptr::slice_from_parts(intrinsics::transmute::<From = u32, Into = heap::*u16>(64), 12);
				flat.fill(0);
				// TODO(borrow-bindings 5.3): `&mut` results instead.
				local (m, rest): (heap::*[[u16]], heap::*[u16]) =
					intrinsics::transmute_copy(&flat.as_chunks(chunk));
				m[1][2] = 100;
				local flattened: heap::*[u16] =
					intrinsics::transmute_copy(&m.as_flattened());
				flattened[0] = 5;
				if (rest.len() != 0) { rest[rest.len() - 1] = 7 };
				(flat[chunk + 2] + flat[0], flat[11])
			}
			func arrays() -> (u32, u8) {
				local &a: heap::*[[u8; 3]; 2] = [[1, 2, 3], [4, 5, 6]];
				local &f = a.as_flattened();
				(f.len(), f[4])
			}
			func wide_rows() -> (u64, u64, i64) {
				local flat: wide::*[i64] =
					ptr::slice_from_parts(intrinsics::transmute::<From = u64, Into = wide::*i64>(64), 6);
				flat.fill(3);
				// TODO(borrow-bindings 5.3): a `&mut` result instead.
				local (m, _): (wide::*[[i64]], wide::*[i64]) =
					intrinsics::transmute_copy(&flat.as_chunks(3));
				m[1][0] = 10;
				(m.len(), m[1].&.len(), m.as_flattened()[3])
			}
			export {
				chunks as "chunks",
				write as "write",
				arrays as "arrays",
				wide_rows as "wide_rows",
				heap as "heap"
			}
		"#;
		each_policy(source, |store, instance, _| {
			let chunks = instance
				.get_typed_func::<(u32, u32), (u32, u32, u32)>(
					&mut *store,
					"chunks",
				)
				.unwrap();
			assert_eq!(chunks.call(&mut *store, (12, 4)).unwrap(), (3, 0, 12));
			assert_eq!(chunks.call(&mut *store, (12, 5)).unwrap(), (2, 2, 10));
			assert_eq!(chunks.call(&mut *store, (12, 12)).unwrap(), (1, 0, 12));
			assert_eq!(chunks.call(&mut *store, (5, 12)).unwrap(), (0, 5, 0));
			assert_eq!(chunks.call(&mut *store, (0, 3)).unwrap(), (0, 0, 0));
			assert!(chunks.call(&mut *store, (12, 0)).is_err());
			assert!(chunks.call(&mut *store, (0, 0)).is_err());

			let write = instance
				.get_typed_func::<u32, (u32, u32)>(&mut *store, "write")
				.unwrap();
			assert_eq!(write.call(&mut *store, 3).unwrap(), (105, 0));
			assert_eq!(write.call(&mut *store, 4).unwrap(), (105, 0));
			// 12 = 2 * 5 + 2: the rest is indices 10 and 11.
			assert_eq!(write.call(&mut *store, 5).unwrap(), (105, 7));

			let arrays = instance
				.get_typed_func::<(), (u32, u32)>(&mut *store, "arrays")
				.unwrap();
			assert_eq!(arrays.call(&mut *store, ()).unwrap(), (6, 5));

			let wide_rows = instance
				.get_typed_func::<(), (u64, u64, i64)>(&mut *store, "wide_rows")
				.unwrap();
			assert_eq!(wide_rows.call(&mut *store, ()).unwrap(), (2, 3, 10));
		});
	}

	/// Generic code over `Integer` starts from a literal and reads a layout
	/// from `Sized`, and `%` works on any `PointerSize`.
	#[test]
	fn integer_is_sized_and_pointer_size_has_rem() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			func sum<M: Memory, T: Integer>(&s: M::*[T]) -> T {
				loop (acc: T = 0, i: M::Size = 0) {
					if (i == s.len()) { break acc };
					(acc + s[i], i + 1)
				}
			}
			func rem<S: PointerSize>(a: S, b: S) -> S { a % b }
			func run() -> (i8, u64, u32, u64) {
				local &bytes: heap::*[i8] = [1, 2, 3];
				local &wides: heap::*[u64] = [10, 20];
				(sum(bytes), sum(wides), rem::<S = u32>(17, 5), rem::<S = u64>(17, 5))
			}
			export { run as "run", heap as "heap" }
		"#;
		each_policy(source, |store, instance, _| {
			let run = instance
				.get_typed_func::<(), (i32, u64, u32, u64)>(&mut *store, "run")
				.unwrap();
			assert_eq!(run.call(&mut *store, ()).unwrap(), (6, 30, 2, 2));
		});
	}

	/// In a 64-bit memory a length is a `u64`, and so is an address.
	#[test]
	fn a_wide_slice_has_a_64_bit_length() {
		let source = r#"
			memory heap: u32;
			memory wide: u64;
			func len(s: wide::*[u8]) -> u64 { s.len() }
			func array_len() -> u64 {
				local &a: wide::*[u8; 5] = "hello";
				a.len()
			}
			func first() -> u8 {
				local &a: wide::*[u8; 5] = "hello";
				a.as_slice().first().*
			}
			export {
				len as "len", array_len as "array_len", first as "first",
				heap as "heap"
			}
		"#;
		each_policy(source, |store, instance, _| {
			let len = instance
				.get_typed_func::<(u64, u64), u64>(&mut *store, "len")
				.unwrap();
			assert_eq!(len.call(&mut *store, (0, 1 << 40)).unwrap(), 1 << 40);
			let array_len = instance
				.get_typed_func::<(), u64>(&mut *store, "array_len")
				.unwrap();
			assert_eq!(array_len.call(&mut *store, ()).unwrap(), 5);
			let first = instance
				.get_typed_func::<(), u32>(&mut *store, "first")
				.unwrap();
			assert_eq!(first.call(&mut *store, ()).unwrap(), u32::from(b'h'));
		});
	}

	/// A field of a pointer goes through it (`p.f` is `p.*.f`), so a path
	/// through several stored pointers is the same loads written either
	/// way: each pointer is loaded at its field's offset, and the fields
	/// after it are the next load's offset. A write, a compound write and
	/// `.&` go through the last pointer, whose ownership decides the write.
	#[test]
	fn nested_loads_through_pointers_match_their_explicit_form() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			#[fixed_order]
			struct C(pad: u32, mut z: u32);
			#[fixed_order]
			struct B(w: u32, c: C, next: heap::*C);
			#[fixed_order]
			struct A(tag: u32, y: heap::*B);
			#[fixed_order]
			struct D(pad: u32, e: heap::*C);
			func explicit(x: heap::*A) -> u32 { x.*.y.*.next.*.z }
			func implicit(x: heap::*A) -> u32 { x.y.next.z }
			func inner_explicit(x: heap::*A) -> u32 { x.*.y.*.c.z }
			func inner(x: heap::*A) -> u32 { x.y.c.z }
			func address(&x: heap::*A) -> &{x} heap::*u32 { x.y.next.z.& }
			func write(d: heap::*D, v: u32) { d.e.z = v; }
			func bump(d: heap::*D) { d.e.z += 1; }
			export {
				explicit as "explicit", implicit as "implicit",
				inner_explicit as "inner_explicit", inner as "inner",
				address as "address", write as "write", bump as "bump",
				heap as "heap"
			}
		"#;
		each_policy(source, |store, instance, memory| {
			let word = |store: &mut wasmtime::Store<()>, at: usize, v: u32| {
				memory.write(&mut *store, at, &v.to_le_bytes()).unwrap();
			};
			// A at 0, its `y` at 4; B at 16, its `c.z` at 24 and `next` at
			// 28; C at 48, its `z` at 52; D at 64, its `e` at 68.
			word(store, 4, 16);
			word(store, 24, 111);
			word(store, 28, 48);
			word(store, 52, 222);
			word(store, 68, 48);
			let read = |store: &mut wasmtime::Store<()>, name| {
				instance
					.get_typed_func::<u32, u32>(&mut *store, name)
					.unwrap()
					.call(&mut *store, 0)
					.unwrap()
			};
			assert_eq!(read(store, "explicit"), 222);
			assert_eq!(read(store, "implicit"), 222);
			assert_eq!(read(store, "inner_explicit"), 111);
			assert_eq!(read(store, "inner"), 111);
			assert_eq!(read(store, "address"), 52);
			let write = instance
				.get_typed_func::<(u32, u32), ()>(&mut *store, "write")
				.unwrap();
			write.call(&mut *store, (64, 7)).unwrap();
			assert_eq!(read(store, "implicit"), 7);
			let bump = instance
				.get_typed_func::<u32, ()>(&mut *store, "bump")
				.unwrap();
			bump.call(&mut *store, 64).unwrap();
			assert_eq!(read(store, "explicit"), 8);
		});
	}

	/// An array field is indexed in place: its address is the field's,
	/// past the pointer it is reached through, and an element is checked
	/// against the array's length. A field after the array is past its
	/// bytes, and an array of structs holding arrays strides by the
	/// struct's size.
	#[test]
	fn an_array_field_is_indexed_in_place() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			#[fixed_order]
			struct Header(len: u8, mut data: [u16; 3], tail: u32);
			func get(h: heap::*Header, i: u32) -> u16 { h.data[i] }
			func tail(h: heap::*Header) -> u32 { h.tail }
			func set(h: heap::*Header, i: u32, v: u16) { h.data[i] = v; }
			func bump(h: heap::*Header, i: u32) { h.data[i] += 1; }
			func count(h: heap::*Header) -> u32 { h.data.&.len() }
			func address(&h: heap::*Header) -> &{h} heap::*[u16; 3] { h.data.& }
			func nth(hs: heap::*[Header], i: u32, j: u32) -> u16 {
				hs[i].data[j]
			}
			export {
				get as "get", tail as "tail", set as "set", bump as "bump",
				count as "count", address as "address", nth as "nth",
				heap as "heap"
			}
		"#;
		each_policy(source, |store, instance, memory| {
			// A Header at 16: `len` at 16, `data` at 18, `tail` at 24; a
			// second one at 28.
			memory.write(&mut *store, 24, &9u32.to_le_bytes()).unwrap();
			let set = instance
				.get_typed_func::<(u32, u32, u32), ()>(&mut *store, "set")
				.unwrap();
			let get = instance
				.get_typed_func::<(u32, u32), u32>(&mut *store, "get")
				.unwrap();
			for i in 0..3 {
				set.call(&mut *store, (16, i, 100 + i)).unwrap();
			}
			assert_eq!(
				read_bytes(store, memory, 18, 6),
				[100, 0, 101, 0, 102, 0]
			);
			assert_eq!(get.call(&mut *store, (16, 2)).unwrap(), 102);
			assert!(get.call(&mut *store, (16, 3)).is_err());
			assert!(set.call(&mut *store, (16, 3, 0)).is_err());
			let tail = instance
				.get_typed_func::<u32, u32>(&mut *store, "tail")
				.unwrap();
			assert_eq!(tail.call(&mut *store, 16).unwrap(), 9);
			instance
				.get_typed_func::<(u32, u32), ()>(&mut *store, "bump")
				.unwrap()
				.call(&mut *store, (16, 1))
				.unwrap();
			assert_eq!(get.call(&mut *store, (16, 1)).unwrap(), 102);
			let unary = |store: &mut wasmtime::Store<()>, name| {
				instance
					.get_typed_func::<u32, u32>(&mut *store, name)
					.unwrap()
					.call(&mut *store, 16)
					.unwrap()
			};
			assert_eq!(unary(store, "count"), 3);
			assert_eq!(unary(store, "address"), 18);
			// The second Header's `data[2]`, at 28 + 2 + 4.
			memory.write(&mut *store, 34, &[7, 0]).unwrap();
			let nth = instance
				.get_typed_func::<(u32, u32, u32, u32), u32>(&mut *store, "nth")
				.unwrap();
			assert_eq!(nth.call(&mut *store, (16, 2, 1, 2)).unwrap(), 7);
			assert!(nth.call(&mut *store, (16, 2, 1, 3)).is_err());
			assert!(nth.call(&mut *store, (16, 2, 2, 0)).is_err());
		});
	}

	/// An array inside static data is written inline: a nested literal, a
	/// string, a repeat of an array and a constant holding data each give
	/// their elements' bytes in place, and are indexed in place.
	#[test]
	fn nested_arrays_are_static_data_written_inline() {
		let source = r#"
			memory heap: u32;
			const ROW: [u16; 2] = [7, 8];
			func grid() -> &{static} heap::*[[u16; 2]] { [[1, 2], [3, 4], ROW] }
			func at(i: u32, j: u32) -> u16 { grid()[i][j] }
			func words() -> &{static} heap::*[[u8; 3]; 2] { ["abc", "xyz"] }
			func fives() -> &{static} heap::*[[u8; 2]] { [[5; 2]; 3] }
			export {
				grid as "grid", at as "at", words as "words", fives as "fives",
				heap as "heap"
			}
		"#;
		each_policy(source, |store, instance, memory| {
			let (address, len) = slice_result(store, instance, "grid");
			assert_eq!(len, 3);
			assert_eq!(
				read_bytes(store, memory, address, 12),
				[1, 0, 2, 0, 3, 0, 4, 0, 7, 0, 8, 0]
			);
			let at = instance
				.get_typed_func::<(u32, u32), u32>(&mut *store, "at")
				.unwrap();
			assert_eq!(at.call(&mut *store, (2, 1)).unwrap(), 8);
			assert!(at.call(&mut *store, (1, 2)).is_err());
			let words = instance
				.get_typed_func::<(), u32>(&mut *store, "words")
				.unwrap()
				.call(&mut *store, ())
				.unwrap();
			assert_eq!(read_bytes(store, memory, words.into(), 6), b"abcxyz");
			let (address, len) = slice_result(store, instance, "fives");
			assert_eq!(len, 3);
			assert_eq!(read_bytes(store, memory, address, 6), [5; 6]);
		});
	}

	/// The free function `name` of the program.
	fn free_function(
		sema: &Semantics,
		strings: &StringInterner,
		name: &str,
	) -> FunctionIdx {
		let symbol = strings.get(name).unwrap();
		let position = sema
			.decls
			.functions
			.iter()
			.position(|function| {
				sema.decls.item(function.loc).name.inner == symbol
					&& matches!(function.owner, MemberOwner::Free)
			})
			.unwrap_or_else(|| panic!("expected a function `{name}`"));
		FunctionIdx::new(u32::try_from(position).unwrap())
	}

	#[test]
	fn semantics_answers_queries_after_checking_and_after_lowering() {
		let source = r#"
			trait Container {
				type Item;
			}

			struct Bag();

			impl Bag: Container {
				type Item = u32;
			}

			const WIDTH: u32 = 2 + 3;

			func take(x: <Bag as Container>::Item) -> u32 {
				x + WIDTH
			}

			export {
				take as "take"
			}
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mut sema = crate::tir::check(&graph, &mut strings);
		let reported = sema.diagnostics().len();
		let take = free_function(&sema, &strings, "take");
		let signature = &sema.functions[usize::from(take)];
		let env = sema.assumption_envs.normalized(signature.generic_params);
		let item = sema.types.list(signature.param_types().in_own_frame())[0];
		assert!(sema.types.has_projection(item));
		let symbol = strings.get("WIDTH").unwrap();
		let width = ConstIdx::new(
			u32::try_from(
				sema.decls
					.constants
					.iter()
					.position(|constant| {
						sema.decls.item(constant.loc).name.inner == symbol
					})
					.unwrap(),
			)
			.unwrap(),
		);
		let query = |sema: &mut Semantics| {
			let item = sema
				.normalize(
					&strings,
					env,
					item,
					NormalizationDepth::Deep,
					RewriteMode::TypesAndValues,
				)
				.unwrap();
			let Ok(width) = sema.const_value(&strings, width) else {
				panic!("`WIDTH` must evaluate")
			};
			let width = width.to_vec();
			(item, width)
		};

		let (checked_item, checked_width) = query(&mut sema);
		assert_eq!(checked_item, TypeIndex::U32);
		assert_eq!(checked_width.len(), 1);
		assert_eq!(checked_width[0].val, Val::I32(5));
		let cached = sema.solver.normalized.len();

		let mut first = crate::tir::lower(&mut sema, &strings).unwrap();
		assert_eq!(query(&mut sema), (checked_item, checked_width.clone()));
		assert!(sema.solver.normalized.len() >= cached);

		// Lowering again reads the same state and adds nothing to it.
		let mut second = crate::tir::lower(&mut sema, &strings).unwrap();
		assert_eq!(query(&mut sema), (checked_item, checked_width));
		assert_eq!(sema.diagnostics().len(), reported);
		let encode = |mir: &mut mir::MIR| {
			crate::backend::emit(mir, &strings, None).unwrap().encode()
		};
		assert_eq!(encode(&mut first), encode(&mut second));
	}

	#[test]
	fn an_erroneous_program_keeps_its_declarations_references_and_bodies() {
		let source = r#"
			struct Point(x: u32, y: u32);

			func broken(p: Point) -> u32 {
				local sum = p.x + p.y;
				sum + missing
			}

			func fine(p: Point) -> u32 {
				p.x
			}
		"#;
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph =
			crate::tir::signatures::tests::source_graph(source, &mut strings);
		let mut sema = crate::tir::check(&graph, &mut strings);
		let reported = sema.diagnostics().len();
		assert!(sema.diagnostics().has_errors());
		assert!(crate::tir::lower(&mut sema, &strings).is_err());
		assert_eq!(sema.diagnostics().len(), reported);

		let broken = free_function(&sema, &strings, "broken");
		let fine = free_function(&sema, &strings, "fine");
		for function in [broken, fine] {
			let params = sema.types.list(
				sema.functions[usize::from(function)]
					.param_types()
					.as_written(),
			);
			assert!(matches!(
				sema.types.resolve(params[0]),
				Type::Struct { .. }
			));
		}

		let body = |function: FunctionIdx| {
			sema.body(
				sema.function_implementations[usize::from(function)]
					.body()
					.expect("a function with a block has a body"),
			)
		};
		let sum = strings.get("sum").unwrap();
		assert!(
			body(broken)
				.locals()
				.iter()
				.any(|local| local.name.inner == sum
					&& local.ty == TypeIndex::U32)
		);
		let fine_body = body(fine);
		assert_eq!(fine_body.ty(fine_body.root()), TypeIndex::U32);

		let resolutions = sema.resolutions.references();
		let locals_of_broken = sema
			.resolutions
			.references()
			.filter(|reference| {
				matches!(
					reference,
					Reference::Local {
						owner: BodyOwner::Function(owner),
						..
					} if *owner == broken
				)
			})
			.count();
		// `p` twice and `sum` once; `missing` resolved to nothing.
		assert_eq!(locals_of_broken, 3);
		assert!(
			resolutions
				.into_iter()
				.any(|reference| matches!(reference, Reference::Field { .. }))
		);
	}

	fn emit_manifest_wasm(files: &[(&str, &str)]) -> (mir::MIR, Vec<u8>) {
		let mut strings = crate::symbols::Keyword::create_interner();
		let workspace = crate::vfs::VirtualFileSource::new(
			files
				.iter()
				.map(|(path, source)| {
					(crate::vfs::AbsolutePath::new(*path), source.to_string())
				})
				.collect(),
		);
		let unit = crate::vfs::open_manifest(
			crate::vfs::AbsolutePath::new("/app"),
			&workspace,
			&mut strings,
		)
		.expect("manifest test graph must load cleanly");
		let mut sema = crate::tir::check(&unit, &mut strings);
		assert!(
			!sema.diagnostics().has_errors(),
			"unexpected check errors: {:#?}",
			sema.diagnostics()
		);
		let mut mir =
			crate::tir::lower(&mut sema, &strings).unwrap_or_else(|()| {
				panic!("lowering failed: {:#?}", sema.diagnostics())
			});
		let bytes = crate::backend::emit(&mut mir, &strings, None)
			.expect("lowered MIR must encode")
			.encode();
		(mir, bytes)
	}

	/// A package's constant over its parameters, used under a clause, takes
	/// each instance's value.
	#[test]
	fn a_package_constant_under_a_clause_is_read_per_instance() {
		let (_, bytes) = emit_manifest_wasm(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "sized": { "type": "local", "path": "../sized" } }
				}"#,
			),
			("/sized/wx.json", r#"{ "entry": "main.wx" }"#),
			(
				"/sized/main.wx",
				r#"
				package type T: Sized;
				pub const SCALED: int = T::SIZE * 100;
				pub func scaled() -> u32 where (const SCALED: u32) { SCALED }
				"#,
			),
			(
				"/app/main.wx",
				r#"
				use package("sized")::<T = u8> as small;
				use package("sized")::<T = u64> as large;
				func run() -> u32 { small::scaled() + large::scaled() * 1000 }
				export { run }
				"#,
			),
		]);
		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes)
			.expect("lowered module must be valid Wasm");
		let mut store = wasmtime::Store::new(&engine, ());
		let instance = wasmtime::Instance::new(&mut store, &module, &[])
			.expect("module must instantiate");
		let run = instance
			.get_typed_func::<(), u32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 100 + 800 * 1000);
	}

	#[test]
	fn parameterized_package_distinct_and_shared_globals_and_memories() {
		let (mir, bytes) = emit_manifest_wasm(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "counter": { "type": "local", "path": "../counter" } }
				}"#,
			),
			("/counter/wx.json", r#"{ "entry": "main.wx" }"#),
			(
				"/counter/main.wx",
				r#"
				package const INIT: i32;
				package const STEP: i32;

				global mut count: i32 = INIT;

				#[memory_limits{ min_pages = 1 }]
				memory scratch: u32;

				pub const BASE: i32 = INIT + STEP;

				pub func bump() -> i32 {
					count.set(count.get() + STEP);
					count.get()
				}

				pub func store(v: u32) {
					local p: scratch::*u32 = intrinsics::transmute(0: u32);
					p.* = v;
				}

				pub func load() -> u32 {
					local p: scratch::*u32 = intrinsics::transmute(0: u32);
					p.*
				}
				"#,
			),
			(
				"/app/main.wx",
				r#"
				use package("counter")::<INIT = 10, STEP = 3> as a;
				use package("counter")::<INIT = 10, STEP = 3> as a2;
				use package("counter")::<INIT = 100, STEP = 7> as b;

				func bump_a() -> i32 { a::bump() }
				func bump_a2() -> i32 { a2::bump() }
				func bump_b() -> i32 { b::bump() }
				func base_sum() -> i32 { a::BASE + b::BASE }
				func test_memories() -> u32 {
					a::store(42);
					b::store(99);
					a2::load() * 1000 + b::load()
				}

				export { bump_a, bump_a2, bump_b, base_sum, test_memories }
				"#,
			),
		]);

		// Equal instances `a` and `a2` share one global and one memory; `b` gets its own.
		assert_eq!(mir.globals.len(), 2);
		assert_eq!(mir.memories.len(), 2);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes)
			.expect("lowered module must be valid Wasm");
		let mut store = wasmtime::Store::new(&engine, ());
		let instance = wasmtime::Instance::new(&mut store, &module, &[])
			.expect("module must instantiate");

		let bump_a = instance
			.get_typed_func::<(), i32>(&mut store, "bump_a")
			.unwrap();
		let bump_a2 = instance
			.get_typed_func::<(), i32>(&mut store, "bump_a2")
			.unwrap();
		let bump_b = instance
			.get_typed_func::<(), i32>(&mut store, "bump_b")
			.unwrap();
		let base_sum = instance
			.get_typed_func::<(), i32>(&mut store, "base_sum")
			.unwrap();
		let test_memories = instance
			.get_typed_func::<(), u32>(&mut store, "test_memories")
			.unwrap();

		assert_eq!(bump_a.call(&mut store, ()).unwrap(), 13);
		assert_eq!(bump_a2.call(&mut store, ()).unwrap(), 16);
		assert_eq!(bump_b.call(&mut store, ()).unwrap(), 107);
		assert_eq!(base_sum.call(&mut store, ()).unwrap(), 120);
		assert_eq!(test_memories.call(&mut store, ()).unwrap(), 42099);
	}

	#[test]
	fn parameterized_package_memory_param_static_data_and_data_end() {
		let (_, bytes) = emit_manifest_wasm(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "buf": { "type": "local", "path": "../buf" } }
				}"#,
			),
			("/buf/wx.json", r#"{ "entry": "main.wx" }"#),
			(
				"/buf/main.wx",
				r#"
				package type M: Memory::{ Size == u32 };
				package const TAG: u8;

				const GREETING: M::*[u8] = "hi";
				global end_ptr: M::*u8 = M::DATA_END;

				pub func first_byte_plus_tag() -> u8 {
					GREETING[0] + TAG
				}

				pub func data_end_matches_global() -> u32 {
					local a: u32 = intrinsics::transmute(M::DATA_END);
					local b: u32 = intrinsics::transmute(end_ptr.get());
					if (a == b && a >= 2) { 1 } else { 0 }
				}
				"#,
			),
			(
				"/app/main.wx",
				r#"
				#[memory_limits{ min_pages = 1 }]
				memory mem_a: u32;
				#[memory_limits{ min_pages = 1 }]
				memory mem_b: u32;

				use package("buf")::<M = mem_a, TAG = 1> as a;
				use package("buf")::<M = mem_b, TAG = 2> as b;

				func byte_a() -> u8 { a::first_byte_plus_tag() }
				func byte_b() -> u8 { b::first_byte_plus_tag() }
				func end_ok() -> u32 {
					a::data_end_matches_global() + b::data_end_matches_global()
				}

				export { byte_a, byte_b, end_ok }
				"#,
			),
		]);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes)
			.expect("lowered module must be valid Wasm");
		let mut store = wasmtime::Store::new(&engine, ());
		let instance = wasmtime::Instance::new(&mut store, &module, &[])
			.expect("module must instantiate");
		let byte_a = instance
			.get_typed_func::<(), u32>(&mut store, "byte_a")
			.unwrap();
		let byte_b = instance
			.get_typed_func::<(), u32>(&mut store, "byte_b")
			.unwrap();
		let end_ok = instance
			.get_typed_func::<(), u32>(&mut store, "end_ok")
			.unwrap();
		assert_eq!(byte_a.call(&mut store, ()).unwrap(), u32::from(b'h') + 1);
		assert_eq!(byte_b.call(&mut store, ()).unwrap(), u32::from(b'h') + 2);
		assert_eq!(end_ok.call(&mut store, ()).unwrap(), 2);
	}

	#[test]
	fn parameterized_package_applied_traits_defaults_and_foreign_impls() {
		let (_, bytes) = emit_manifest_wasm(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "ops": { "type": "local", "path": "../ops" } }
				}"#,
			),
			("/ops/wx.json", r#"{ "entry": "main.wx" }"#),
			(
				"/ops/main.wx",
				r#"
				package const FACTOR: i32;

				pub trait Scale: StackValue {
					const UNIT: i32 = FACTOR;
					func scale(self: Self) -> i32;
					func doubled(self: Self) -> i32 { self.scale() * 2 }
				}

				pub struct Val(pub v: i32);

				impl Val: Scale {
					func scale(self: Self) -> i32 { self.v * FACTOR }
				}

				impl i32: Scale {
					func scale(self: Self) -> i32 { self + FACTOR }
				}

				pub func apply<T: Scale>(x: T) -> i32 {
					x.doubled() + T::UNIT
				}
				"#,
			),
			(
				"/app/main.wx",
				r#"
				use package("ops")::<FACTOR = 3> as a;
				use package("ops")::<FACTOR = 10> as b;

				struct Local(v: i32);
				impl Local: a::Scale {
					func scale(self: Self) -> i32 { self.v + 1 }
				}

				func val_a() -> i32 { a::apply(a::Val(5)) }
				func val_b() -> i32 { b::apply(b::Val(5)) }
				func int_a() -> i32 { a::apply(5: i32) }
				func int_b() -> i32 { b::apply(5: i32) }
				func local_a() -> i32 { a::apply(Local(7)) }

				export { val_a, val_b, int_a, int_b, local_a }
				"#,
			),
		]);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes)
			.expect("lowered module must be valid Wasm");
		let mut store = wasmtime::Store::new(&engine, ());
		let instance = wasmtime::Instance::new(&mut store, &module, &[])
			.expect("module must instantiate");

		let call = |store: &mut wasmtime::Store<()>, name: &str| {
			instance
				.get_typed_func::<(), i32>(&mut *store, name)
				.unwrap()
				.call(&mut *store, ())
				.unwrap()
		};
		assert_eq!(call(&mut store, "val_a"), 33);
		assert_eq!(call(&mut store, "val_b"), 110);
		assert_eq!(call(&mut store, "int_a"), 19);
		assert_eq!(call(&mut store, "int_b"), 40);
		assert_eq!(call(&mut store, "local_a"), 19);
	}

	/// A constant of a supertrait from another package is read with the
	/// package arguments the bound gives that package, not the package's own
	/// parameters, which name nothing in the caller's scope.
	#[test]
	fn a_supertraits_constant_uses_the_package_arguments_of_the_bound() {
		let (_, bytes) = emit_manifest_wasm(&[
			(
				"/app/wx.json",
				r#"{ "entry": "main.wx", "dependencies": {
					"base": { "type": "local", "path": "../base" }
				} }"#,
			),
			("/base/wx.json", r#"{ "entry": "main.wx" }"#),
			(
				"/base/main.wx",
				r#"
				package type M: Sized;
				pub trait Base { const N: int; }
				"#,
			),
			(
				"/app/main.wx",
				r#"
				use package("base")::<M = u32> as b;

				trait Sub: b::Base {}
				struct S();
				impl S: b::Base { const N: int = 5; }
				impl S: Sub {}

				func get<C: Sub::{ const N: u32 }>() -> u32 { C::N }
				func run() -> u32 { get::<C = S>() }
				export run;
				"#,
			),
		]);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes)
			.expect("lowered module must be valid Wasm");
		let mut store = wasmtime::Store::new(&engine, ());
		let instance = wasmtime::Instance::new(&mut store, &module, &[])
			.expect("module must instantiate");
		let run = instance
			.get_typed_func::<(), u32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 5);
	}

	#[test]
	fn parameterized_package_equal_named_arguments_share_nominal_types() {
		let (mir, bytes) = emit_manifest_wasm(&[
			(
				"/app/wx.json",
				r#"{ "entry": "main.wx", "dependencies": {
					"dep": { "type": "local", "path": "../dep" }
				} }"#,
			),
			("/dep/wx.json", r#"{ "entry": "main.wx" }"#),
			(
				"/dep/main.wx",
				r#"
				package const N: u32;
				pub enum Flag(value: u8) { On = 1 }
				#[memory_limits{ min_pages = 1 }]
				pub memory heap: u32;
				pub global state: u32 = N;
				"#,
			),
			(
				"/app/main.wx",
				r#"
				const FOUR: u32 = 2 + 2;
				use package("dep")::<N = 4> as a;
				use package("dep")::<N = FOUR> as b;

				func read(p: b::heap::*u32, g: b::state, flag: b::Flag) -> u32 {
					p.* + g.get() + match (flag) {
						b::Flag::On => 1,
						_ => 0,
					}
				}
				func run() -> u32 {
					local p: a::heap::*u32 = intrinsics::transmute(0: u32);
					p.* = 42;
					read(p, a::state, a::Flag::On)
				}
				export run;
				"#,
			),
		]);
		assert_eq!(mir.memories.len(), 1);
		assert_eq!(mir.globals.len(), 1);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes)
			.expect("lowered module must be valid Wasm");
		let mut store = wasmtime::Store::new(&engine, ());
		let instance = wasmtime::Instance::new(&mut store, &module, &[])
			.expect("module must instantiate");
		let run = instance
			.get_typed_func::<(), u32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 47);
	}

	#[test]
	fn wide_package_arguments_compose_with_an_items_own_arguments() {
		let (_, bytes) = emit_manifest_wasm(&[
			(
				"/app/wx.json",
				r#"{ "entry": "main.wx", "dependencies": {
					"leaf": { "type": "local", "path": "../leaf" },
					"mid": { "type": "local", "path": "../mid" }
				} }"#,
			),
			(
				"/mid/wx.json",
				r#"{ "entry": "main.wx", "dependencies": {
					"leaf": { "type": "local", "path": "../leaf" }
				} }"#,
			),
			("/leaf/wx.json", r#"{ "entry": "main.wx" }"#),
			(
				"/leaf/main.wx",
				r#"
				package type T: StackValue;
				package const A: u32;
				package const B: u32;
				package const C: u32;
				package const D: u32;
				package const E: u32;
				pub struct Wrap<U>(pub value: U, pub tag: T);
				pub func id<U: StackValue>(value: U) -> U { value }
				pub func sum() -> u32 {
					A * 10000 + B * 1000 + C * 100 + D * 10 + E
				}
				"#,
			),
			(
				"/mid/main.wx",
				r#"
				package type T: StackValue;
				package const A: u32;
				package const B: u32;
				package const C: u32;
				package const D: u32;
				package const E: u32;
				pub use package("leaf")::<T = T, A = A, B = B,
					C = C, D = D, E = E,> as inner;
				"#,
			),
			(
				"/app/main.wx",
				r#"
				const ONE: u32 = 1;
				const TWO: u32 = 2;
				const THREE: u32 = 3;
				const FOUR: u32 = 4;
				const FIVE: u32 = 5;
				use package("mid")::<E = FIVE, D = FOUR, C = THREE,
					B = TWO, A = ONE, T = u32,> as mid;
				use package("leaf")::<T = u32, A = 1, B = 2,
					C = 3, D = 4, E = 5,> as direct;
				func run() -> u32 {
					local x: mid::inner::Wrap<u32> = mid::inner::Wrap(7, 11);
					local y: direct::Wrap<u32> = direct::id(x);
					y.value + y.tag + direct::sum() + mid::inner::sum()
				}
				export run;
				"#,
			),
		]);
		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes)
			.expect("lowered module must be valid Wasm");
		let mut store = wasmtime::Store::new(&engine, ());
		let instance = wasmtime::Instance::new(&mut store, &module, &[])
			.expect("module must instantiate");
		let run = instance
			.get_typed_func::<(), u32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 24708);
	}

	#[test]
	fn parameterized_package_diamond_reexport_and_enum_pattern() {
		let (_, bytes) = emit_manifest_wasm(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": {
						"leaf": { "type": "local", "path": "../leaf" },
						"mid": { "type": "local", "path": "../mid" }
					}
				}"#,
			),
			(
				"/mid/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": {
						"leaf": { "type": "local", "path": "../leaf" }
					}
				}"#,
			),
			("/leaf/wx.json", r#"{ "entry": "main.wx" }"#),
			(
				"/leaf/main.wx",
				r#"
				package const N: u32;

				pub enum Mode(value: u8) { Off = 0, On = 1 }
				pub struct Token(pub mode: Mode, pub val: u32);

				pub func make(m: Mode) -> Token { Token(m, N) }
				"#,
			),
			(
				"/mid/main.wx",
				r#"
				package const K: u32;
				pub use package("leaf")::<N = K> as inner;

				pub func inspect(t: inner::Token) -> u32 {
					match (t.mode) {
						inner::Mode::On => t.val + 1,
						inner::Mode::Off => 0,
						_ => 99,
					}
				}
				"#,
			),
			(
				"/app/main.wx",
				r#"
				use package("leaf")::<N = 40> as direct;
				use package("mid")::<K = 40> as m;

				func on_val() -> u32 { m::inspect(direct::make(direct::Mode::On)) }
				func off_val() -> u32 { m::inspect(direct::make(direct::Mode::Off)) }

				export { on_val, off_val }
				"#,
			),
		]);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes)
			.expect("lowered module must be valid Wasm");
		let mut store = wasmtime::Store::new(&engine, ());
		let instance = wasmtime::Instance::new(&mut store, &module, &[])
			.expect("module must instantiate");
		let on_val = instance
			.get_typed_func::<(), u32>(&mut store, "on_val")
			.unwrap();
		let off_val = instance
			.get_typed_func::<(), u32>(&mut store, "off_val")
			.unwrap();
		assert_eq!(on_val.call(&mut store, ()).unwrap(), 41);
		assert_eq!(off_val.call(&mut store, ()).unwrap(), 0);
	}

	#[test]
	fn sized_constants_in_consts_arrays_layout_and_raw_ptr() {
		let source = r#"
			memory heap: u32;
			struct Pair(a: u8, b: u64);
			const PAIR_BYTES: int = <Pair as Sized>::SIZE;
			const PAIR_ALIGN: u32 = <Pair as Sized>::ALIGN;
			const BUF: [u8; PAIR_BYTES] = [0; PAIR_BYTES];

			func layout_check() -> u32 {
				local l = Layout::<Mem = heap>::of::<T = Pair>();
				local a = Layout::<Mem = heap>::array::<T = Pair>(3);
				l.size() * 1000 + l.align() * 100 + a.size()
			}
			func raw_ptr_step() -> u32 {
				local p = ptr::RawPtr::<Mem = heap, T = Pair>::from_addr(32);
				p.add(2).sub(1).addr()
			}
			func buf_len() -> u32 {
				local &r: heap::*[u8; PAIR_BYTES] = BUF;
				r.len() * 10 + PAIR_ALIGN
			}
			export {
				layout_check as "layout_check",
				raw_ptr_step as "raw_ptr_step",
				buf_len as "buf_len",
				heap as "heap",
			}
		"#;
		each_policy(source, |store, instance, _| {
			let call = |store: &mut wasmtime::Store<()>, name: &str| {
				instance
					.get_typed_func::<(), u32>(&mut *store, name)
					.unwrap()
					.call(&mut *store, ())
					.unwrap()
			};
			// Pair: size 16, align 8; array(3): size 48
			assert_eq!(call(store, "layout_check"), 16 * 1000 + 8 * 100 + 48);
			// 32 + 2*16 - 1*16 = 48
			assert_eq!(call(store, "raw_ptr_step"), 48);
			// BUF len = 16, PAIR_ALIGN = 8
			assert_eq!(call(store, "buf_len"), 16 * 10 + 8);
		});
	}

	#[test]
	fn constructors_and_patterns_through_aliases_and_bare_const_args_execute() {
		let source = r#"
			struct Pair<A, B>(first: A, second: B);
			enum Code(pub v: u32) { Ok = 7 }

			type IntPair = Pair<i32, i32>;
			type CodeAlias = Code;

			const OFFSET: i32 = 5;
			struct Scale();
			impl Scale {
				pub const FACTOR: i32 = 3;
				pub type Boxed = Pair<i32, i32>;
				pub type CodeTy = Code;
				pub func build(x: i32) -> i32 {
					local p = Self::Boxed(x, x + 1);
					local Self::Boxed(a, b) = p;
					a + b
				}
			}

			struct Wrap<T>(v: T);
			impl<T: StackValue> Wrap<T> {
				pub type Twin = Pair<T, T>;
				pub func make_twin(a: T, b: T) -> Pair<T, T> {
					local p = Self::Twin(a, b);
					local Self::Twin(x, y) = p;
					Pair(x, y)
				}
			}

			func add_const<const N: i32>(x: i32) -> i32 { x + N }

			func generic_twin<T: StackValue>(a: T, b: T) -> Pair<T, T> {
				local p = Wrap::<T>::Twin(a, b);
				local Wrap::<T>::Twin(x, y) = p;
				Wrap::<T>::make_twin(x, y)
			}

			func run_aliases() -> i32 {
				local p = IntPair(10, 20);
				local IntPair(a, b) = p;
				local q = Scale::Boxed(a, b);
				local Scale::Boxed(c, d) = q;
				local t = generic_twin::<T = i32>(c, d);
				local Wrap::<T = i32>::Twin(e, f) = t;
				local CodeAlias(c1) = Code::Ok;
				local Scale::CodeTy(c2) = CodeAlias::Ok;
				e + f + Scale::build(4) + intrinsics::transmute(c1 + c2)
			}

			func run_consts() -> i32 {
				add_const::<N = OFFSET>(10) + add_const::<N = Scale::FACTOR>(20)
			}

			export {
				run_aliases as "run_aliases",
				run_consts as "run_consts",
			}
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let call = |store: &mut wasmtime::Store<()>, name: &str| {
				instance
					.get_typed_func::<(), i32>(&mut *store, name)
					.unwrap()
					.call(&mut *store, ())
					.unwrap()
			};
			// 10 + 20 + (4 + 5) + (7 + 7) = 53
			assert_eq!(call(&mut store, "run_aliases"), 53);
			// (10 + 5) + (20 + 3) = 38
			assert_eq!(call(&mut store, "run_consts"), 38);
		}
	}

	#[test]
	fn inferred_chains_and_locals_lower_and_execute() {
		let source = r#"
			use core::ptr::RawPtr;

			memory heap: u32;

			struct W<T>(v: T);
			impl<T: Copy> W<T>: Copy;
			impl<T: StackValue> W<T> {
				func make(v: T) -> Self { W(v) }
				func swap(self: Self, next: T) -> Self { W(next) }
				func get(self: Self) -> T { local W(v) = self; v }
			}

			func pair_sum(a: W<i32>, b: W<i32>) -> i32 {
				a.get() + b.get()
			}

			func run_infer() -> i32 {
				_ = heap.grow(1);
				local p: heap::*i32 = RawPtr::from_addr(16).add(4).as_ptr();
				p.* = 7;
				local w = W::make(10);
				local w2 = w.swap(25);
				local sum = pair_sum(w, w2);
				sum + p.*
			}

			export {
				run_infer as "run_infer",
			}
		"#;
		for policy in [None, Some(opt::inline::Policy::DEFAULT)] {
			let (mut store, instance) = instantiate_with_policy(source, policy);
			let result = instance
				.get_typed_func::<(), i32>(&mut store, "run_infer")
				.unwrap()
				.call(&mut store, ())
				.unwrap();
			// 10 + 25 + 7 = 42
			assert_eq!(result, 42);
		}
	}

	#[test]
	fn package_parameter_defaults_execute_and_share_identity() {
		let (mir, bytes) = emit_manifest_wasm(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "counter": { "type": "local", "path": "../counter" } }
				}"#,
			),
			("/counter/wx.json", r#"{ "entry": "main.wx" }"#),
			(
				"/counter/main.wx",
				r#"
				pub package const INIT: i32 = 10;
				pub package const STEP: i32 = 3;
				global mut count: i32 = INIT;
				pub func bump() -> i32 {
					count.set(count.get() + STEP);
					count.get()
				}
				"#,
			),
			(
				"/app/main.wx",
				r#"
				use package("counter") as def;
				use package("counter")::<INIT = 10, STEP = 3> as explicit;
				use package("counter")::<STEP = 5> as fast;

				func run() -> i32 {
					local a = def::bump();      // 13
					local b = explicit::bump(); // 16 (shared with def)
					local c = fast::bump();     // 15 (INIT defaults to 10, STEP = 5)
					a * 10000 + b * 100 + c
				}
				export { run }
				"#,
			),
		]);
		assert_eq!(mir.globals.len(), 2);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes)
			.expect("lowered module must be valid Wasm");
		let mut store = wasmtime::Store::new(&engine, ());
		let instance = wasmtime::Instance::new(&mut store, &module, &[])
			.expect("module must instantiate");
		let run = instance
			.get_typed_func::<(), i32>(&mut store, "run")
			.unwrap();
		assert_eq!(run.call(&mut store, ()).unwrap(), 131615);
	}

	#[test]
	fn static_placement_structs_nested_relocations_generics_and_dedup() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			#[memory_limits{ min_pages = 1 }]
			memory wide: u64;
			struct Point(x: i32, y: i32);
			struct Entry(name: wide::*String, id: u32);

			const PT: heap::*Point = static::<heap> Point(10, 20);
			global G: heap::*Entry = static::<heap> Entry(static::<wide> "add", 42);

			func place<M: Memory>() -> &{static} M::*Point {
				static::<M> Point(3, 4)
			}

			func read_const() -> i32 { PT.x + PT.y }
			func read_global_id() -> u32 { G.get().id }
			func read_global_name() -> wide::*String { intrinsics::transmute_copy(&G.get().name) }
			func addr_a() -> &{static} heap::*Point { static::<heap> Point(10, 20) }
			func addr_pt() -> &{static} heap::*Point { PT }
			func generic_sum() -> i32 {
				local &a = place::<M = heap>();
				local &b = place::<M = wide>();
				a.x + a.y + b.x + b.y
			}
			func string_bytes() -> &{static} heap::*[u8; 5] {
				static::<heap> "hello"
			}
			export {
				read_const as "read_const",
				read_global_id as "read_global_id",
				read_global_name as "read_global_name",
				addr_a as "addr_a",
				addr_pt as "addr_pt",
				generic_sum as "generic_sum",
				string_bytes as "string_bytes",
				heap as "heap",
				wide as "wide",
			}
		"#;
		each_policy(source, |store, instance, memory| {
			let read_const = instance
				.get_typed_func::<(), i32>(&mut *store, "read_const")
				.unwrap()
				.call(&mut *store, ())
				.unwrap();
			assert_eq!(read_const, 30);

			let read_global_id = instance
				.get_typed_func::<(), u32>(&mut *store, "read_global_id")
				.unwrap()
				.call(&mut *store, ())
				.unwrap();
			assert_eq!(read_global_id, 42);

			let wide = instance.get_memory(&mut *store, "wide").unwrap();
			let (addr, len) = instance
				.get_typed_func::<(), (u64, u64)>(
					&mut *store,
					"read_global_name",
				)
				.unwrap()
				.call(&mut *store, ())
				.unwrap();
			assert_eq!(read_bytes(store, wide, addr, len), b"add");

			let addr_a = instance
				.get_typed_func::<(), u32>(&mut *store, "addr_a")
				.unwrap()
				.call(&mut *store, ())
				.unwrap();
			let addr_pt = instance
				.get_typed_func::<(), u32>(&mut *store, "addr_pt")
				.unwrap()
				.call(&mut *store, ())
				.unwrap();
			assert_eq!(addr_a, addr_pt);

			let generic_sum = instance
				.get_typed_func::<(), i32>(&mut *store, "generic_sum")
				.unwrap()
				.call(&mut *store, ())
				.unwrap();
			assert_eq!(generic_sum, 14);

			let addr = instance
				.get_typed_func::<(), u32>(&mut *store, "string_bytes")
				.unwrap()
				.call(&mut *store, ())
				.unwrap();
			assert_eq!(read_bytes(store, memory, addr.into(), 5), b"hello");
		});
	}

	#[test]
	fn borrow_mut_copy_out_executes_correctly() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;

			struct Counter(mut value: u32, mut steps: u32);

			impl Counter {
				func bump(&mut self: Self, by: u32) -> u32 {
					local old = self.value;
					self.value += by;
					self.steps += 1;
					if (by == 0) {
						return old;
					};
					old
				}
			}

			func inc(&mut x: u32) {
				x += 1;
			}

			func swap(&mut a: u32, &mut b: u32) {
				local tmp = a;
				a = b;
				b = tmp;
			}

			func add_from(&src: u32, &mut dst: u32) {
				dst += src;
			}

			func test_inc(start: u32) -> u32 {
				local mut x = start;
				inc(&mut x);
				inc(&mut x);
				x
			}

			func test_swap(a0: u32, b0: u32) -> u32 {
				local mut a = a0;
				local mut b = b0;
				swap(&mut a, &mut b);
				a * 100 + b
			}

			func test_struct_method() -> u32 {
				local mut c = Counter{ value = 10, steps = 0 };
				local prev1 = c.bump(5);
				local prev2 = c.bump(0);
				prev1 * 1000 + prev2 * 10 + c.steps
			}

			func test_tuple_borrows() -> u32 {
				local a: u32 = 7;
				local mut b: u32 = 35;
				local args = (&a, &mut b);
				add_from(args);
				b
			}

			global mut idx_calls: u32 = 0;

			func next_idx() -> u32 {
				idx_calls.set(idx_calls.get() + 1);
				1
			}

			func test_memory_write_back() -> u32 {
				local p = ptr::RawPtr::<Mem = heap, T = Counter>::from_addr(64).as_ptr();
				p.* = Counter{ value = 20, steps = 1 };
				inc(&mut p.value);
				p.value
			}

			func test_indexed_memory_single_eval() -> u32 {
				idx_calls.set(0);
				local arr = ptr::RawPtr::<Mem = heap, T = [u32; 4]>::from_addr(128).as_ptr();
				arr[1] = 10;
				inc(&mut arr[next_idx()]);
				arr[1] * 10 + idx_calls.get()
			}

			export {
				heap as "heap",
				test_inc as "test_inc",
				test_swap as "test_swap",
				test_struct_method as "test_struct_method",
				test_tuple_borrows as "test_tuple_borrows",
				test_memory_write_back as "test_memory_write_back",
				test_indexed_memory_single_eval as "test_indexed_memory_single_eval",
			}
		"#;

		each_policy(source, |store, instance, _memory| {
			let inc_res = instance
				.get_typed_func::<u32, u32>(&mut *store, "test_inc")
				.unwrap()
				.call(&mut *store, 40)
				.unwrap();
			assert_eq!(inc_res, 42);

			let swap_res = instance
				.get_typed_func::<(u32, u32), u32>(&mut *store, "test_swap")
				.unwrap()
				.call(&mut *store, (3, 7))
				.unwrap();
			assert_eq!(swap_res, 703);

			let method_res = instance
				.get_typed_func::<(), u32>(&mut *store, "test_struct_method")
				.unwrap()
				.call(&mut *store, ())
				.unwrap();
			// prev1 = 10, prev2 = 15, steps = 2 -> 10*1000 + 15*10 + 2 = 10152
			assert_eq!(method_res, 10152);

			let tuple_res = instance
				.get_typed_func::<(), u32>(&mut *store, "test_tuple_borrows")
				.unwrap()
				.call(&mut *store, ())
				.unwrap();
			assert_eq!(tuple_res, 42);

			let mem_res = instance
				.get_typed_func::<(), u32>(
					&mut *store,
					"test_memory_write_back",
				)
				.unwrap()
				.call(&mut *store, ())
				.unwrap();
			assert_eq!(mem_res, 21);

			let idx_res = instance
				.get_typed_func::<(), u32>(
					&mut *store,
					"test_indexed_memory_single_eval",
				)
				.unwrap()
				.call(&mut *store, ())
				.unwrap();
			// arr[1] becomes 11, and next_idx() is called exactly once -> 11*10 + 1 = 111
			assert_eq!(idx_res, 111);
		});
	}

	/// A function called as a value returns its copy-outs as part of its
	/// value, and writes nothing back; called by its name, it writes back.
	#[test]
	fn a_function_value_returns_its_copy_outs() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;

			func inc(&mut x: u32) -> u32 {
				x += 1;
				x * 10
			}

			func bump(&mut p: heap::*u32) -> u32 {
				p.* += 1;
				p.*
			}

			func both(&mut x: u32, &mut y: u32) {
				x += 1;
				y += 2;
			}

			func call_mut<F: Function::{ Args == u32, Result == (u32, u32) }>(
				f: F,
				v: u32,
			) -> (u32, u32) {
				f(v)
			}

			func call_ptr<F: Function::{ Args == heap::*u32, Result == u32 }>(
				f: F,
				p: heap::*u32,
			) -> u32 {
				f(p)
			}

			func at() -> heap::*u32 {
				ptr::RawPtr::<Mem = heap, T = u32>::from_addr(16).as_ptr()
			}

			func test_generic() -> u32 {
				local mut a: u32 = 5;
				local (r, next) = call_mut(inc, a);
				a = next;
				r + a
			}

			func test_pointer() -> u32 {
				at().* = 4;
				call_ptr(bump, at()) * 10 + at().*
			}

			func test_held() -> u32 {
				local f = both;
				local (x, y) = f(1, 5);
				x * 10 + y
			}

			func test_by_name() -> u32 {
				local mut a: u32 = 1;
				inc(&mut a) + a
			}

			export {
				heap as "heap",
				test_generic as "test_generic",
				test_pointer as "test_pointer",
				test_held as "test_held",
				test_by_name as "test_by_name",
			}
		"#;

		each_policy(source, |store, instance, _memory| {
			let call = |store: &mut wasmtime::Store<()>, name: &str| {
				instance
					.get_typed_func::<(), u32>(&mut *store, name)
					.unwrap()
					.call(&mut *store, ())
					.unwrap()
			};
			assert_eq!(call(store, "test_generic"), 66);
			assert_eq!(call(store, "test_pointer"), 55);
			assert_eq!(call(store, "test_held"), 27);
			assert_eq!(call(store, "test_by_name"), 22);
		});
	}

	/// A generic `&mut` parameter gives back what its instance's `CopyOut`
	/// says: a value is copied out, a pointer gives nothing back and its
	/// writes reach memory through it.
	#[test]
	fn a_generic_mut_parameter_copies_out_by_its_instance() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;

			func set<T: StackValue::{ CopyOut == T }>(&mut x: T, v: T) {
				x = v;
			}

			func bump(&mut p: heap::*u32) {
				p.* += 1;
			}

			func keep<T: StackValue>(&mut x: T) {}

			func pass<T: StackValue>(&mut x: T) {
				keep(x);
			}

			func test_value() -> u32 {
				local mut a: u32 = 1;
				set(&mut a, 7);
				pass(&mut a);
				a
			}

			func test_pointer() -> u32 {
				local mut p =
					ptr::RawPtr::<Mem = heap, T = u32>::from_addr(16).as_ptr();
				p.* = 4;
				bump(&mut p);
				pass(&mut p);
				p.*
			}

			export {
				heap as "heap",
				test_value as "test_value",
				test_pointer as "test_pointer",
			}
		"#;

		each_policy(source, |store, instance, _memory| {
			let call = |store: &mut wasmtime::Store<()>, name: &str| {
				instance
					.get_typed_func::<(), u32>(&mut *store, name)
					.unwrap()
					.call(&mut *store, ())
					.unwrap()
			};
			assert_eq!(call(store, "test_value"), 7);
			assert_eq!(call(store, "test_pointer"), 5);
		});
	}

	#[test]
	fn local_mut_bindings_name_the_place_they_borrow() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;

			struct Pair(mut a: u32, mut b: u32);

			func inc(&mut x: u32) {
				x += 1;
			}

			func look(&x: u32) -> u32 {
				x
			}

			func inc_twice(&mut x: u32) {
				local &mut r = x;
				inc(r);
				inc(r);
			}

			// Every write through `r` reaches `a`, and reads see them.
			func test_lend_twice() -> u32 {
				local mut a: u32 = 0;
				local &mut r = &mut a;
				inc(r);
				r += 1;
				inc(r);
				r + a * 10
			}

			// Lent shared, to a call or a binding, `r` reads its place.
			func test_lend_shared() -> u32 {
				local mut a: u32 = 1;
				local &mut r = &mut a;
				inc(r);
				local &q = &r;
				local n = look(q);
				inc(r);
				look(&r) * 10 + n
			}

			func test_fields() -> u32 {
				local mut p = Pair{ a = 1, b = 2 };
				local &mut r = &mut p;
				inc(&mut r.a);
				r.b = 3;
				local &mut q = &mut r.b;
				inc(q);
				p.a * 10 + p.b
			}

			// A moved binding names the same place.
			func test_moved(k: u32) -> u32 {
				local mut a: u32 = 0;
				local &mut r = match (k) { 0 => &mut a, _ => &mut a };
				inc(r);
				local &mut q = r;
				inc(q);
				a
			}

			func test_in_loop() -> u32 {
				local mut a: u32 = 5;
				local &mut r = &mut a;
				loop (n: u32 = 0) {
					if (n == 3) { break };
					inc(r);
					continue (n + 1);
				};
				inc_twice(&mut a);
				a
			}

			export {
				heap as "heap",
				test_lend_twice as "test_lend_twice",
				test_lend_shared as "test_lend_shared",
				test_fields as "test_fields",
				test_moved as "test_moved",
				test_in_loop as "test_in_loop",
			}
		"#;

		each_policy(source, |store, instance, _memory| {
			let call = |store: &mut wasmtime::Store<()>, name: &str| {
				instance
					.get_typed_func::<(), u32>(&mut *store, name)
					.unwrap()
					.call(&mut *store, ())
					.unwrap()
			};
			assert_eq!(call(store, "test_lend_twice"), 33);
			assert_eq!(call(store, "test_lend_shared"), 32);
			assert_eq!(call(store, "test_fields"), 24);
			assert_eq!(call(store, "test_in_loop"), 10);
			let moved = instance
				.get_typed_func::<u32, u32>(&mut *store, "test_moved")
				.unwrap()
				.call(&mut *store, 1)
				.unwrap();
			assert_eq!(moved, 2);
		});
	}
}
