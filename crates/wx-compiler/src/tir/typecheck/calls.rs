//! Functions as values and direct calls: `f`, `f::<T>`, `f(a, b)`,
//! `f({ b, a: 1 })`.
//!
//! A call's type arguments are learned within the call, as a struct
//! construction's are: from what is written on the name, the expected result
//! type, and then each argument in order (`TypeInterner::learn`). What none of
//! them gives needs an annotation. Arguments are then held to their
//! parameter's final type, and the parameters' bounds are checked at the call.
//! A call by name binds each argument to the parameter of its name; the
//! arguments stay in written order, which is the order they are evaluated in.
//!
//! A struct construction is a call of the struct's constructor, whose
//! parameters are its fields: both are checked against a `CallTarget`,
//! read once per call, by the same code, with the same diagnostics. Each
//! argument keeps the type it was built with (`GivenArgument`), which is
//! final unless it had an unknown part.

use codespan_reporting::diagnostic::{Diagnostic, Label};
use smallvec::SmallVec;
use string_interner::symbol::SymbolU32;

use super::{Arguments, BodyBuilder};
use crate::ast::{self, ArgumentList, StringInterner};
use crate::diagnostics::{DiagnosticCode, SourceSpan, TextSpan};
use crate::tir::body::{ElementOrder, ExprIdx, ExprKind, ParamIdx, ScopeIdx};
use crate::tir::decls::{
	AliasIdx, DeclKind, Declarations, FieldIdx, FunctionIdx, MemberKind,
	MemberOwner, StructIdx,
};
use crate::tir::members::{TraitImplLookup, TraitMemberSelection};
use crate::tir::ownership::{BindingMode, BorrowMode};
use crate::tir::resolutions::{Definition, Reference, Site};
use crate::tir::signatures::Semantics;
use crate::tir::solver::SolverError;
use crate::tir::types::{
	FrameType, FrameTypeList, GenericArgs, GenericFrameIdx, GenericFrameOwner,
	INLINE_GENERIC_ARGS, Type, TypeIndex, TypeInterner, TypeList,
};
use crate::vfs::FileId;

/// A function a path or a value selects, with its flat type arguments,
/// every frame on its chain outer first: what the selection knows, `None`
/// where it knows nothing. The bounds of the first `proven` arguments were
/// proven where it was selected; the call proves the frames after them once
/// it has learned them.
pub(super) struct Callee {
	pub(super) function: FunctionIdx,
	/// The flat arguments known so far; `None` where a call learns one.
	pub(super) type_args: SmallVec<[Option<TypeIndex>; INLINE_GENERIC_ARGS]>,
	pub(super) proven: usize,
}

/// How a callee is reached.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Dispatch {
	/// The function itself is called (`Call`).
	Direct,
	/// The function is a trait's declaration, whose impl is selected once
	/// `Self` is known (`AbstractCall`).
	Abstract,
}

impl Callee {
	/// `function` with `leading` for the frames around its own (an impl's,
	/// or `Self` for a trait's declaration), the first `proven` of them
	/// proven, its own arguments left to the call.
	pub(super) fn new(
		sema: &Semantics,
		function: FunctionIdx,
		leading: &[TypeIndex],
		mut proven: usize,
	) -> Self {
		let frame = sema.functions[usize::from(function)].generic_params;
		let mut type_args =
			SmallVec::<[Option<TypeIndex>; INLINE_GENERIC_ARGS]>::from_elem(
				None,
				sema.generic_frames.generic_count(frame),
			);
		let known = if leading.is_empty() {
			let pkg_frame = sema.generic_frames.package_frame(frame);
			if pkg_frame == GenericFrameIdx::ROOT {
				&[]
			} else {
				let pkg_args = sema.generic_frames.identity_args(pkg_frame);
				proven = proven.max(pkg_args.len());
				pkg_args
			}
		} else {
			leading
		};
		for (slot, &arg) in type_args.iter_mut().zip(known) {
			*slot = Some(arg);
		}
		Self {
			function,
			type_args,
			proven,
		}
	}
}

impl Dispatch {
	/// How a function or a constant `owner` declares is reached: a trait's
	/// declaration through the impl its `Self` selects, any other itself.
	pub(super) fn of(owner: MemberOwner) -> Self {
		match owner {
			MemberOwner::Trait(_) => Self::Abstract,
			_ => Self::Direct,
		}
	}
}

/// An argument a call gives, as checked: the parameter it is for, or `None`
/// for one value written for every parameter left (`f(p)`); the type that is
/// declared for it, written with the target's parameters; its value; and the
/// type it was built with, if any, which it is held to at the end unless an
/// unknown part of it needs instantiating again.
pub(super) type GivenArguments = SmallVec<[GivenArgument; 3]>;

#[derive(Clone, Copy)]
pub(super) struct GivenArgument {
	pub(super) param: Option<ParamIdx>,
	pub(super) declared: TypeIndex,
	pub(super) value: ExprIdx,
	pub(super) expected: Option<TypeIndex>,
}

/// What declares the names a named list gives: a call's target, or a
/// loop, whose parameters are its scope's first locals.
#[derive(Clone, Copy)]
pub(super) enum NamedOwner {
	Call(CallTargetKind),
	Loop(ScopeIdx),
}

/// A named argument and the parameter its name gives: indices into the
/// written list and into the names it is matched against.
#[derive(Clone, Copy)]
pub(super) struct NamedMatch {
	pub(super) argument: u32,
	pub(super) param: u32,
}

/// What a call calls, read once per call: a function, or a struct's
/// constructor, whose parameters are the struct's fields. A call's arguments
/// are checked against either the same way, by position or by name.
pub(super) struct CallTarget {
	pub(super) kind: CallTargetKind,
	/// Each parameter's type as declared, `self` included, in the frame
	/// whose chain the call's flat type arguments instantiate.
	pub(super) param_types: FrameTypeList,
	pub(super) passing: Passing,
}

/// How a call gives its arguments to its target.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Passing {
	/// By the parameters' declared modes: a function called by its name,
	/// which borrows where a mode says so without a written `&`.
	Modes,
	/// As plain values, which its signature takes: a function called as a
	/// value (through `Call`), or a struct's constructor.
	Values,
}

impl CallTarget {
	/// `function` called by its name.
	pub(super) fn function(sema: &Semantics, function: FunctionIdx) -> Self {
		Self {
			kind: CallTargetKind::Function(function),
			param_types: sema.functions[usize::from(function)].param_types(),
			passing: Passing::Modes,
		}
	}

	/// `function` called as a value, its item held in a local or computed:
	/// by its parameters' names and positions, with plain values.
	pub(super) fn function_value(
		sema: &Semantics,
		function: FunctionIdx,
	) -> Self {
		Self {
			passing: Passing::Values,
			..Self::function(sema, function)
		}
	}

	/// The frame whose chain the call's flat type arguments instantiate.
	pub(super) fn generic_frame(&self) -> GenericFrameIdx {
		self.param_types.frame()
	}

	/// The declared type of `param`.
	fn param_type(&self, types: &TypeInterner, param: ParamIdx) -> FrameType {
		self.param_types.get(types, usize::from(param))
	}

	pub(super) fn struct_constructor(
		sema: &Semantics,
		struct_index: StructIdx,
	) -> Self {
		Self {
			kind: CallTargetKind::StructConstructor(struct_index),
			param_types: sema.structs[usize::from(struct_index)].field_types(),
			passing: Passing::Values,
		}
	}

	/// What the name of `param` refers to.
	fn reference(&self, param: ParamIdx) -> Reference {
		match self.kind {
			CallTargetKind::Function(function) => Reference::Parameter {
				function,
				parameter: param,
			},
			CallTargetKind::StructConstructor(owner) => Reference::Field {
				owner: crate::tir::decls::FieldOwner::Struct(owner),
				field: FieldIdx::new(u32::from(param)),
			},
		}
	}

	/// Each parameter's name as a call by name spells it, `None` for a name
	/// the parser reported missing.
	pub(super) fn param_names<'d>(
		&self,
		decls: &'d Declarations,
	) -> &'d [Option<SymbolU32>] {
		match self.kind {
			CallTargetKind::Function(function) => decls
				.params
				.names(decls.functions[usize::from(function)].params),
			CallTargetKind::StructConstructor(struct_index) => decls
				.fields
				.names(decls.structs[usize::from(struct_index)].fields),
		}
	}
}

impl Semantics {
	/// The names a call by name of `callee` can give, with what each names,
	/// in its parameters' order after the first `given` (a method call's
	/// receiver, which its object gives and no name can), as the checker
	/// matches them (`CallTarget::param_names`): a function's own, or a
	/// struct's fields (named directly, through `Self`, or through an alias).
	/// Nothing for a target with a name the parser reported missing, or for a
	/// callee that is no function or struct.
	pub fn argument_names(
		&self,
		callee: Definition,
		given: usize,
	) -> Vec<(SymbolU32, Definition)> {
		let target = match callee {
			Definition::Item(loc)
				if matches!(
					self.declaration_kind(loc),
					DeclKind::Function(_)
				) =>
			{
				let DeclKind::Function(function) = self.declaration_kind(loc)
				else {
					unreachable!()
				};
				Some(CallTarget::function(self, function))
			}
			Definition::Member(
				MemberKind::Function(function) | MemberKind::Method(function),
			) => Some(CallTarget::function(self, function)),
			_ => match self.field_owner_of(callee) {
				Some(crate::tir::decls::FieldOwner::Struct(struct_index)) => {
					Some(CallTarget::struct_constructor(self, struct_index))
				}
				_ => None,
			},
		};
		let Some(target) = target else {
			return Vec::new();
		};
		let names = target.param_names(&self.decls);
		if names.iter().any(Option::is_none) {
			return Vec::new();
		}
		names
			.iter()
			.enumerate()
			.skip(given)
			.filter_map(|(at, name)| {
				let definition = match target.kind {
					CallTargetKind::Function(function) => {
						Definition::Parameter {
							function,
							parameter: ParamIdx::new(at as u32),
						}
					}
					CallTargetKind::StructConstructor(owner) => {
						Definition::Field {
							owner: crate::tir::decls::FieldOwner::Struct(owner),
							field: FieldIdx::new(at as u32),
						}
					}
				};
				Some(((*name)?, definition))
			})
			.collect()
	}
}

/// Which declaration a `CallTarget` is, for what the checking itself does not
/// need: what a diagnostic names, and who owns a bound.
#[derive(Clone, Copy)]
pub(super) enum CallTargetKind {
	Function(FunctionIdx),
	StructConstructor(StructIdx),
}

impl CallTargetKind {
	pub(super) fn owner(self) -> GenericFrameOwner {
		match self {
			Self::Function(function) => GenericFrameOwner::Function(function),
			Self::StructConstructor(struct_index) => {
				GenericFrameOwner::Struct(struct_index)
			}
		}
	}

	/// What a diagnostic calls the target: "function" or "struct
	/// constructor".
	fn describe(self) -> &'static str {
		match self {
			Self::Function(_) => "function",
			Self::StructConstructor(_) => "struct constructor",
		}
	}

	/// The target's name as written: the function's, or the struct's.
	fn name<'s>(
		self,
		strings: &'s StringInterner,
		sema: &Semantics,
	) -> &'s str {
		let name = match self {
			Self::Function(function) => sema.decls.name(function),
			Self::StructConstructor(struct_index) => {
				sema.decls.name(struct_index)
			}
		};
		strings.resolve(name.inner).unwrap()
	}

	/// A label at the declaration's name, where a diagnostic points for the
	/// target's parameters.
	fn declared_here(self, sema: &Semantics) -> Label<FileId> {
		let declaration = match self {
			Self::Function(function) => {
				let decl = &sema.decls.functions[usize::from(function)];
				sema.decls.declaration_span(decl.loc)
			}
			Self::StructConstructor(struct_index) => {
				let decl = &sema.decls.structs[usize::from(struct_index)];
				sema.decls.declaration_span(decl.loc)
			}
		};
		declaration.secondary_label().with_message("declared here")
	}
}

impl BodyBuilder<'_, '_> {
	/// A function named without a call. Its type arguments are written, or
	/// given by an expected item type of the same function (`local g: id<u8>
	/// = id;`); there are no arguments to learn from.
	pub(super) fn build_function_value(
		&mut self,
		callee: Callee,
		segment: &ast::PathSegment,
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> ExprIdx {
		let Callee {
			function,
			type_args: mut slots,
			proven,
		} = callee;
		let (env, own) = self.function_frames(function);
		self.write_type_args(
			segment,
			own,
			GenericFrameOwner::Function(function),
			&mut slots,
		);
		let mut type_args: SmallVec<[TypeIndex; 4]> =
			self.fill_infer_vars(env, segment.ident.span, &slots);
		let mut mismatched = false;
		if let Some(expected) = expected
			&& expected != TypeIndex::ERROR
		{
			let expected = self.infer.resolve(&mut self.sema.types, expected);
			let expected = self.context().normalized(expected);
			let declared =
				self.sema.types.intern_function(function, &type_args);
			let unified =
				self.infer.unify(&self.sema.types, expected, declared);
			for arg in &mut type_args {
				*arg = self.infer.resolve(&mut self.sema.types, *arg);
			}
			// No item of another type can teach its arguments: what is wrong
			// is the type, not a missing annotation.
			let same_item = matches!(
				*self.sema.types.resolve(expected),
				Type::Function { func_index, .. } if func_index == function
			);
			if !unified
				&& !same_item
				&& !self.sema.types.has_infer_var(expected)
				&& type_args
					.iter()
					.any(|&arg| self.sema.types.has_infer_var(arg))
			{
				let declared_identity = self.sema.types.intern_function(
					function,
					self.sema.generic_frames.identity_args(env),
				);
				let diagnostic = self.context().mismatch_at(
					expected,
					declared_identity,
					span,
				);
				self.sema.diagnostics.push(diagnostic);
				mismatched = true;
			}
		}
		if mismatched || expected == Some(TypeIndex::ERROR) {
			for arg in &mut type_args {
				self.infer.bind_to_error(&self.sema.types, *arg);
				*arg = self.infer.resolve(&mut self.sema.types, *arg);
			}
		}
		let target = CallTarget::function(self.sema, function);
		let args = self.use_args(
			&target,
			segment.ident.span,
			Some(segment),
			&type_args,
			&[],
		);
		self.check_use_bounds(&target, proven, segment.ident.span, args);
		let ty = self.sema.types.intern_function(function, &type_args);
		let ty = self.sema.types.collapse_error(ty);
		let kind = ExprKind::Function {
			function,
			type_args: args,
		};
		self.body.push(kind, ty, span)
	}

	/// `f(a, b)`, `Type::f(a, b)` or `receiver.f(a, b)`: a call of `callee`,
	/// by position or by name (`f({ b: 2, a })`). A method call's `receiver`
	/// is checked already and gives the first parameter.
	pub(super) fn build_function_call(
		&mut self,
		callee: Callee,
		segment: &ast::PathSegment,
		receiver: Option<ExprIdx>,
		arguments: Arguments<'_>,
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> ExprIdx {
		let Callee {
			function,
			type_args: mut slots,
			proven,
		} = callee;
		let target = CallTarget::function(self.sema, function);
		let return_type =
			self.sema.functions[usize::from(function)].return_type();
		let (env, own) = self.function_frames(function);
		self.write_type_args(
			segment,
			own,
			GenericFrameOwner::Function(function),
			&mut slots,
		);
		let mut type_args: SmallVec<[TypeIndex; 4]> =
			self.fill_infer_vars(env, segment.ident.span, &slots);
		// The result is learned from first: a disagreement teaches nothing,
		// and the call's own type is held to the expected one by the caller.
		let expected = expected
			.map(|expected| self.infer.resolve(&mut self.sema.types, expected));
		if let Some(expected) = expected
			&& expected != TypeIndex::ERROR
		{
			let expected = self.context().normalized(expected);
			let instantiated_return = self.instantiate(return_type, &type_args);
			let _ = self.infer.unify(
				&self.sema.types,
				expected,
				instantiated_return,
			);
			for arg in &mut type_args {
				*arg = self.infer.resolve(&mut self.sema.types, *arg);
			}
		}
		let mut given = GivenArguments::new();
		if let Some(receiver) = receiver {
			let declared =
				target.param_type(&self.sema.types, ParamIdx::new(0));
			self.learn_argument(&mut type_args, declared, receiver);
			// Checked before its parameter's type was instantiated, so it is
			// held to that type at the end.
			given.push(GivenArgument {
				param: Some(ParamIdx::new(0)),
				declared: declared.as_written(),
				value: receiver,
				expected: None,
			});
		}
		let reported = self.build_arguments(
			&target,
			&mut type_args,
			arguments,
			&mut given,
			span,
		);
		// A reported argument list may be why a type argument stays unknown.
		let already_reported = expected == Some(TypeIndex::ERROR)
			|| reported
			|| given.iter().any(|argument| {
				self.sema.types.has_error(self.body.ty(argument.value))
			});
		if already_reported {
			for arg in &mut type_args {
				self.infer.bind_to_error(&self.sema.types, *arg);
			}
		}
		for arg in &mut type_args {
			*arg = self.infer.resolve(&mut self.sema.types, *arg);
		}
		self.expect_arguments(target.generic_frame(), &type_args, &mut given);
		// Held to its parameter with the rest, which may have shared it.
		let receiver = receiver.map(|_| given[0].value);
		// One stored list for the bound checks and the node.
		let use_args = self.use_args(
			&target,
			segment.ident.span,
			Some(segment),
			&type_args,
			&given,
		);
		self.check_use_bounds(&target, proven, segment.ident.span, use_args);
		let skipped = usize::from(receiver.is_some());
		let args = self.arguments_value(
			&target,
			&type_args,
			&given,
			skipped,
			reported,
			arguments.span,
		);
		let ty = self.instantiate(return_type, &type_args);
		let ty = self.sema.types.collapse_error(ty);
		let receiver = receiver.map(|recv| {
			if let Some(mode) =
				self.sema.decls.param_mode(function, 0).borrow_mode()
				&& !matches!(self.body.kind(recv), ExprKind::Borrow { .. })
			{
				let recv_span = self.body.span(recv);
				self.wrap_borrow(mode, recv, recv_span)
			} else {
				recv
			}
		});
		let kind = self.call_node(function, use_args, receiver, args);
		self.body.push(kind, ty, span)
	}

	/// The node of a call of `function`: a trait's declaration is reached
	/// through the impl its `Self` selects (`Abstract*`), any other directly;
	/// a receiver makes it a method call.
	fn call_node(
		&self,
		function: FunctionIdx,
		type_args: GenericArgs,
		receiver: Option<ExprIdx>,
		args: ExprIdx,
	) -> ExprKind {
		let owner = self.sema.decls.functions[usize::from(function)].owner;
		match (Dispatch::of(owner), receiver) {
			(Dispatch::Direct, None) => ExprKind::Call {
				function,
				type_args,
				args,
			},
			(Dispatch::Abstract, None) => ExprKind::AbstractCall {
				method: function,
				type_args,
				args,
			},
			(Dispatch::Direct, Some(receiver)) => ExprKind::MethodCall {
				function,
				type_args,
				receiver,
				args,
			},
			(Dispatch::Abstract, Some(receiver)) => {
				ExprKind::AbstractMethodCall {
					method: function,
					type_args,
					receiver,
					args,
				}
			}
		}
	}

	/// The value of the parameters of `target` after the first `skipped` (a
	/// method's receiver, which `given` holds first), as a call node holds
	/// it, once every type argument is final: the one value written for them
	/// all, the argument of a lone one, or a tuple of the arguments in
	/// written order with the position each gives (`()` for none). A tuple of
	/// a reported list is `ERROR`.
	pub(super) fn arguments_value(
		&mut self,
		target: &CallTarget,
		type_args: &[TypeIndex],
		given: &[GivenArgument],
		skipped: usize,
		reported: bool,
		span: TextSpan,
	) -> ExprIdx {
		let given = &given[skipped..];
		let open = target.param_types.len() - skipped;
		if let [argument] = given
			&& (argument.param.is_none() || open == 1)
		{
			return self.implicit_argument_borrow(target, argument);
		}
		let in_order = given.iter().enumerate().all(|(at, argument)| {
			argument.param == Some(ParamIdx::new((skipped + at) as u32))
		});
		let order = if in_order {
			ElementOrder::InOrder
		} else {
			self.body.push_permutation(given.iter().map(|argument| {
				let param = argument.param.expect("a whole value is alone");
				ParamIdx::new((usize::from(param) - skipped) as u32)
			}))
		};
		let ty = if reported {
			TypeIndex::ERROR
		} else {
			let declared = self.declared_after(target, skipped);
			self.instantiate(declared, type_args)
		};
		let values: SmallVec<[ExprIdx; 4]> = given
			.iter()
			.map(|argument| self.implicit_argument_borrow(target, argument))
			.collect();
		self.pack(values, order, ty, span)
	}

	/// The borrow an argument makes without a written `&`, as its
	/// parameter's mode expects ([`Self::implicit_borrow`]).
	fn implicit_argument_borrow(
		&mut self,
		target: &CallTarget,
		argument: &GivenArgument,
	) -> ExprIdx {
		let value = argument.value;
		let (CallTargetKind::Function(function), Passing::Modes) =
			(target.kind, target.passing)
		else {
			return value;
		};
		let Some(param) = argument.param else {
			return value;
		};
		let mode = self.sema.decls.param_mode(function, usize::from(param));
		self.implicit_borrow(mode, value)
	}

	/// `value` given where `mode` is expected, by a parameter or a binding
	/// declared with it, borrowed as that mode borrows without a written
	/// `&`: a name declared `&mut` where `&mut` is expected lends its borrow
	/// (its declaration is the mark), and a temporary or a literal is
	/// borrowed where `&` is. A name passes bare only the mode it is
	/// declared with. Any other value is left as written, for the ownership
	/// pass to hold to `mode`.
	pub(super) fn implicit_borrow(
		&mut self,
		mode: BindingMode,
		value: ExprIdx,
	) -> ExprIdx {
		match mode {
			BindingMode::Borrowed(BorrowMode::Shared) => {
				self.wrap_temporary(value)
			}
			BindingMode::Borrowed(BorrowMode::Exclusive) => {
				match self.body.kind(value) {
					ExprKind::Local(local)
						if self.body.local(local).mode == mode =>
					{
						let span = self.body.span(value);
						self.wrap_borrow(BorrowMode::Exclusive, value, span)
					}
					_ => value,
				}
			}
			BindingMode::Owned => value,
		}
	}

	/// `value` borrowed shared if it is a temporary or a literal (no local
	/// at its root, and not a borrow already); otherwise `value` itself, which
	/// the ownership pass holds to an explicit `&`.
	pub(super) fn wrap_temporary(&mut self, value: ExprIdx) -> ExprIdx {
		if matches!(
			self.body.kind(value),
			ExprKind::Borrow { .. } | ExprKind::AddressOf { .. }
		) {
			return value;
		}
		if self.body.expr_root_local(value).is_some() {
			return value;
		}
		let span = self.body.span(value);
		self.wrap_borrow(BorrowMode::Shared, value, span)
	}

	/// The declared type of `target`'s parameters after the first `skipped`,
	/// as one value: their tuple, or a lone one's own type.
	fn declared_after(
		&mut self,
		target: &CallTarget,
		skipped: usize,
	) -> FrameType {
		target
			.param_types
			.tuple_after(&mut self.sema.types, skipped)
	}

	/// The arguments of a call of `target`, appended to `given` after the
	/// parameters it holds already (a method's receiver, which cannot be
	/// named), each built with its parameter's type as known so far and
	/// learned from. Returns whether the arguments were reported, which may be
	/// why a type argument stays unknown.
	pub(super) fn build_arguments(
		&mut self,
		target: &CallTarget,
		type_args: &mut [TypeIndex],
		arguments: Arguments<'_>,
		given: &mut GivenArguments,
		span: TextSpan,
	) -> bool {
		match arguments.kind {
			ArgumentList::Positional(values) => self.positional_arguments(
				target,
				type_args,
				values,
				given,
				span,
				arguments.span,
			),
			ArgumentList::Named(arguments) => {
				self.named_arguments(target, type_args, arguments, given, span)
			}
		}
	}

	/// Holds each argument to its parameter's final type, once every type
	/// argument is known: an untyped literal takes its type only here. The
	/// type an argument was built with is final already unless it had an
	/// unknown part, since a known type argument never changes; only those
	/// are instantiated again.
	pub(super) fn expect_arguments(
		&mut self,
		frame: GenericFrameIdx,
		type_args: &[TypeIndex],
		given: &mut [GivenArgument],
	) {
		for argument in given {
			let ty = match argument.expected {
				Some(expected) if !self.sema.types.has_infer_var(expected) => {
					expected
				}
				_ => self.instantiate(
					FrameType::new(frame, argument.declared),
					type_args,
				),
			};
			argument.value = self.expect(argument.value, ty);
		}
	}

	/// What `value`, given for a parameter declared `declared`, teaches the
	/// call's type arguments.
	fn learn_argument(
		&mut self,
		type_args: &mut [TypeIndex],
		declared: FrameType,
		value: ExprIdx,
	) {
		let actual = self
			.infer
			.resolve(&mut self.sema.types, self.body.ty(value));
		// A reported argument takes the type arguments it gives with it.
		if self.sema.types.has_error(actual) {
			let mut slots: SmallVec<[Option<TypeIndex>; INLINE_GENERIC_ARGS]> =
				type_args.iter().map(|&arg| Some(arg)).collect();
			self.sema.types.learn(
				&self.sema.generic_frames,
				&mut slots,
				declared,
				actual,
			);
			for (arg, slot) in type_args.iter_mut().zip(slots) {
				*arg = slot.expect("every argument is filled before learning");
			}
			return;
		}
		let expected = self.instantiate(declared, type_args);
		let _ = self.infer.unify(&self.sema.types, expected, actual);
		for arg in type_args.iter_mut() {
			*arg = self.infer.resolve(&mut self.sema.types, *arg);
		}
	}

	/// `f(a, b)`: the n-th argument gives the n-th parameter after those
	/// `given` holds. An argument past the last parameter is built and
	/// dropped. The list is one value of the parameters left: when one is
	/// left, the parentheses only mark the call, and the whole list is its
	/// value (`g(a, b)` is `g((a, b))`); one argument for any other number
	/// is their value as a tuple (`f(p)`).
	fn positional_arguments(
		&mut self,
		target: &CallTarget,
		type_args: &mut [TypeIndex],
		arguments: &[ast::ExprId],
		given: &mut GivenArguments,
		span: TextSpan,
		arguments_span: TextSpan,
	) -> bool {
		let skipped = given.len();
		let open = target.param_types.len() - skipped;
		if open == 1 && arguments.len() != 1 {
			return self.whole_argument_list(
				target,
				type_args,
				arguments,
				given,
				span,
				arguments_span,
			);
		}
		if open != 1
			&& let [argument] = arguments
		{
			return self
				.one_value_for_all(target, type_args, *argument, given, span);
		}
		let reported = arguments.len() != open;
		if reported {
			self.report_argument_count(target, open, arguments.len(), span);
		}
		given.reserve_exact(arguments.len().min(open));
		for (at, argument) in arguments.iter().enumerate() {
			if at >= open {
				self.build(*argument, None);
				continue;
			}
			let param = ParamIdx::new((skipped + at) as u32);
			let declared = target.param_type(&self.sema.types, param);
			let hint = self.instantiate(declared, type_args);
			let value = self.build(*argument, Some(hint));
			self.learn_argument(type_args, declared, value);
			given.push(GivenArgument {
				param: Some(param),
				declared: declared.as_written(),
				value,
				expected: Some(hint),
			});
		}
		reported
	}

	/// `f(p)` for a target with any number of parameters left but one: `p`
	/// is their value as one, a tuple of their types, and is held to it
	/// whole. One that is no tuple is a wrong count, which is what it most
	/// likely is (`f(a)` missing `b`).
	fn one_value_for_all(
		&mut self,
		target: &CallTarget,
		type_args: &mut [TypeIndex],
		argument: ast::ExprId,
		given: &mut GivenArguments,
		span: TextSpan,
	) -> bool {
		let skipped = given.len();
		let open = target.param_types.len() - skipped;
		let declared = self.declared_after(target, skipped);
		let hint = self.instantiate(declared, type_args);
		let value = self.build(argument, Some(hint));
		let actual = self.body.ty(value);
		let is_tuple =
			matches!(self.sema.types.resolve(actual), Type::Tuple { .. });
		if !is_tuple {
			if !self.sema.types.has_error(actual) {
				self.report_argument_count(target, open, 1, span);
			}
			return true;
		}
		self.learn_argument(type_args, declared, value);
		given.push(GivenArgument {
			param: None,
			declared: declared.as_written(),
			value,
			expected: Some(hint),
		});
		false
	}

	/// The written list as the value of the one parameter left, when it is
	/// not one argument. The parameter's type must be able to be that tuple:
	/// one not known yet learns it (`id(1, 2)`), any other is a wrong count.
	fn whole_argument_list(
		&mut self,
		target: &CallTarget,
		type_args: &mut [TypeIndex],
		arguments: &[ast::ExprId],
		given: &mut GivenArguments,
		span: TextSpan,
		arguments_span: TextSpan,
	) -> bool {
		let param = ParamIdx::new(given.len() as u32);
		let declared = target.param_type(&self.sema.types, param);
		let hint = self.instantiate(declared, type_args);
		let fits = match *self.sema.types.resolve(hint) {
			Type::Tuple { elements } => elements.len() == arguments.len(),
			_ => self.sema.types.has_infer_var(hint),
		};
		if !fits {
			if hint != TypeIndex::ERROR {
				self.report_argument_count(target, 1, arguments.len(), span);
			}
			for argument in arguments {
				self.build(*argument, None);
			}
			return true;
		}
		let span = match (arguments.first(), arguments.last()) {
			(Some(&first), Some(&last)) => {
				let ast = self.ast();
				TextSpan::new(
					ast.expr_span(first).start,
					ast.expr_span(last).end,
				)
			}
			_ => arguments_span,
		};
		let value = self.build_tuple(arguments, Some(hint), span);
		self.learn_argument(type_args, declared, value);
		given.push(GivenArgument {
			param: Some(param),
			declared: declared.as_written(),
			value,
			expected: Some(hint),
		});
		false
	}

	/// `f({ b: 2, a })`: each argument gives the parameter of its name, after
	/// those `given` holds (`match_names`).
	fn named_arguments(
		&mut self,
		target: &CallTarget,
		type_args: &mut [TypeIndex],
		arguments: ast::NamedList,
		given: &mut GivenArguments,
		span: TextSpan,
	) -> bool {
		let ast = self.ast();
		let labels = ast.list(arguments.labels);
		let values = ast.list(arguments.values);
		let skipped = given.len();
		let names: SmallVec<[Option<SymbolU32>; 4]> =
			target.param_names(&self.sema.decls)[skipped..].into();
		let owner = NamedOwner::Call(target.kind);
		let matches = self.match_names(&names, arguments, owner, span);
		for NamedMatch { argument, param } in &matches {
			let at = *argument as usize;
			let param = ParamIdx::new(skipped as u32 + param);
			self.sema.resolutions.record(
				Site::Label(SourceSpan::new(
					self.scope.file_id,
					labels[at].span,
				)),
				target.reference(param),
			);
			let declared = target.param_type(&self.sema.types, param);
			let hint = self.instantiate(declared, type_args);
			let value = self.build(values[at], Some(hint));
			self.learn_argument(type_args, declared, value);
			given.push(GivenArgument {
				param: Some(param),
				declared: declared.as_written(),
				value,
				expected: Some(hint),
			});
		}
		matches.len() != arguments.len() || matches.len() != names.len()
	}

	/// The arguments of `{ b: 2, a }` that give a parameter of `names`, in
	/// written order. One naming none, or a parameter given already, is
	/// reported and built against nothing, and so is every parameter not
	/// given. A name missing or repeated, reported where `names` are
	/// declared, is never given; a repeat's first is. The list matched
	/// exactly when there are as many matches as arguments and names.
	pub(super) fn match_names(
		&mut self,
		names: &[Option<SymbolU32>],
		arguments: ast::NamedList,
		owner: NamedOwner,
		span: TextSpan,
	) -> SmallVec<[NamedMatch; 4]> {
		let ast = self.ast();
		let labels = ast.list(arguments.labels);
		let values = ast.list(arguments.values);
		let mut matches: SmallVec<[NamedMatch; 4]> =
			SmallVec::with_capacity(labels.len());
		for (at, &name) in labels.iter().enumerate() {
			let param =
				names.iter().position(|&named| named == Some(name.inner));
			let first = param.and_then(|param| {
				matches.iter().find(|given| given.param as usize == param)
			});
			let diagnostic = match (param, first) {
				(Some(param), None) => {
					matches.push(NamedMatch {
						argument: at as u32,
						param: param as u32,
					});
					continue;
				}
				(None, _) => {
					let text =
						self.builder.strings.resolve(name.inner).unwrap();
					let owner_text = self.describe_owner(owner);
					let mut diagnostic = Diagnostic::error()
						.with_code(DiagnosticCode::UnknownParameterName.code())
						.with_message(format!(
							"{owner_text} has no parameter named `{text}`"
						))
						.with_label(Label::primary(
							self.scope.file_id,
							name.span,
						));
					diagnostic.labels.extend(self.declared_here(owner));
					diagnostic
				}
				(Some(_), Some(first)) => {
					let first = labels[first.argument as usize].span;
					let text =
						self.builder.strings.resolve(name.inner).unwrap();
					Diagnostic::error()
						.with_code(
							DiagnosticCode::DuplicateNamedArgument.code(),
						)
						.with_message(format!(
							"argument `{text}` given more than once"
						))
						.with_label(Label::primary(
							self.scope.file_id,
							name.span,
						))
						.with_label(
							Label::secondary(self.scope.file_id, first)
								.with_message("first given here"),
						)
				}
			};
			self.sema.diagnostics.push(diagnostic);
			self.build(values[at], None);
		}
		let missing: Vec<String> = (names.iter().enumerate())
			.filter(|&(at, name)| {
				name.is_some()
					&& !names[..at].contains(name)
					&& !matches.iter().any(|given| given.param as usize == at)
			})
			.filter_map(|(_, &name)| {
				let name = self.builder.strings.resolve(name?).unwrap();
				Some(format!("`{name}`"))
			})
			.collect();
		if !missing.is_empty() {
			let owner_text = self.describe_owner(owner);
			let mut diagnostic = Diagnostic::error()
				.with_code(DiagnosticCode::MissingArguments.code())
				.with_message(format!(
					"missing argument{} {} for {owner_text}",
					if missing.len() == 1 { "" } else { "s" },
					missing.join(", "),
				))
				.with_label(Label::primary(self.scope.file_id, span));
			diagnostic.labels.extend(self.declared_here(owner));
			self.sema.diagnostics.push(diagnostic);
		}
		matches
	}

	/// How a diagnostic names `owner`: "function `f`", "the loop".
	fn describe_owner(&self, owner: NamedOwner) -> String {
		match owner {
			NamedOwner::Call(kind) => format!(
				"{} `{}`",
				kind.describe(),
				kind.name(self.builder.strings, self.sema)
			),
			NamedOwner::Loop(_) => "the loop".to_string(),
		}
	}

	/// A label at where `owner` declares its names: a call target's
	/// declaration, a loop's parameters (none for a loop without any).
	fn declared_here(&self, owner: NamedOwner) -> Option<Label<FileId>> {
		let span = match owner {
			NamedOwner::Call(kind) => {
				return Some(kind.declared_here(self.sema));
			}
			NamedOwner::Loop(scope) => {
				let mut params = self.body.scope_locals(scope);
				let first = self.body.local(params.next()?).name.span;
				let last = params
					.last()
					.map_or(first, |param| self.body.local(param).name.span);
				TextSpan::new(first.start, last.end)
			}
		};
		Some(
			Label::secondary(self.scope.file_id, span)
				.with_message("declared here"),
		)
	}

	/// A function's parameter frames: its whole chain, which its type
	/// arguments instantiate, and its own frame (`ROOT` when it declares no
	/// parameters, which then stores its parent's frame).
	pub(super) fn function_frames(
		&self,
		function: FunctionIdx,
	) -> (GenericFrameIdx, GenericFrameIdx) {
		let frame = self.sema.functions[usize::from(function)].generic_params;
		let own = if frame != GenericFrameIdx::ROOT
			&& self.sema.generic_frames.owner(frame)
				== GenericFrameOwner::Function(function)
		{
			frame
		} else {
			GenericFrameIdx::ROOT
		};
		(frame, own)
	}

	/// `ty`, written with the parameters of `frame`, with `args` for them. A
	/// type argument that failed makes the whole type `ERROR`.
	pub(super) fn instantiate(
		&mut self,
		ty: FrameType,
		args: &[TypeIndex],
	) -> TypeIndex {
		let ty = self.sema.instantiate(ty, args);
		let ty = self.infer.resolve(&mut self.sema.types, ty);
		let ty = self.context().normalized(ty);
		self.sema.types.collapse_error(ty)
	}

	fn report_argument_count(
		&mut self,
		target: &CallTarget,
		expected: usize,
		found: usize,
		span: TextSpan,
	) {
		let plural = |n: usize| if n == 1 { "" } else { "s" };
		let (kind, target_name) = (
			target.kind.describe(),
			target.kind.name(self.builder.strings, self.sema),
		);
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::ArgumentCountMismatch.code())
				.with_message(format!(
					"{kind} `{target_name}` takes {expected} argument{} but \
					 {found} {} supplied",
					plural(expected),
					if found == 1 { "was" } else { "were" }
				))
				.with_label(
					Label::primary(self.scope.file_id, span).with_message(
						format!(
							"expected {expected} argument{}, found {found}",
							plural(expected)
						),
					),
				)
				.with_label(target.kind.declared_here(self.sema)),
		);
	}
}

/// What a value is called through.
enum ValueCallee {
	/// `Call::call` of the value's type: its impl's, or the trait's
	/// declaration over `[V]` for an abstract `V: Call` or a function item.
	Call(Callee),
	/// A function reference, `func(A) -> R`, which is callable by a compiler
	/// rule.
	Reference { param: TypeIndex, result: TypeIndex },
}

impl BodyBuilder<'_, '_> {
	/// `v(a, b)` where `v` is a value, checked already: a local, a constant,
	/// or a computed callee. Its type says how it is called: through its
	/// `Call` impl, with the value as `self` and the arguments forming its
	/// `Args`, or as a function reference. A function item's arguments are
	/// its function's, by position or by name; any other type's form `Args`
	/// as a parameter list forms a function's type: none give `()`, one
	/// gives it whole, several give the elements of a tuple.
	pub(super) fn build_value_call(
		&mut self,
		value: ExprIdx,
		arguments: Arguments<'_>,
		span: TextSpan,
	) -> ExprIdx {
		let ty = self.require_known_head(self.body.ty(value));
		if ty == TypeIndex::ERROR {
			self.build_unchecked_arguments(arguments);
			return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
		}
		let ty = self.context().normalized(ty);
		let callee = self.value_callee(value, ty);
		let item = match *self.sema.types.resolve(ty) {
			Type::Function {
				func_index,
				type_args,
			} => Some((func_index, type_args)),
			_ => None,
		};
		let callee = match (callee, arguments.kind, item) {
			(None, ..) => {
				self.build_unchecked_arguments(arguments);
				return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
			}
			(Some(_), ArgumentList::Named(_), None) => {
				self.report_named_value_call(ty, span);
				self.build_unchecked_arguments(arguments);
				return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
			}
			(
				Some(ValueCallee::Reference { param, result }),
				ArgumentList::Positional(values),
				_,
			) => {
				let args = self.build_packed_arguments(
					ty,
					param,
					values,
					span,
					arguments.span,
				);
				let kind = ExprKind::CallRef {
					callee: value,
					args,
				};
				return self.body.push(kind, result, span);
			}
			(Some(ValueCallee::Call(callee)), ..) => callee,
			(
				Some(ValueCallee::Reference { .. }),
				ArgumentList::Named(_),
				_,
			) => {
				unreachable!("a function reference is not an item")
			}
		};
		let (packed, result) = match (item, arguments.kind) {
			(Some((function, type_args)), _) => {
				self.build_item_arguments(function, type_args, arguments, span)
			}
			// Read from the trait, not the impl's `call`, whose shape nothing
			// has checked yet.
			(None, ArgumentList::Positional(values)) => {
				let intrinsics = &self.sema.decls.intrinsics;
				let (args, result) =
					(intrinsics.call_args, intrinsics.call_result);
				let args_type = self.call_projection(ty, args);
				let packed = self.build_packed_arguments(
					ty,
					args_type,
					values,
					span,
					arguments.span,
				);
				(packed, self.call_projection(ty, result))
			}
			(None, ArgumentList::Named(_)) => unreachable!("reported above"),
		};
		let value_span = self.body.span(value);
		let type_args =
			self.sema
				.generic_args
				.push(callee.type_args.iter().map(|&arg| {
					let arg = arg
						.expect("a `Call` method has no parameters of its own");
					(arg, value_span)
				}));
		let kind =
			self.call_node(callee.function, type_args, Some(value), packed);
		self.body.push(kind, result, span)
	}

	/// The `Args` of a call of the item of `function`, applied to
	/// `type_args`, and its `Result`: the arguments are checked as a call of
	/// the function checks them, by position or by name, and placed where its
	/// parameter list puts them. Both types are read from the function, whose
	/// bounds were proven where the item was named. Called as a value, it
	/// takes plain values and gives its whole `Call::Result`, `&mut`
	/// parameters' copy-outs included: modes belong to calls by name.
	fn build_item_arguments(
		&mut self,
		function: FunctionIdx,
		type_args: TypeList,
		arguments: Arguments<'_>,
		span: TextSpan,
	) -> (ExprIdx, TypeIndex) {
		let target = CallTarget::function_value(self.sema, function);
		let mut type_args: SmallVec<[TypeIndex; 4]> =
			self.sema.types.list(type_args).into();
		let mut given = GivenArguments::new();
		let reported = self.build_arguments(
			&target,
			&mut type_args,
			arguments,
			&mut given,
			span,
		);
		self.expect_arguments(target.generic_frame(), &type_args, &mut given);
		let call_result = self.sema.decls.functions[usize::from(function)]
			.function_impls
			.result_assoc_type_index;
		let call_result = self.sema.alias(call_result).and_then(|alias| {
			Some(FrameType::new(alias.generic_params, alias.value?))
		});
		let result = match call_result {
			Some(call_result) => self.instantiate(call_result, &type_args),
			None => TypeIndex::ERROR,
		};
		let args = self.arguments_value(
			&target,
			&type_args,
			&given,
			0,
			reported,
			arguments.span,
		);
		(args, result)
	}

	/// `<ty as Call>::{assoc}`, normalized; `ERROR` when core declares no such
	/// member.
	fn call_projection(
		&mut self,
		ty: TypeIndex,
		assoc: Option<AliasIdx>,
	) -> TypeIndex {
		let Some(assoc_type_index) = assoc else {
			return TypeIndex::ERROR;
		};
		let projection =
			self.sema.types.intern_projection(assoc_type_index, ty);
		let projection = self.context().normalized(projection);
		self.sema.types.collapse_error(projection)
	}

	/// A call's arguments as a tuple of `values`, spanning them, or the
	/// supplied `span` for none. A written call supplies its argument-list
	/// span so the tuple does not hide the call's result in `operand_of`.
	pub(super) fn pack(
		&mut self,
		values: impl IntoIterator<Item = ExprIdx>,
		order: ElementOrder,
		ty: TypeIndex,
		span: TextSpan,
	) -> ExprIdx {
		let elements = self.body.push_args(values);
		let span = match self.body.args(elements) {
			[first, .., last] => TextSpan::new(
				self.body.span(*first).start,
				self.body.span(*last).end,
			),
			&[only] => self.body.span(only),
			[] => span,
		};
		self.body
			.push(ExprKind::Tuple { elements, order }, ty, span)
	}

	/// How a value of type `ty` is called, or `None` when it cannot be
	/// (reported, unless `ty` is an error).
	fn value_callee(
		&mut self,
		value: ExprIdx,
		ty: TypeIndex,
	) -> Option<ValueCallee> {
		if self.sema.types.has_error(ty) {
			return None;
		}
		let call = self.sema.decls.intrinsics.call.and_then(|call_trait| {
			let members =
				&self.sema.decls.traits[usize::from(call_trait)].members;
			members.iter().find_map(|member| match member.kind {
				MemberKind::Method(function) => Some((call_trait, function)),
				_ => None,
			})
		});
		let Some((call_trait, declaration)) = call else {
			self.report_not_callable(value, ty);
			return None;
		};
		// A trait's declaration is selected over `[Self]`.
		let over_self = |sema| Callee::new(sema, declaration, &[ty], 1);
		// A function item's impl is its own, which requires its function's
		// bounds, proven where the item was named.
		if let Type::Function { .. } = self.sema.types.resolve(ty) {
			return Some(ValueCallee::Call(over_self(self.sema)));
		}
		let found = if self.sema.types.needs_context(ty) {
			Ok(None)
		} else {
			self.sema.find_trait_impl_query(
				self.builder.strings,
				self.assumption_env,
				ty,
				call_trait,
			)
		};
		let callee = match found {
			Ok(Some(TraitImplLookup::Concrete { impl_index, args })) => {
				match self.sema.decls.select_trait_member(
					impl_index,
					MemberKind::Method(declaration),
				) {
					TraitMemberSelection::Impl(
						MemberKind::Method(function)
						| MemberKind::Function(function),
					) => Callee::new(self.sema, function, &args, args.len()),
					_ => over_self(self.sema),
				}
			}
			Ok(Some(TraitImplLookup::Abstract)) => over_self(self.sema),
			Ok(Some(TraitImplLookup::Builtin)) => {
				let Type::TypedFuncref { param, result } =
					*self.sema.types.resolve(ty)
				else {
					unreachable!(
						"only a function reference is called by a rule"
					)
				};
				return Some(ValueCallee::Reference { param, result });
			}
			Ok(None) => {
				self.report_not_callable(value, ty);
				return None;
			}
			Err(error) => {
				let reference =
					SourceSpan::new(self.scope.file_id, self.body.span(value));
				match error {
					SolverError::Overflow => {
						self.sema
							.diagnostics
							.push(self.sema.overflow_diagnostic(reference));
					}
					SolverError::Cycle(cycle) => {
						self.sema.diagnostics.push(self.sema.cycle_diagnostic(
							self.builder.strings,
							self.assumption_env,
							&cycle,
							reference,
						));
					}
					_ => {}
				}
				return None;
			}
		};
		Some(ValueCallee::Call(callee))
	}

	/// The value of `args_type`, the one parameter type a called value takes,
	/// from its written arguments: one argument is it whole, any other number
	/// are the elements of a tuple, which is `ERROR` when they cannot form it
	/// (reported).
	fn build_packed_arguments(
		&mut self,
		callee_type: TypeIndex,
		args_type: TypeIndex,
		arguments: &[ast::ExprId],
		span: TextSpan,
		arguments_span: TextSpan,
	) -> ExprIdx {
		if let [argument] = arguments {
			let value = self.build(*argument, Some(args_type));
			return self.expect(value, args_type);
		}
		let element_types = match *self.sema.types.resolve(args_type) {
			Type::Tuple { elements } if elements.len() == arguments.len() => {
				Some(elements)
			}
			_ => None,
		};
		if element_types.is_none() && args_type != TypeIndex::ERROR {
			self.report_value_argument_count(
				callee_type,
				args_type,
				arguments.len(),
				span,
			);
		}
		// Built before they are packed: building each borrows the body.
		let values: Vec<ExprIdx> = arguments
			.iter()
			.enumerate()
			.map(|(at, argument)| {
				let hint = element_types.map_or(TypeIndex::ERROR, |types| {
					self.sema.types.list(types)[at]
				});
				let value = self.build(*argument, Some(hint));
				self.expect(value, hint)
			})
			.collect();
		let ty = match element_types {
			Some(_) => args_type,
			None => TypeIndex::ERROR,
		};
		self.pack(values, ElementOrder::InOrder, ty, arguments_span)
	}

	/// Checks the arguments of a call that has no target, for their own
	/// diagnostics.
	pub(super) fn build_unchecked_arguments(
		&mut self,
		arguments: Arguments<'_>,
	) {
		match arguments.kind {
			ArgumentList::Positional(arguments) => {
				for argument in arguments {
					self.build(*argument, Some(TypeIndex::ERROR));
				}
			}
			ArgumentList::Named(arguments) => {
				for &value in self.ast().list(arguments.values) {
					self.build(value, Some(TypeIndex::ERROR));
				}
			}
		}
	}

	fn report_not_callable(&mut self, value: ExprIdx, ty: TypeIndex) {
		let ty = self
			.sema
			.type_formatter_in(self.builder.strings, self.assumption_env)
			.display_type(ty);
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::TraitBoundViolation.code())
				.with_message(format!(
					"the trait bound `{ty}: Call` is not satisfied"
				))
				.with_label(
					Label::primary(self.scope.file_id, self.body.span(value))
						.with_message(format!(
							"the trait `Call` is not implemented for `{ty}`"
						)),
				),
		);
	}

	fn report_named_value_call(&mut self, ty: TypeIndex, span: TextSpan) {
		let ty = self
			.sema
			.type_formatter_in(self.builder.strings, self.assumption_env)
			.display_type(ty);
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::PositionalOnlyCall.code())
				.with_message(format!(
					"a value of type `{ty}` is called through `Call`, so it is \
					 called by position"
				))
				.with_label(Label::primary(self.scope.file_id, span)),
		);
	}

	fn report_value_argument_count(
		&mut self,
		callee_type: TypeIndex,
		args_type: TypeIndex,
		found: usize,
		span: TextSpan,
	) {
		let expected = match *self.sema.types.resolve(args_type) {
			Type::Tuple { elements } if elements.is_empty() => {
				"no arguments".to_string()
			}
			Type::Tuple { elements } => {
				format!("1 or {} arguments", elements.len())
			}
			_ => "1 argument".to_string(),
		};
		let formatter = self
			.sema
			.type_formatter_in(self.builder.strings, self.assumption_env);
		let (callee_type, args_type) = (
			formatter.display_type(callee_type),
			formatter.display_type(args_type),
		);
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::ArgumentCountMismatch.code())
				.with_message(format!(
					"a value of type `{callee_type}` is called with \
					 `{args_type}`, but {found} arguments were supplied"
				))
				.with_label(
					Label::primary(self.scope.file_id, span)
						.with_message(format!("expected {expected}")),
				),
		);
	}
}
