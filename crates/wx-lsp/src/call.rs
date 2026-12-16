//! Call-site signatures shared by signature help and named-argument
//! completion. The server assembles this data on demand from checked calls;
//! no extra information is recorded while checking.

use string_interner::symbol::SymbolU32;
use wx_compiler::ast::{AST, ArgumentList, ExprId, Expression, StringInterner};
use wx_compiler::tir::{
	BindingMode, Body, BodyOwner, Call, Definition, FrameTypeList, FunctionIdx,
	GenericFrameIdx, Operand, Semantics, StructIdx, Type, TypeIndex,
};

/// One parameter in a [`CallSignature`].
#[derive(Clone, Copy)]
pub(crate) struct CallParameter {
	pub(crate) name: Option<SymbolU32>,
	pub(crate) mode: BindingMode,
	pub(crate) ty: TypeIndex,
}

/// Call-site types and the definition used to present a signature. Receiver
/// omission and fallback to declared generic names are server presentation
/// choices; the compiler supplies the checked call and type operations.
pub(crate) struct CallSignature {
	pub(crate) parameters: Vec<CallParameter>,
	pub(crate) result: TypeIndex,
	pub(crate) definition: Option<Definition>,
	/// A single written tuple supplies the complete parameter list.
	pub(crate) whole_argument: bool,
}

/// A resolved declared call target, carrying only `Copy` indices so parameter
/// metadata can be read directly from `Semantics` without cloning.
#[derive(Clone, Copy)]
enum ResolvedTarget {
	Function {
		function: FunctionIdx,
		skipped: usize,
	},
	Constructor(StructIdx),
}

impl ResolvedTarget {
	fn definition(self, sema: &Semantics) -> Definition {
		match self {
			Self::Function { function, .. } => Definition::Item(
				sema.decls.functions[usize::from(function)].loc,
			),
			Self::Constructor(structure) => {
				Definition::Item(sema.decls.structs[usize::from(structure)].loc)
			}
		}
	}

	fn params(self, sema: &Semantics) -> FrameTypeList {
		match self {
			Self::Function { function, .. } => {
				sema.functions[usize::from(function)].param_types()
			}
			Self::Constructor(structure) => {
				sema.structs[usize::from(structure)].field_types()
			}
		}
	}

	fn skipped(self) -> usize {
		match self {
			Self::Function { skipped, .. } => skipped,
			Self::Constructor(_) => 0,
		}
	}

	fn param_name(self, sema: &Semantics, at: usize) -> Option<SymbolU32> {
		let names = match self {
			Self::Function { function, .. } => {
				let decl = &sema.decls.functions[usize::from(function)];
				sema.decls.params.names(decl.params)
			}
			Self::Constructor(structure) => {
				let decl = &sema.decls.structs[usize::from(structure)];
				sema.decls.fields.names(decl.fields)
			}
		};
		names.get(at).copied().flatten()
	}

	fn param_mode(self, sema: &Semantics, at: usize) -> BindingMode {
		match self {
			Self::Function { function, .. } => {
				sema.functions[usize::from(function)].param_mode(at)
			}
			Self::Constructor(_) => BindingMode::Owned,
		}
	}

	fn instantiate_result(
		self,
		sema: &mut Semantics,
		args: &[TypeIndex],
	) -> TypeIndex {
		match self {
			Self::Function { function, .. } => {
				let ret = sema.functions[usize::from(function)].return_type();
				sema.instantiate(ret, args)
			}
			Self::Constructor(structure) => {
				sema.types.intern_struct(structure, args)
			}
		}
	}
}

pub(crate) fn signature(
	sema: &mut Semantics,
	strings: &StringInterner,
	owner: BodyOwner,
	ast: &AST,
	call: ExprId,
) -> Option<CallSignature> {
	let Expression::Call { callee, arguments } = ast.expr(call) else {
		return None;
	};
	let body = sema.owner_body(owner)?;
	let Operand::Value(value) = body.operand_of(ast, call)? else {
		return None;
	};
	let checked = sema.call_of(owner, value)?;
	let whole_argument = is_whole_argument(
		sema,
		body,
		ast,
		ast.argument_list(arguments),
		&checked,
	);

	let (target, raw_args) = match checked {
		Call::Reference { callee, .. } => {
			return reference_signature(sema, body, callee, whole_argument);
		}
		Call::Function {
			function,
			type_args,
			receiver,
			..
		} => {
			// Calling a function item uses its declared parameter list. The
			// checked node reaches it through `Call::call`, whose packed Args
			// describe implementation rather than how this call is written.
			let item = receiver.and_then(|_| {
				let operand = body.operand_of(ast, callee)?;
				match *sema.types.resolve(body.operand_ty(operand)) {
					Type::Function {
						func_index,
						type_args,
					} => Some((func_index, type_args)),
					_ => None,
				}
			});
			match item {
				Some((function, type_args)) => (
					ResolvedTarget::Function {
						function,
						skipped: 0,
					},
					sema.types.list(type_args),
				),
				None => (
					ResolvedTarget::Function {
						function,
						skipped: usize::from(receiver.is_some()),
					},
					sema.generic_args.types(type_args),
				),
			}
		}
		Call::Constructor { structure, .. } => {
			let ty = body.operand_ty(Operand::Value(value));
			let raw_args = match *sema.types.resolve(ty) {
				Type::Struct { type_args, .. } => sema.types.list(type_args),
				_ => sema.generic_frames.identity_args(
					sema.structs[usize::from(structure)].generic_params,
				),
			};
			(ResolvedTarget::Constructor(structure), raw_args)
		}
	};

	let params = target.params(sema);
	let args = resolve_type_args(sema, raw_args, params.frame());
	let skipped = target.skipped();
	let mut parameters =
		Vec::with_capacity(params.len().saturating_sub(skipped));
	for at in skipped..params.len() {
		let name = target.param_name(sema, at);
		let mode = target.param_mode(sema, at);
		let ty = params.get(&sema.types, at);
		let ty = sema.instantiate(ty, &args);
		let ty = sema.normalize_in_body(strings, owner, ty).unwrap_or(ty);
		parameters.push(CallParameter { name, mode, ty });
	}
	let result = target.instantiate_result(sema, &args);
	let result = sema
		.normalize_in_body(strings, owner, result)
		.unwrap_or(result);

	Some(CallSignature {
		parameters,
		result,
		definition: Some(target.definition(sema)),
		whole_argument,
	})
}

fn is_whole_argument(
	sema: &Semantics,
	body: &Body,
	ast: &AST,
	arguments: ArgumentList<'_>,
	checked: &Call,
) -> bool {
	let packed = match *checked {
		Call::Function { arguments, .. }
		| Call::Reference { arguments, .. } => arguments,
		Call::Constructor { fields, .. } => fields,
	};
	match arguments {
		ArgumentList::Positional(&[arg]) => {
			body.operand_of(ast, arg) == Some(packed)
				&& matches!(
					*sema.types.resolve(body.operand_ty(packed)),
					Type::Tuple { .. }
				)
		}
		_ => false,
	}
}

fn resolve_type_args(
	sema: &Semantics,
	raw_args: &[TypeIndex],
	frame: GenericFrameIdx,
) -> Vec<TypeIndex> {
	let identity = sema.generic_frames.identity_args(frame);
	raw_args
		.iter()
		.enumerate()
		.map(|(at, &arg)| {
			if sema.types.has_error(arg) {
				identity[at]
			} else {
				arg
			}
		})
		.collect()
}

fn reference_signature(
	sema: &Semantics,
	body: &Body,
	callee: Operand,
	whole_argument: bool,
) -> Option<CallSignature> {
	let Type::TypedFuncref { param, result } =
		*sema.types.resolve(body.operand_ty(callee))
	else {
		return None;
	};
	let parameters = match *sema.types.resolve(param) {
		Type::Tuple { elements } => sema
			.types
			.list(elements)
			.iter()
			.map(|&ty| CallParameter {
				name: None,
				mode: BindingMode::Owned,
				ty,
			})
			.collect(),
		_ => vec![CallParameter {
			name: None,
			mode: BindingMode::Owned,
			ty: param,
		}],
	};
	Some(CallSignature {
		parameters,
		result,
		definition: None,
		whole_argument,
	})
}
