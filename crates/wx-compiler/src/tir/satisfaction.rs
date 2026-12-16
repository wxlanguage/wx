//! Trait-bound satisfaction: does a resolved type actually satisfy a
//! required trait? The question everything else that checks a bound —
//! impl-target validation, call-site type-argument checking, `where`-clause
//! verification — will eventually go through, once any of those exist.
//!
//! Concrete membership uses dispatch candidate discovery followed by full
//! impl-target matching. Abstract membership reads the same clauses as
//! normalization and member lookup. A bound's bindings are proven too: an
//! equality by comparing the normalized projection with the written value, a
//! nested bound on the projection. That proof is `Solver::satisfies_clauses`,
//! shared with impl selection; this module reports its failures. Impl
//! conformance (`conformance.rs`) proves an impl's associated values and its
//! target's supertraits through the same check.

use codespan_reporting::diagnostic::Diagnostic;
use smallvec::SmallVec;

use super::clauses::{AssumptionEnvIdx, PublishedClauses, SourceClauseId};
use string_interner::symbol::SymbolU32;

use super::decls::{DeclKind, Declarations, MemberKind, TraitIdx};
use super::eval::const_param_bits;
use super::impls::ImplTarget;
use super::literals::{
	ExactValue, NotRepresentable, RejectedValue, Represented,
};
use super::members::{MemberLookup, report_no_such_type_member};
use super::obligations::{BoundRequirements, TypeObligation};
use super::resolutions::{Definition, Reference, Site};
use super::signatures::{LexicalScope, Semantics};
use super::solver::{
	NormalizationDepth, RewriteMode, SolverError, Subjects, UnsatisfiedClause,
};
use super::types::{
	GenericArgs, GenericFrameIdx, GenericParamDecl, ParamKind, Type, TypeIndex,
};
use crate::ast::{self, Keyword, Spanned, StringInterner};
use crate::diagnostics::{DiagnosticCode, SourceSpan, TextSpan};
use crate::tir::clauses::{
	BindingRef, BindingRequirement, RepresentableSource,
};
use crate::tir::types::GenericFrameOwner;
use crate::vfs::FileId;

impl Semantics {
	/// Records the check of `requirements` in `obligations`, for whoever
	/// lowers it to check. Construction never decides a bound: the argument
	/// is kept as written, and a failure is diagnosed later without
	/// rewriting it.
	pub(super) fn record_bounds_check(
		&mut self,
		obligations: &mut Vec<TypeObligation>,
		frame: GenericFrameIdx,
		requirements: BoundRequirements,
		reference: SourceSpan,
		owner: GenericFrameOwner,
	) {
		obligations.push(TypeObligation::Bounds {
			frame,
			requirements,
			reference,
			owner,
		});
	}

	/// Checks `args`, resolved from `written` as `bind_type_args` bound them
	/// to `params_frame`, `owner`'s own frame (`ROOT` when it declares no
	/// parameters). Each is checked against its parameter's kind, and the
	/// frame's bounds are recorded, each failure reported at the argument it
	/// is about, so `T: A + B` is two reports when an argument satisfies
	/// neither. `parent_args` are the arguments of the frames around
	/// `params_frame`, outer first, which a bound may name; a failure about
	/// one is reported at the segment.
	pub(super) fn check_type_args(
		&mut self,
		strings: &StringInterner,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		asts: &[ast::AST],
		segment: &ast::PathSegment,
		params_frame: GenericFrameIdx,
		parent_args: &[TypeIndex],
		written: &[Option<ast::GenericArgument>],
		args: &mut [TypeIndex],
		owner: GenericFrameOwner,
	) {
		if params_frame == GenericFrameIdx::ROOT {
			return;
		}
		self.check_argument_kinds(
			strings,
			obligations,
			scope,
			asts,
			params_frame,
			written,
			args,
		);
		debug_assert_eq!(
			parent_args.len(),
			self.generic_frames.parent_count(params_frame),
			"a bound is substituted over the frame's whole chain"
		);
		let parents = parent_args.iter().map(|&ty| (ty, segment.ident.span));
		let ast = &asts[scope.file_id.as_usize()];
		let written = written.iter().map(|&argument| {
			argument.map_or(segment.ident.span, |argument| {
				ast.generic_argument_span(argument)
			})
		});
		let generic_args = self
			.generic_args
			.push(parents.chain(args.iter().copied().zip(written)));
		self.record_bounds_check(
			obligations,
			scope.generic_frame,
			BoundRequirements::Frame {
				frame: params_frame,
				args: generic_args,
			},
			SourceSpan::new(scope.file_id, segment.ident.span),
			owner,
		);
	}

	/// Whether each of `args`, resolved from `written` for `params_frame`'s
	/// own parameters in slot order, is of its parameter's kind: a type for a type parameter, a
	/// constant for a constant one. A literal is checked against the declared
	/// type here, where its sign is still written; a named constant records
	/// that its type is the declared one (`TypeObligation::ConstantType`).
	/// An argument that does not fit is reported and made `ERROR`.
	pub(super) fn check_argument_kinds(
		&mut self,
		strings: &StringInterner,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		asts: &[ast::AST],
		params_frame: GenericFrameIdx,
		written: &[Option<ast::GenericArgument>],
		args: &mut [TypeIndex],
	) {
		let ast = &asts[scope.file_id.as_usize()];
		for (index, (arg, &written)) in args.iter_mut().zip(written).enumerate()
		{
			// A parameter left out has nothing written to check.
			let Some(written) = written else {
				continue;
			};
			let index = u32::try_from(index).unwrap();
			let site = SourceSpan::new(
				scope.file_id,
				ast.generic_argument_span(written),
			);
			let param = self.generic_frames.params(params_frame)
				[index as usize]
				.name
				.inner;
			let fits = match (
				self.generic_frames.param_kind(params_frame, index),
				written,
			) {
				(ParamKind::Type, _) if self.is_constant_type(*arg) => {
					self.diagnostics.push(report_argument_kind(
						strings,
						site,
						param,
						"a type",
						"a constant",
					));
					false
				}
				(ParamKind::Type, ast::GenericArgument::Type(_)) => true,
				(ParamKind::Type, ast::GenericArgument::Const(_)) => {
					self.diagnostics.push(report_argument_kind(
						strings,
						site,
						param,
						"a type",
						"a constant",
					));
					false
				}
				// `_` leaves either kind to be inferred.
				(ParamKind::Const { .. }, ast::GenericArgument::Type(ty))
					if matches!(ast.ty(ty), ast::TypeExpression::Infer) =>
				{
					true
				}
				(ParamKind::Const { ty }, ast::GenericArgument::Type(_))
					if self.is_constant_type(*arg) =>
				{
					if ty != TypeIndex::ERROR {
						obligations.push(TypeObligation::ConstantType {
							frame: scope.generic_frame,
							constant: *arg,
							expected: ty,
							reference: site,
						});
					}
					true
				}
				// An argument whose type expression already failed to resolve
				// (`ERROR`) was reported at its own error.
				(ParamKind::Const { .. }, ast::GenericArgument::Type(_))
					if *arg == TypeIndex::ERROR =>
				{
					true
				}
				(ParamKind::Const { .. }, ast::GenericArgument::Type(_)) => {
					self.diagnostics.push(report_argument_kind(
						strings,
						site,
						param,
						"a constant",
						"a type",
					));
					false
				}
				(
					ParamKind::Const { ty },
					ast::GenericArgument::Const(constant),
				) => {
					ty == TypeIndex::ERROR
						|| self.check_constant_argument(
							strings,
							obligations,
							scope,
							site,
							ty,
							ast.constant(constant),
							arg,
						)
				}
			};
			if !fits {
				*arg = TypeIndex::ERROR;
			}
		}
	}

	/// Whether the constant argument `written`, resolved as `arg`, can be a
	/// constant parameter of type `ty`. A literal's `arg` becomes its
	/// value's bits in `ty` (`const_param_bits`), which a negative one could
	/// not be before its type was known.
	#[allow(clippy::too_many_arguments)]
	pub(super) fn check_constant_argument(
		&mut self,
		strings: &StringInterner,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		site: SourceSpan,
		ty: TypeIndex,
		written: ast::ConstArgument,
		arg: &mut TypeIndex,
	) -> bool {
		// What a literal of another kind is, for the mismatch: its kind, or a
		// string's bytes.
		let (value, found) = match written {
			ast::ConstArgument::Literal(ast::Literal::Int(magnitude)) => (
				ExactValue::Integer(i128::from(magnitude)),
				TypeIndex::CONST_INT,
			),
			ast::ConstArgument::Literal(ast::Literal::NegInt(magnitude)) => (
				ExactValue::Integer(-i128::from(magnitude)),
				TypeIndex::CONST_INT,
			),
			ast::ConstArgument::Literal(ast::Literal::Char) => {
				// An invalid character was reported where it was resolved.
				let Type::CharValue(code_point) = *self.types.resolve(*arg)
				else {
					return true;
				};
				(ExactValue::Char(code_point), TypeIndex::CONST_CHAR)
			}
			ast::ConstArgument::Literal(
				ast::Literal::Float | ast::Literal::String,
			) => {
				let found = match written {
					ast::ConstArgument::Literal(ast::Literal::Float) => {
						TypeIndex::CONST_FLOAT
					}
					// Its bytes' array, or `ERROR` when it was reported.
					_ => *arg,
				};
				if found != TypeIndex::ERROR {
					let formatter =
						self.type_formatter_in(strings, AssumptionEnvIdx::ROOT);
					self.diagnostics.push(super::literals::report_mismatch(
						&formatter, site, ty, found,
					));
				}
				return false;
			}
			// Reported where it was resolved.
			_ if *arg == TypeIndex::ERROR => {
				return true;
			}
			// A named constant: its type is checked once types are known.
			_ => {
				obligations.push(TypeObligation::ConstantType {
					frame: scope.generic_frame,
					constant: *arg,
					expected: ty,
					reference: site,
				});
				return true;
			}
		};
		if ty == TypeIndex::CONST_INT {
			if let ExactValue::Integer(value) = value {
				*arg = self.types.intern(Type::exact_int(value));
				return true;
			}
			let formatter =
				self.type_formatter_in(strings, AssumptionEnvIdx::ROOT);
			self.diagnostics.push(super::literals::report_mismatch(
				&formatter, site, ty, found,
			));
			return false;
		}
		if ty == TypeIndex::CONST_CHAR {
			if let ExactValue::Char(ch) = value {
				*arg = self.types.intern(Type::CharValue(ch));
				return true;
			}
			let formatter =
				self.type_formatter_in(strings, AssumptionEnvIdx::ROOT);
			self.diagnostics.push(super::literals::report_mismatch(
				&formatter, site, ty, found,
			));
			return false;
		}
		// An integer is an integer type's; a character a `Char`'s or an
		// integer type's. `Bool` has no literal: it is `const True`.
		let kind_fits = match value {
			ExactValue::Integer(_) => ty.is_integer(),
			ExactValue::Char(_) => ty.is_integer() || ty == TypeIndex::CHAR,
			ExactValue::Float(_) => false,
		};
		let checked = match kind_fits {
			false => Err(NotRepresentable::WrongKind),
			true => self.check_representable(
				strings,
				AssumptionEnvIdx::ROOT,
				ty,
				value,
				Represented::Unnamed,
				site,
			),
		};
		match checked {
			Ok(()) => {}
			Err(NotRepresentable::Report(diagnostic)) => {
				self.diagnostics.push(diagnostic);
				return false;
			}
			Err(NotRepresentable::WrongKind) => {
				let formatter =
					self.type_formatter_in(strings, AssumptionEnvIdx::ROOT);
				self.diagnostics.push(super::literals::report_mismatch(
					&formatter, site, ty, found,
				));
				return false;
			}
		}
		// A character stays its code point for a `Char`; an integer becomes
		// its value's bits in its type.
		let value = match value {
			ExactValue::Integer(value) => value,
			ExactValue::Char(value) if ty.is_integer() => {
				i128::from(u32::from(value))
			}
			ExactValue::Char(_) | ExactValue::Float(_) => return true,
		};
		*arg = self.types.intern(Type::value(const_param_bits(value, ty)));
		true
	}

	/// Checks the names of `segment`'s named type arguments against
	/// `params_frame`, `owner`'s own frame: each is recorded as a reference
	/// to the parameter it names, and a name no parameter has, a name given
	/// twice, and, when `omitted` is `Missing`, a parameter left out are
	/// reported. Positional arguments have no names to check.
	pub(super) fn check_type_arg_names(
		&mut self,
		strings: &StringInterner,
		scope: LexicalScope,
		asts: &[ast::AST],
		segment: &ast::PathSegment,
		params_frame: GenericFrameIdx,
		owner: GenericFrameOwner,
		omitted: OmittedTypeArgs,
	) {
		let ast = &asts[scope.file_id.as_usize()];
		let Some(labels) =
			ast.segment_type_args(segment).and_then(|a| a.labels)
		else {
			return;
		};
		let labels = ast.list(labels);
		let Self {
			generic_frames,
			decls,
			diagnostics,
			resolutions,
			..
		} = self;
		let params = generic_frames.params(params_frame);
		let declared_at = owner.name(decls).map(|declared| {
			SourceSpan::new(owner.file_id(decls), declared.span)
				.secondary_label()
				.with_message(format!("{} defined here", owner.noun()))
		});
		let target = strings.resolve(segment.ident.inner).unwrap();
		for (at, &name) in labels.iter().enumerate() {
			let site = SourceSpan::new(scope.file_id, name.span);
			let text = strings.resolve(name.inner).unwrap();
			let Some(index) = params
				.iter()
				.position(|param| param.name.inner == name.inner)
			else {
				diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::UnknownParameterName.code())
						.with_message(format!(
							"{} `{target}` has no generic parameter named `{text}`",
							owner.noun()
						))
						.with_labels(
							std::iter::once(site.primary_label())
								.chain(declared_at.clone())
								.collect(),
						),
				);
				continue;
			};
			// A label, as a named argument's parameter is: a shorthand's name
			// is also its value.
			resolutions.record(
				Site::Label(site),
				Reference::GenericParam {
					frame: params_frame,
					index: u32::try_from(index).unwrap(),
				},
			);
			if let Some(first) = labels[..at]
				.iter()
				.find(|earlier| earlier.inner == name.inner)
			{
				diagnostics.push(
					Diagnostic::error()
						.with_code(
							DiagnosticCode::DuplicateNamedArgument.code(),
						)
						.with_message(format!(
							"type argument `{text}` given more than once"
						))
						.with_labels(vec![
							site.primary_label(),
							SourceSpan::new(scope.file_id, first.span)
								.secondary_label()
								.with_message("first given here"),
						]),
				);
			}
		}
		if let OmittedTypeArgs::Missing = omitted {
			let missing: Vec<String> = params
				.iter()
				.filter(|param| {
					!labels.iter().any(|label| label.inner == param.name.inner)
				})
				.map(|param| {
					format!("`{}`", strings.resolve(param.name.inner).unwrap())
				})
				.collect();
			if !missing.is_empty() {
				diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::MissingArguments.code())
						.with_message(format!(
							"missing type argument{} {} for {} `{target}`",
							if missing.len() == 1 { "" } else { "s" },
							missing.join(", "),
							owner.noun(),
						))
						.with_labels(
							std::iter::once(
								SourceSpan::new(
									scope.file_id,
									ast.type_args_span(segment),
								)
								.primary_label()
								.with_message(
									"a type names every generic parameter",
								),
							)
							.chain(declared_at)
							.collect(),
						),
				);
			}
		}
	}

	/// Reports type arguments written in `segment` that `bind_type_args`
	/// could not bind to `params_frame`'s parameters.
	pub(super) fn report_unbound_type_args(
		&mut self,
		strings: &StringInterner,
		scope: LexicalScope,
		asts: &[ast::AST],
		segment: &ast::PathSegment,
		params_frame: GenericFrameIdx,
		owner: GenericFrameOwner,
	) {
		self.diagnostics.push(report_type_arg_count_mismatch(
			strings,
			&self.decls,
			scope.file_id,
			&asts[scope.file_id.as_usize()],
			segment,
			owner,
			self.generic_frames.params(params_frame),
		));
	}
}

/// For each of `params`, in slot order, which of `args` is written for it,
/// by its index in written order: positional arguments in order, named ones
/// by name, the first when a name is given twice. A parameter no argument
/// names is `None`. `None` overall when positional arguments are not one for
/// each parameter, as writing no list is not when there are any. Every
/// reading of a written argument goes through this pairing, so it is decided
/// in one place.
pub(super) fn bind_type_args(
	ast: &ast::AST,
	args: Option<ast::TypeArgs>,
	params: &[GenericParamDecl],
) -> Option<SmallVec<[Option<usize>; 4]>> {
	let Some(args) = args else {
		return params.is_empty().then(SmallVec::new);
	};
	match args.labels {
		None => (args.values.len() == params.len())
			.then(|| (0..params.len()).map(Some).collect()),
		Some(labels) => {
			let labels = ast.list(labels);
			Some(
				params
					.iter()
					.map(|param| {
						labels
							.iter()
							.position(|label| label.inner == param.name.inner)
					})
					.collect(),
			)
		}
	}
}

/// The argument written for each of `params`, in slot order, as
/// `bind_type_args` pairs them.
pub(super) fn bound_type_args(
	ast: &ast::AST,
	args: Option<ast::TypeArgs>,
	params: &[GenericParamDecl],
) -> Option<SmallVec<[Option<ast::GenericArgument>; 4]>> {
	let written = ast.list(args.map_or(ast::List::EMPTY, |args| args.values));
	let binding = bind_type_args(ast, args, params)?;
	Some(binding.iter().map(|at| at.map(|at| written[at])).collect())
}

impl Semantics {
	/// The names a named list of type arguments written on `target` can
	/// give, with the parameter each names, in declaration order: the own
	/// parameters of a struct, a function or method, or a type alias.
	/// Nothing for what takes no type arguments.
	pub fn type_argument_names(
		&self,
		target: Definition,
	) -> Vec<(SymbolU32, Definition)> {
		let (frame, owner) = match target {
			Definition::Item(loc) => match self.declaration_kind(loc) {
				DeclKind::Struct(index) => (
					self.structs[usize::from(index)].generic_params,
					GenericFrameOwner::Struct(index),
				),
				DeclKind::Function(index) => (
					self.functions[usize::from(index)].generic_params,
					GenericFrameOwner::Function(index),
				),
				DeclKind::TypeAlias(index) => match self.alias(index) {
					Some(alias) => (
						alias.generic_params,
						GenericFrameOwner::TypeAlias(index),
					),
					None => return Vec::new(),
				},
				_ => return Vec::new(),
			},
			Definition::Member(
				MemberKind::Function(index) | MemberKind::Method(index),
			) => (
				self.functions[usize::from(index)].generic_params,
				GenericFrameOwner::Function(index),
			),
			_ => return Vec::new(),
		};
		let frame = self.generic_frames.own_frame(frame, owner);
		(self.generic_frames.params(frame).iter())
			.enumerate()
			.map(|(index, param)| {
				let index = u32::try_from(index).unwrap();
				(param.name.inner, Definition::GenericParam { frame, index })
			})
			.collect()
	}
}

/// What a parameter that a list of named type arguments leaves out is: in
/// an expression, inferred, as if written `_`; in a type, where every
/// parameter is written, missing.
#[derive(Clone, Copy)]
pub(super) enum OmittedTypeArgs {
	Inferred,
	Missing,
}

/// The parameter `param` takes `expected`, a type or a constant, and is
/// given `found`, the other.
pub(super) fn report_argument_kind(
	strings: &StringInterner,
	site: SourceSpan,
	param: SymbolU32,
	expected: &str,
	found: &str,
) -> Diagnostic<FileId> {
	let param = strings.resolve(param).unwrap();
	Diagnostic::error()
		.with_code(DiagnosticCode::GenericArgumentKind.code())
		.with_message(format!(
			"`{param}` takes {expected}, but this is {found}"
		))
		.with_label(
			site.primary_label()
				.with_message(format!("expected {expected}, found {found}")),
		)
}

/// The checks bound satisfaction owns, run by the declaration check.
impl Semantics {
	/// Proves `proved`, clauses of `frame` that normalizing its env found not
	/// to be about an abstract type, in `env`, and reports each that does not
	/// hold at its bound: an error without a parameter (`Bytes: Show` never
	/// holds), and unsupported with one (`Wrap<T>: Show` would be an
	/// assumption about a type that is not abstract, which lookup never
	/// reads).
	pub(super) fn prove_clauses_at_their_bounds(
		&mut self,
		strings: &StringInterner,
		frame: GenericFrameIdx,
		env: AssumptionEnvIdx,
		proved: PublishedClauses,
	) -> Result<(), SolverError> {
		let arguments: Box<[TypeIndex]> =
			self.generic_frames.identity_args(frame).into();
		let mut failures = Vec::new();
		self.satisfies_clauses(
			strings,
			env,
			proved,
			Subjects::All,
			(frame, &arguments),
			Some(&mut failures),
			None,
		)?;
		let owner = self.generic_frames.owner(frame);
		for failure in failures {
			let diagnostic = match failure {
				UnsatisfiedClause::Trait {
					subject,
					reduced,
					trait_index,
					source,
					..
				} => {
					let at = self.source_clauses.span(source);
					if self.types.has_param(reduced) {
						let trait_name = self.decls.name(trait_index).inner;
						let clause = format!(
							"{}: {}",
							self.type_formatter_in(strings, env)
								.display_type(reduced),
							strings.resolve(trait_name).unwrap()
						);
						report_unassumable_clause(at, &clause)
					} else {
						self.report_trait_bound_violation(
							strings,
							env,
							at.file_id,
							Spanned {
								inner: (subject, reduced),
								span: at.span,
							},
							trait_index,
							source,
							owner,
						)
					}
				}
				UnsatisfiedClause::Equality {
					projection,
					required,
					found,
					expected,
					source,
					..
				} => {
					let at = self.binding_span(source);
					if self.types.has_param(found)
						|| self.types.has_param(expected)
					{
						self.report_unassumable_equality(
							strings, env, at, projection, found, expected,
						)
					} else {
						self.report_equality_mismatch(
							strings,
							env,
							at,
							(projection, required),
							found,
							expected,
							source,
							owner,
						)
					}
				}
				UnsatisfiedClause::Representable {
					read,
					ty,
					value,
					source,
					..
				} => {
					let at = self.representable_span(source);
					match value {
						RejectedValue::Known(_)
						| RejectedValue::ForMember(_) => self.report_unrepresentable_constant(
							strings, env, at, read, ty, value, None,
						),
						RejectedValue::Unknown => {
							let formatter =
								self.type_formatter_in(strings, env);
							let clause = format!(
								"{} is representable as {}",
								formatter.display_type(read),
								formatter.display_type(ty)
							);
							report_unassumable_clause(at, &clause)
						}
					}
				}
				UnsatisfiedClause::Compare {
					lhs,
					op,
					rhs,
					lhs_val,
					rhs_val,
					source,
					..
				} => {
					let at = self.representable_span(source);
					self.report_unsatisfied_compare(
						strings,
						env,
						at,
						(lhs, op, rhs),
						(lhs_val, rhs_val),
						None,
					)
				}
			};
			self.diagnostics.push(diagnostic);
		}
		Ok(())
	}

	/// An equality a trait impl function's bound on `Self` states that holds
	/// only for some of the
	/// impl's arguments (`Item = u8` where `Item` is `T`): assuming it would
	/// make a parameter equal a type, which no assumption can state.
	fn report_unassumable_equality(
		&self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		at: SourceSpan,
		projection: TypeIndex,
		found: TypeIndex,
		expected: TypeIndex,
	) -> Diagnostic<FileId> {
		let formatter = self.type_formatter_in(strings, env);
		let (projection, found, expected) = (
			formatter.display_type(projection),
			formatter.display_type(found),
			formatter.display_type(expected),
		);
		Diagnostic::error()
			.with_code(DiagnosticCode::UnassumableEquality.code())
			.with_message(format!(
				"`{projection}` is `{found}`, which a bound cannot require to \
				 be `{expected}`"
			))
			.with_label(
				at.primary_label().with_message(format!(
					"would require `{found} == {expected}`"
				)),
			)
			.with_note(
				"an equality is assumed only about an associated type of a \
				 parameter (`T::Item = u8`), never about a parameter itself",
			)
	}

	/// Where the equality or representability clause `source` is written: from
	/// its name to its value or type (`Item = u8`, `LEN: u8`).
	/// Where a representability clause is written: the type it names.
	pub(super) fn representable_span(
		&self,
		source: RepresentableSource,
	) -> SourceSpan {
		match source {
			RepresentableSource::Binding(binding) => self.binding_span(binding),
			RepresentableSource::Predicate(id) => {
				self.source_clauses.constant_predicate_span(id)
			}
		}
	}

	pub(super) fn binding_span(&self, source: BindingRef) -> SourceSpan {
		let binding = self.source_clauses.binding(source);
		let end = match &binding.kind {
			BindingRequirement::Equals(_, value)
			| BindingRequirement::Representable(_, value) => value.span.end,
			BindingRequirement::Compare(_, _, rhs) => rhs.span.end,
			BindingRequirement::Bound(..) => {
				unreachable!(
					"an equality, representability, or comparison binding \
					 carries a right-hand side"
				)
			}
		};
		SourceSpan::new(
			self.source_clauses.span(source.bound).file_id,
			TextSpan::new(binding.name.span.start, end),
		)
	}

	/// Gather violations before emitting them: another requirement can still
	/// be pending, and a retry must not duplicate a diagnostic.
	pub(super) fn check_bound_requirements(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		requirements: BoundRequirements,
		reference: SourceSpan,
		owner: GenericFrameOwner,
	) -> Result<(), SolverError> {
		// The clauses are written in the declaration's frame, about its own
		// subject; the use supplies that frame's arguments and the subject.
		// The arguments are owned: the proof interns while it reads them.
		let (clauses, subjects, frame, arguments): (_, _, _, Box<[TypeIndex]>) =
			match requirements {
				BoundRequirements::Frame { frame, args } => (
					self.assumption_envs.requirements(frame),
					Subjects::Parametric,
					frame,
					self.generic_args.types(args).into(),
				),
				BoundRequirements::Claimed { frame, clauses } => (
					clauses,
					Subjects::All,
					frame,
					self.generic_frames.identity_args(frame).into(),
				),
				BoundRequirements::AssociatedType {
					declaration,
					trait_index,
					receiver,
					value,
				} => {
					let Some(clauses) = self
						.alias(declaration)
						.map(|declared| declared.clauses.requirements())
					else {
						return Err(SolverError::Pending);
					};
					let frame =
						self.traits[usize::from(trait_index)].generic_params;
					let root = self.types.intern_projection(
						declaration,
						self.generic_frames.param_types(frame)[0],
					);
					let args = self
						.generic_frames
						.trait_args(frame, receiver)
						.into_vec()
						.into_boxed_slice();
					(
						clauses,
						Subjects::Rooted {
							root,
							subject: value,
						},
						frame,
						args,
					)
				}
			};
		let mut failures = Vec::new();
		if self.satisfies_clauses(
			strings,
			assumption_context,
			clauses,
			subjects,
			(frame, &arguments),
			Some(&mut failures),
			None,
		)? {
			return Ok(());
		}
		for failure in failures {
			let at = match requirements {
				BoundRequirements::Frame { args, .. } => {
					self.argument_span(args, failure.written())
				}
				BoundRequirements::Claimed { .. }
				| BoundRequirements::AssociatedType { .. } => None,
			}
			.unwrap_or(reference.span);
			let diagnostic = match failure {
				UnsatisfiedClause::Trait {
					subject,
					reduced,
					trait_index,
					source,
					..
				} => self.report_trait_bound_violation(
					strings,
					assumption_context,
					reference.file_id,
					Spanned {
						inner: (subject, reduced),
						span: at,
					},
					trait_index,
					source,
					owner,
				),
				UnsatisfiedClause::Equality {
					projection,
					required,
					found,
					expected,
					source,
					..
				} => self.report_equality_mismatch(
					strings,
					assumption_context,
					SourceSpan::new(reference.file_id, at),
					(projection, required),
					found,
					expected,
					source,
					owner,
				),
				UnsatisfiedClause::Representable {
					read,
					ty,
					value,
					source,
					..
				} => self.report_unrepresentable_constant(
					strings,
					assumption_context,
					SourceSpan::new(reference.file_id, at),
					read,
					ty,
					value,
					Some((source, owner)),
				),
				UnsatisfiedClause::Compare {
					lhs,
					op,
					rhs,
					lhs_val,
					rhs_val,
					source,
					..
				} => self.report_unsatisfied_compare(
					strings,
					assumption_context,
					SourceSpan::new(reference.file_id, at),
					(lhs, op, rhs),
					(lhs_val, rhs_val),
					Some((source, owner)),
				),
			};
			self.diagnostics.push(diagnostic);
		}
		Err(SolverError::Poisoned)
	}

	fn report_unsatisfied_compare(
		&self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		reference: SourceSpan,
		(lhs, op, rhs): (TypeIndex, ast::ConstCompareOp, TypeIndex),
		(lhs_val, rhs_val): (Option<i128>, Option<i128>),
		source: Option<(RepresentableSource, GenericFrameOwner)>,
	) -> Diagnostic<FileId> {
		let formatter = self.type_formatter_in(strings, env);
		let format_val = |ty: TypeIndex, v: i128| {
			if let Type::CharValue(ch) = *self.types.resolve(ty) {
				return format!("{ch:?}");
			}
			let is_char_param = matches!(
				self.types.const_param_type(ty),
				Some(TypeIndex::CHAR | TypeIndex::CONST_CHAR)
			);
			if is_char_param
				&& let Some(ch) = u32::try_from(v).ok().and_then(char::from_u32)
			{
				return format!("{ch:?}");
			}
			v.to_string()
		};
		let display_term = |ty: TypeIndex, val: Option<i128>| match val {
			Some(v)
				if matches!(self.types.resolve(ty), Type::IntValue { .. }) =>
			{
				v.to_string()
			}
			_ => formatter.display_type(ty),
		};
		let lhs_text = display_term(lhs, lhs_val);
		let rhs_text = display_term(rhs, rhs_val);
		let detail = match (lhs_val, rhs_val) {
			(Some(l), Some(r)) => format!(
				"evaluated `{} {op} {}`, which is false",
				format_val(lhs, l),
				format_val(rhs, r),
			),
			(Some(l), None) => {
				format!("`{lhs_text}` is `{}`", format_val(lhs, l))
			}
			(None, Some(r)) => {
				format!("cannot prove `{lhs_text} {op} {}`", format_val(rhs, r))
			}
			(None, None) => {
				format!("cannot prove `{lhs_text} {op} {rhs_text}`")
			}
		};
		let mut diagnostic = Diagnostic::error()
			.with_code(DiagnosticCode::ConstComparisonUnsatisfied.code())
			.with_message(format!(
				"constant constraint `{lhs_text} {op} {rhs_text}` is not satisfied"
			))
			.with_label(reference.primary_label().with_message(detail));
		if let Some((source, owner)) = source {
			let written = self.representable_span(source);
			diagnostic =
				diagnostic.with_label(written.secondary_label().with_message(
					match owner.name(&self.decls) {
						Some(name) => format!(
							"required by this constraint in `{}`",
							strings.resolve(name.inner).unwrap()
						),
						None => "required by this constraint".to_owned(),
					},
				));
		}
		diagnostic
	}

	/// Where `args` gives the parameter `written`, a clause's subject, is
	/// rooted at (`T` for `<T as Tr>::A`); `None` for a path out of a
	/// concrete type.
	fn argument_span(
		&self,
		args: GenericArgs,
		mut written: TypeIndex,
	) -> Option<TextSpan> {
		let slot = loop {
			match *self.types.resolve(written) {
				Type::GenericParam { index, .. } => break index as usize,
				Type::Alias { args, .. } => written = self.types.list(args)[0],
				_ => return None,
			}
		};
		Some(self.generic_args.spans(args)[slot])
	}

	/// `projection::name` could not be selected from the projection's declared
	/// bounds. A member is never selected through what the projection is
	/// equal to, by an equality or an impl's definition
	/// (`notes/member-selection-and-equalities.md`), so this always fails: the
	/// lowered type was `ERROR`. It decides what to say: a plain "no such
	/// member", or, when the projection's value has one, how to write it,
	/// naming the value and, for a trait member, the trait, as rustc does.
	pub(super) fn check_projection_member(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		projection: TypeIndex,
		name: SymbolU32,
		noun: &'static str,
		reference: SourceSpan,
	) -> Result<(), SolverError> {
		let ident = Spanned {
			inner: name,
			span: reference.span,
		};
		let declared_anywhere = (0..self.decls.traits.len()).any(|index| {
			self.decls
				.declared_trait_member(TraitIdx::new(index as u32), name)
				.is_some()
		});
		let normalized = match self.normalize(
			strings,
			assumption_context,
			projection,
			NormalizationDepth::Shallow,
			RewriteMode::TypesAndValues,
		) {
			Ok(normalized) => normalized,
			// The projection has no value (an impl omits it, or its own
			// requirement failed); that is reported where it belongs. Only a
			// name no trait declares is certainly wrong.
			Err(SolverError::Poisoned) => {
				if !declared_anywhere {
					self.diagnostics.push(report_no_such_type_member(
						reference.file_id,
						strings,
						ident,
						noun,
					));
				}
				return Err(SolverError::Poisoned);
			}
			Err(error) => return Err(error),
		};
		// Each source names a trait at most once: the dispatch index holds one
		// impl per trait per type constructor, and `declared_bound_member` skips
		// a trait it has already collected.
		let mut traits: Vec<TraitIdx> = Vec::new();
		let mut inherent = false;
		match ImplTarget::from_type(self.types.resolve(normalized)) {
			Some(target) => {
				inherent =
					self.impl_dispatch.inherent_candidates(target).iter().any(
						|&impl_index| {
							self.decls.inherent_impls[usize::from(impl_index)]
								.bindings
								.contains_key(&name)
						},
					);
				for trait_index in self.trait_candidates(target) {
					if self
						.decls
						.declared_trait_member(trait_index, name)
						.is_some()
					{
						traits.push(trait_index);
					}
				}
			}
			// Every signature exists, so the bounds are ready to read.
			None if matches!(
				self.types.resolve(normalized),
				Type::GenericParam { .. } | Type::Alias { .. }
			) =>
			{
				let declared = self.clause_tables().declared_traits(
					&self.types,
					assumption_context,
					normalized,
					self.solver.state.recursion_budget,
				);
				match Semantics::select_declared_member(
					&self.decls,
					declared,
					name,
				) {
					MemberLookup::Found(member) => {
						traits.extend(
							member.type_declaration().map(|d| d.trait_index),
						);
					}
					MemberLookup::Ambiguous(members) => {
						traits.extend(members.iter().filter_map(|member| {
							member.type_declaration().map(|d| d.trait_index)
						}));
					}
					_ => {}
				}
			}
			None => {}
		}
		if traits.is_empty() && !inherent {
			self.diagnostics.push(report_no_such_type_member(
				reference.file_id,
				strings,
				ident,
				noun,
			));
			return Err(SolverError::Poisoned);
		}
		let name = strings.resolve(name).unwrap();
		let formatter = self.type_formatter_in(strings, assumption_context);
		let receiver = formatter.display_type(projection);
		let value = formatter.display_type(normalized);
		let message = if traits.is_empty() {
			format!("`{name}` is not selected through `{receiver}`")
		} else {
			format!("ambiguous {noun} `{name}`")
		};
		let mut diagnostic = Diagnostic::error()
			.with_code(DiagnosticCode::TypeMemberNeedsQualification.code())
			.with_message(message)
			.with_label(reference.primary_label().with_message(format!(
				"`{receiver}` declares no `{name}`; only its value does"
			)))
			.with_note(format!(
				"`{receiver}` is `{value}` here: write `{value}::{name}`"
			));
		for trait_index in traits {
			let trait_name =
				strings.resolve(self.decls.name(trait_index).inner).unwrap();
			diagnostic = diagnostic.with_note(format!(
				"qualify the trait: `<{receiver} as {trait_name}>::{name}`"
			));
		}
		self.diagnostics.push(diagnostic);
		Err(SolverError::Poisoned)
	}

	/// The message states the clause with the use's arguments; the label
	/// names the type it reduces to, which lacks the trait.
	fn report_trait_bound_violation(
		&self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		file_id: FileId,
		argument: Spanned<(TypeIndex, TypeIndex)>,
		trait_index: TraitIdx,
		bound_id: SourceClauseId,
		owner: GenericFrameOwner,
	) -> Diagnostic<FileId> {
		let formatter = self.type_formatter_in(strings, env);
		let (subject, reduced) = argument.inner;
		let (subject, reduced) = (
			formatter.display_type(subject),
			formatter.display_type(reduced),
		);
		let trait_name =
			strings.resolve(self.decls.name(trait_index).inner).unwrap();
		Diagnostic::error()
			.with_code(DiagnosticCode::TraitBoundViolation.code())
			.with_message(format!(
				"the trait bound `{subject}: {trait_name}` is not satisfied"
			))
			.with_label(
				SourceSpan::new(file_id, argument.span)
					.primary_label()
					.with_message(format!(
						"the trait `{trait_name}` is not implemented for `{reduced}`"
					)),
			)
			.with_label(
				self.source_clauses
					.span(bound_id)
					.secondary_label()
					.with_message(
						// An impl has no name to point at; its bound is shown.
						match owner.name(&self.decls) {
							Some(name) => format!(
								"required by a bound in `{}`",
								strings.resolve(name.inner).unwrap()
							),
							None => "required by this bound".to_owned(),
						},
					),
			)
	}

	/// rustc's E0271: the projection a bound's equality names has another
	/// value. The message states the equality with the use's arguments, the
	/// label what its two sides reduce to, and the written equality is shown,
	/// since that is what the value failed.
	fn report_equality_mismatch(
		&self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		reference: SourceSpan,
		(projection, required): (TypeIndex, TypeIndex),
		found: TypeIndex,
		expected: TypeIndex,
		source: BindingRef,
		owner: GenericFrameOwner,
	) -> Diagnostic<FileId> {
		let formatter = self.type_formatter_in(strings, env);
		let (projection, required, found, expected) = (
			formatter.display_type(projection),
			formatter.display_type(required),
			formatter.display_type(found),
			formatter.display_type(expected),
		);
		let ast::Spanned { span, .. } =
			match self.source_clauses.binding(source).kind {
				BindingRequirement::Equals(_, value) => value,
				BindingRequirement::Bound(..)
				| BindingRequirement::Representable(..)
				| BindingRequirement::Compare(..) => {
					unreachable!(
						"an equality clause comes from a written equality"
					)
				}
			};
		let written = SourceSpan::new(
			self.source_clauses.span(source.bound).file_id,
			span,
		);
		Diagnostic::error()
			.with_code(DiagnosticCode::AssocTypeEqualityMismatch.code())
			.with_message(format!(
				"type mismatch resolving `{projection} == {required}`"
			))
			.with_label(reference.primary_label().with_message(format!(
				"expected `{expected}`, found `{found}`"
			)))
			.with_label(written.secondary_label().with_message(
				match owner.name(&self.decls) {
					Some(name) => format!(
						"required by this equality in `{}`",
						strings.resolve(name.inner).unwrap()
					),
					None => "required by this equality".to_owned(),
				},
			))
	}
}

/// What a path segment written with type arguments names when it can
/// never declare parameters. An impl's `Self` has its own report, which
/// shows the target the impl names.
pub(super) enum TypeArgsNotAllowedOn<'a> {
	/// A namespace a path passes through, an enum, a global, a memory, an
	/// associated type or an intrinsic type alias.
	Declaration(DeclKind),
	/// A generic parameter or a trait's `Self`, and the declaration whose
	/// frame declares it.
	GenericParam {
		owner: GenericFrameOwner,
		name: &'a Spanned<SymbolU32>,
		kind: ParamKind,
	},
	/// A local variable or value parameter in a body.
	Local(SourceSpan),
}

/// Type arguments on a name that never takes any, as opposed to a wrong
/// count for one that declares a parameter list.
pub(super) fn report_type_args_not_allowed(
	strings: &StringInterner,
	decls: &Declarations,
	ast: &ast::AST,
	file_id: FileId,
	segment: &ast::PathSegment,
	target: TypeArgsNotAllowedOn<'_>,
) -> Diagnostic<FileId> {
	let (noun, declared_at) = match target {
		TypeArgsNotAllowedOn::Declaration(kind) => {
			(kind.noun(), kind.declared_at(decls))
		}
		TypeArgsNotAllowedOn::GenericParam { owner, name, kind } => (
			if name.inner == Keyword::SelfPascal.symbol() {
				"self type"
			} else if matches!(kind, ParamKind::Const { .. }) {
				"constant parameter"
			} else {
				"type parameter"
			},
			Some(SourceSpan::new(owner.file_id(decls), name.span)),
		),
		TypeArgsNotAllowedOn::Local(span) => ("local", Some(span)),
	};
	let name = strings.resolve(segment.ident.inner).unwrap();
	let mut labels = vec![
		SourceSpan::new(file_id, ast.type_args_span(segment))
			.primary_label()
			.with_message(format!(
				"type argument{} not allowed",
				if ast.type_arg_values(segment).len() == 1 {
					""
				} else {
					"s"
				}
			)),
		SourceSpan::new(file_id, segment.ident.span)
			.secondary_label()
			.with_message(format!("not allowed on {noun} `{name}`")),
	];
	if let Some(declared_at) = declared_at {
		labels.push(
			declared_at
				.secondary_label()
				.with_message(format!("{noun} `{name}` defined here")),
		);
	}
	Diagnostic::error()
		.with_code(DiagnosticCode::TypeArgumentsNotAllowed.code())
		.with_message(format!(
			"type arguments are not allowed on {noun} `{name}`"
		))
		.with_labels(labels)
		.with_note(format!(
			"{noun} `{name}` has no generic parameters; write `{name}` alone"
		))
}

/// A wrong number of type arguments for a declaration with its own
/// parameter list, possibly empty: a struct, a function or a type alias.
fn report_type_arg_count_mismatch(
	strings: &StringInterner,
	decls: &Declarations,
	file_id: FileId,
	ast: &ast::AST,
	segment: &ast::PathSegment,
	owner: GenericFrameOwner,
	params: &[GenericParamDecl],
) -> Diagnostic<FileId> {
	let (noun, name) = (owner.noun(), segment.ident.inner);
	let declaration = owner.name(decls).map(|declared| {
		(SourceSpan::new(owner.file_id(decls), declared.span), params)
	});
	let args = ast.list(ast.type_arg_values(segment));
	let params = declaration.map_or(&[][..], |(_, params)| params);
	let expected = params.len();
	let found = args.len();
	let plural = |n: usize| if n == 1 { "" } else { "s" };

	let mut labels = vec![
		SourceSpan::new(file_id, segment.ident.span)
			.primary_label()
			.with_message(format!(
				"expected {expected} generic argument{}",
				plural(expected)
			)),
	];
	for (index, &arg) in args.iter().enumerate() {
		let label = SourceSpan::new(file_id, ast.generic_argument_span(arg))
			.secondary_label();
		labels.push(if index + 1 == args.len() {
			if expected == 0 {
				label.with_message("remove the unnecessary generics")
			} else {
				label.with_message(format!(
					"supplied {found} generic argument{}",
					plural(found)
				))
			}
		} else {
			label
		});
	}

	if let Some((declared_at, params)) = declaration {
		labels.push(declared_at.secondary_label().with_message(format!(
			"{noun} defined here, with {expected} generic parameter{}",
			plural(expected)
		)));
		for param in params {
			labels.push(
				SourceSpan::new(declared_at.file_id, param.name.span)
					.secondary_label(),
			);
		}
	}

	let name = strings.resolve(name).unwrap();
	Diagnostic::error()
		.with_code(DiagnosticCode::TypeArgumentCountMismatch.code())
		.with_message(format!(
			"{noun} `{name}` takes {expected} generic argument{} but {found} generic argument{} {} supplied",
			plural(expected),
			plural(found),
			if found == 1 { "was" } else { "were" },
		))
		.with_labels(labels)
}

/// A clause of a trait impl function's bound on `Self` that normalizes to a statement about a type with a
/// parameter that is not abstract, which no lookup would read.
fn report_unassumable_clause(
	at: SourceSpan,
	clause: &str,
) -> Diagnostic<FileId> {
	Diagnostic::bug()
		.with_code(DiagnosticCode::Unsupported.code())
		.with_message(format!("assuming `{clause}` is not supported yet"))
		.with_label(at.primary_label().with_message(
			"a bound on `Self` here is assumed only about a parameter or a \
			 projection out of one",
		))
}

#[cfg(test)]
mod tests {

	use indoc::indoc;

	use super::*;
	use crate::ast::{self, Spanned};
	use crate::diagnostics::TextOffset;
	use crate::diagnostics::TextSpan;
	use crate::tir::decls::DeclKind;
	use crate::tir::paths::PathResolver;
	use crate::tir::resolutions::NameResolutions;
	use crate::tir::signatures::tests::source_graph;

	/// A checked `Semantics` over the embedded core, with its interner.
	struct TestCase {
		strings: StringInterner,
		sema: Semantics,
	}

	impl TestCase {
		fn new(source: &str) -> Self {
			let mut strings = Keyword::create_interner();
			let graph = source_graph(source, &mut strings);
			let sema = crate::tir::check(&graph, &mut strings);
			assert!(sema.diagnostics.is_empty(), "{:?}", sema.diagnostics);
			Self { strings, sema }
		}

		/// Resolves `path` (`::`-separated) from the root namespace, the same
		/// mechanism a written bound or type uses.
		fn resolve(&self, path: &str) -> DeclKind {
			let root = self
				.sema
				.decls
				.namespaces
				.package_scope(self.sema.decls.root_package);
			let file_id = self.sema.decls.namespaces.file_id(root.into());
			let segments: Box<[ast::PathSegment]> = path
				.split("::")
				.map(|segment| {
					ast::PathSegment::new(Spanned {
						inner: self
							.strings
							.get(segment)
							.expect("already interned from source"),
						span: TextSpan::empty_at(TextOffset::ZERO),
					})
				})
				.collect();
			let mut diagnostics = Vec::new();
			let mut resolutions = NameResolutions::default();
			PathResolver::new(
				&mut diagnostics,
				&mut resolutions,
				&self.strings,
				&self.sema.decls,
				&[],
			)
			.resolve_path(file_id, root, &segments)
			.loc()
			.unwrap_or_else(|| {
				panic!("expected `{path}` to resolve: {diagnostics:?}")
			})
			.symbol_kind(&self.sema.decls)
		}

		fn trait_index(&self, path: &str) -> TraitIdx {
			let DeclKind::Trait(trait_index) = self.resolve(path) else {
				panic!("expected `{path}` to be a trait");
			};
			trait_index
		}

		/// The compiler-generated backing trait of the typeset `path`: what
		/// a `T: <path>` bound naming it resolves to.
		fn typeset_trait_index(&self, path: &str) -> TraitIdx {
			let DeclKind::TypeSet(typeset_index) = self.resolve(path) else {
				panic!("expected `{path}` to be a typeset");
			};
			self.sema.decls.typesets[usize::from(typeset_index)].trait_index
		}

		/// The type of the non-generic struct `path`.
		fn struct_type(&mut self, path: &str) -> TypeIndex {
			let DeclKind::Struct(struct_index) = self.resolve(path) else {
				panic!("expected `{path}` to be a struct");
			};
			self.sema.types.intern_struct(struct_index, &[])
		}

		/// The `param_index`-th own type parameter of `function_path`, the
		/// `T` in `func target<T: Bound>(x: T)`, and the assumptions of the
		/// function that declares it.
		fn generic_param(
			&mut self,
			function_path: &str,
			param_index: u32,
		) -> (TypeIndex, AssumptionEnvIdx) {
			let DeclKind::Function(function_index) =
				self.resolve(function_path)
			else {
				panic!("expected `{function_path}` to be a function");
			};
			let frame =
				self.sema.functions[usize::from(function_index)].generic_params;
			let param = self.sema.generic_frames.param_types(frame)
				[param_index as usize];
			(param, self.sema.assumption_envs.normalized(frame))
		}

		/// Whether `receiver` implements `required_trait` under `env`.
		fn implements(
			&mut self,
			env: AssumptionEnvIdx,
			receiver: TypeIndex,
			required_trait: TraitIdx,
		) -> Result<bool, SolverError> {
			self.sema
				.find_trait_impl_query(
					&self.strings,
					env,
					receiver,
					required_trait,
				)
				.map(|found| found.is_some())
		}
	}

	#[test]
	fn error_is_recovery_not_proof() {
		let mut case = TestCase::new("trait Foo {}");
		let foo = case.trait_index("Foo");
		assert_eq!(
			case.implements(AssumptionEnvIdx::ROOT, TypeIndex::ERROR, foo),
			Err(SolverError::Poisoned)
		);
	}

	#[test]
	fn a_struct_with_a_matching_impl_satisfies_the_trait() {
		let mut case = TestCase::new(indoc! {"
			trait Foo {}
			struct S();
			impl S: Foo {}
		"});
		let foo = case.trait_index("Foo");
		let s = case.struct_type("S");
		assert_eq!(case.implements(AssumptionEnvIdx::ROOT, s, foo), Ok(true));
	}

	#[test]
	fn a_struct_with_no_impl_does_not_satisfy_the_trait() {
		let mut case = TestCase::new(indoc! {"
			trait Foo {}
			trait Bar {}
			struct S();
			impl S: Foo {}
		"});
		let bar = case.trait_index("Bar");
		let s = case.struct_type("S");
		assert_eq!(case.implements(AssumptionEnvIdx::ROOT, s, bar), Ok(false));
	}

	#[test]
	fn a_struct_listed_in_a_typeset_satisfies_its_backing_trait() {
		let mut case = TestCase::new(indoc! {"
			struct S();
			typeset Nums { S }
		"});
		let nums = case.typeset_trait_index("Nums");
		let s = case.struct_type("S");
		assert_eq!(case.implements(AssumptionEnvIdx::ROOT, s, nums), Ok(true));
	}

	#[test]
	fn a_generic_param_with_a_matching_bound_satisfies_the_trait() {
		let mut case = TestCase::new(indoc! {"
			trait Bound {}
			func target<T: Bound + StackValue>(x: T) {}
		"});
		let bound = case.trait_index("Bound");
		let (t, env) = case.generic_param("target", 0);
		assert_eq!(case.implements(env, t, bound), Ok(true));
		// Outside `target` its bounds are not assumed.
		assert_eq!(
			case.implements(AssumptionEnvIdx::ROOT, t, bound),
			Ok(false)
		);
	}

	#[test]
	fn a_generic_param_without_the_bound_does_not_satisfy_the_trait() {
		let mut case = TestCase::new(indoc! {"
			trait Bound {}
			trait Other {}
			func target<T: Bound + StackValue>(x: T) {}
		"});
		let other = case.trait_index("Other");
		let (t, env) = case.generic_param("target", 0);
		assert_eq!(case.implements(env, t, other), Ok(false));
	}

	#[test]
	fn a_generic_param_satisfies_a_bounds_supertrait_transitively() {
		let mut case = TestCase::new(indoc! {"
			trait Super {}
			trait Sub: Super {}
			func target<T: Sub + StackValue>(x: T) {}
		"});
		let super_trait = case.trait_index("Super");
		let (t, env) = case.generic_param("target", 0);
		assert_eq!(case.implements(env, t, super_trait), Ok(true));
	}
}
