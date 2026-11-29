//! Requirements a declaration's signature states, and the contexts that solve
//! them. Construction lowers written syntax and never checks a bound; a site
//! that needs one registers an `TypeObligation` with the signature being built,
//! and the declaration keeps them. Checking the declaration, once every
//! signature exists, checks them. A check never changes a stored signature: a
//! failure is diagnosed and nothing is rewritten.
//!
//! A check runs on an `ObligationChecker`, which borrows only what checking
//! may touch, through the module that owns its question (bound satisfaction,
//! the solver's judgements); this module records requirements, dispatches
//! checks, and reports what a solver could not finish.
//!
//! What is written inside a declaration (a constant's initializer, an enum's
//! discriminants) is not an obligation: it is a body, checked by the body
//! phase that follows this pass (`Semantics::check_bodies`).

use codespan_reporting::diagnostic::Diagnostic;
use string_interner::symbol::SymbolU32;

use super::clauses::AssumptionEnvIdx;
use super::decls::{AssocTypeIdx, BindingKey, ConstIdx, TraitIdx};
use super::eval::ResolvedConstant;
use super::literals::{ConcreteType, UntypedValue};
use super::members::report_type_does_not_implement_trait;
use super::signatures::Semantics;
use super::solver::{
	Definition, ImplMember, NormalizationDepth, ProjectionCycle, RewriteFlags,
	SolverError, Verdict,
};
use super::types::{
	GenericArgs, GenericFrameIdx, GenericFrameOwner, ImplKind, ParamKind,
	Substitution, Type, TypeIndex,
};
use crate::ast::StringInterner;
use crate::diagnostics::{DiagnosticCode, SourceSpan};
use crate::vfs::FileId;

/// Requirements refer to their eventual bound table, so a provisional table
/// cannot lose inherited requirements that have not been published yet.
#[derive(Clone, Copy)]
pub(super) enum BoundRequirements {
	/// What `env`'s item states in its own assumption env, for a use that
	/// gives `args`, flat over `env`'s whole chain: a binding's value is
	/// written in the declaration, so it may name any of them. A failure is
	/// reported where the argument its clause is about is given.
	Frame {
		frame: GenericFrameIdx,
		args: GenericArgs,
	},
	/// The declared bounds of `declaration`, a member of `trait_index`, whose
	/// `Self` is `receiver`.
	AssociatedType {
		declaration: AssocTypeIdx,
		trait_index: TraitIdx,
		receiver: TypeIndex,
		/// The value checked against them.
		value: TypeIndex,
	},
}

#[derive(Clone, Copy)]
pub(super) enum TypeObligation {
	/// A method receives its enclosing `Self` by value or through exactly
	/// one pointer. Compare after signatures exist so aliases and associated
	/// types have their meaning, rather than inspecting the written syntax.
	ReceiverType {
		frame: GenericFrameIdx,
		ty: TypeIndex,
		self_type: TypeIndex,
		reference: SourceSpan,
	},
	Bounds {
		frame: GenericFrameIdx,
		requirements: BoundRequirements,
		reference: SourceSpan,
		owner: GenericFrameOwner,
	},
	TraitMembership {
		frame: GenericFrameIdx,
		subject: TypeIndex,
		required: TraitIdx,
		reference: SourceSpan,
	},
	/// A written type is normalized once, so a cycle or an exhausted budget
	/// inside it is found even if nothing ever reads the type. The result is
	/// discarded: the stored type stays as written.
	WellFormed {
		frame: GenericFrameIdx,
		ty: TypeIndex,
		reference: SourceSpan,
	},
	/// An impl member's value (its own, or the trait default it inherits) has a
	/// meaning. Unlike `TypeObligation::WellFormed`, the judgement is the solver's, made
	/// once whoever asks first (`Verdict`); this check reports the failure
	/// the member owns, so a loop through definitions is reported once, where
	/// it is defined, and readers of a poisoned value stay silent. `reference`
	/// is the written value, or the impl's target for an inherited default.
	AssocValue {
		member: ImplMember,
		reference: SourceSpan,
	},
	/// A generic impl's requirements have a meaning: proving them for its own
	/// parameters in its own scope does not need the impl itself. Like
	/// `TypeObligation::AssocValue`, the judgement is the solver's, made once whoever
	/// asks first; this check reports a loop the impl owns, once, at the bound
	/// it closed in, and every selection of the impl stays silent.
	/// `reference` is the impl's target, for a judgement that ran out of
	/// budget.
	ImplRequirements {
		impl_kind: ImplKind,
		reference: SourceSpan,
	},
	/// An array's `length` (a `Value`, a `ConstRef` or a constant parameter)
	/// is a non-negative integer `size` holds: `u64` for an array in no
	/// memory, the memory's `Size` for one a pointer holds. A length has no
	/// type of its own: an untyped constant's value is checked, and a typed
	/// constant's or a constant parameter's type, every value of which must
	/// fit. An abstract `size` is every member of the typesets its bounds
	/// name.
	LengthFits {
		frame: GenericFrameIdx,
		length: TypeIndex,
		size: TypeIndex,
		reference: SourceSpan,
	},
	/// A named constant given for the constant parameter `param` (a
	/// `ConstRef`, or another constant parameter) has exactly its type
	/// `expected`: a constant of another type is a mismatch, even one whose
	/// value would be representable; an untyped one is representable as it.
	/// Both types are compared normalized with every fact, so a constant
	/// either names is read; a constant's body therefore records it for after
	/// the values exist.
	ConstantType {
		frame: GenericFrameIdx,
		constant: TypeIndex,
		expected: TypeIndex,
		param: SymbolU32,
		reference: SourceSpan,
	},
	/// A type held by value (a parameter's, a result's, a function type's
	/// part, a local's) is a `StackValue`. A field, a tuple's element and a
	/// type argument need nothing: their container states what it needs.
	ValueType {
		frame: GenericFrameIdx,
		ty: TypeIndex,
		reference: SourceSpan,
	},
	/// `Projection::name` was written, and the projection's declared bounds do
	/// not name `key`. A member is never selected through the projection's
	/// value, so the type was lowered to `ERROR`; what its value has depends
	/// on equalities and impls, which construction does not read, so this
	/// decides what to say: a plain "no such member", or, when the value does
	/// have one, how to write it.
	ProjectionMember {
		frame: GenericFrameIdx,
		projection: TypeIndex,
		key: BindingKey,
		reference: SourceSpan,
	},
}

impl Semantics {
	/// The diagnostic for a normalization that ran out of its recursion budget,
	/// reported at `site`, the construct that asked.
	pub(super) fn overflow_diagnostic(
		&self,
		site: SourceSpan,
	) -> Diagnostic<FileId> {
		Diagnostic::error()
			.with_code(DiagnosticCode::TypeNormalizationOverflow.code())
			.with_message("type normalization exceeded its recursion limit")
			.with_label(site.primary_label())
	}

	/// The diagnostic for a projection that requires itself, reported at
	/// `site`, the construct that asked.
	pub(super) fn cycle_diagnostic(
		&self,
		strings: &StringInterner,
		cycle: &ProjectionCycle,
		site: SourceSpan,
	) -> Diagnostic<FileId> {
		let formatter = self.type_formatter(strings);
		let mut diagnostic = Diagnostic::error()
			.with_code(DiagnosticCode::CyclicAssociatedType.code())
			.with_message(format!(
				"cycle detected when normalizing `{}`",
				formatter.display_type(cycle.projection)
			))
			.with_label(site.primary_label());
		for step in cycle.steps.iter().copied() {
			diagnostic = diagnostic.with_label(
				site.secondary_label().with_message(format!(
					"requires normalizing `{}`",
					formatter.display_type(step)
				)),
			);
		}
		diagnostic
	}
}

impl Semantics {
	pub(super) fn check_obligation(
		&mut self,
		strings: &StringInterner,
		obligation: &TypeObligation,
	) -> Result<(), ()> {
		match *obligation {
			TypeObligation::ReceiverType {
				frame,
				ty,
				self_type,
				reference,
			} => {
				let env = self.normalize_env(strings, frame);
				let normalized = (|| {
					let ty = self.normalize(
						strings,
						env,
						ty,
						NormalizationDepth::Deep,
						RewriteFlags::ALL,
					)?;
					let self_type = self.normalize(
						strings,
						env,
						self_type,
						NormalizationDepth::Deep,
						RewriteFlags::ALL,
					)?;
					Ok((ty, self_type))
				})();
				let (normalized, self_type) = match normalized {
					Ok(types) => types,
					Err(SolverError::Pending) => return Err(()),
					// The written type's well-formedness check owns this error.
					Err(_) => return Ok(()),
				};
				if !self.types.has_error(normalized)
					&& !self.types.has_error(self_type)
					&& normalized != self_type
					&& !matches!(self.types.resolve(normalized), Type::Pointer { to, .. } if *to == self_type)
				{
					let name = self.type_formatter(strings).display_type(ty);
					self.diagnostics.push(
						Diagnostic::error()
							.with_code(DiagnosticCode::InvalidSelfType.code())
							.with_message(format!(
								"invalid `self` parameter type: `{name}`"
							))
							.with_label(reference.primary_label().with_message(
								"type of `self` must be `Self` or a type that dereferences to it",
							))
							.with_note(
								"consider changing to `Self` or `*Self`",
							),
					);
				}
				Ok(())
			}
			TypeObligation::Bounds {
				frame,
				requirements,
				reference,
				owner,
			} => {
				let env = self.normalize_env(strings, frame);
				match self.check_bound_requirements(
					strings,
					env,
					requirements,
					reference,
					owner,
				) {
					Ok(_) => Ok(()),
					Err(SolverError::Cycle(cycle)) => {
						let diagnostic =
							self.cycle_diagnostic(strings, &cycle, reference);
						self.diagnostics.push(diagnostic);
						Ok(())
					}
					Err(SolverError::Overflow) => {
						self.diagnostics
							.push(self.overflow_diagnostic(reference));
						Ok(())
					}
					Err(SolverError::Poisoned) => Ok(()),
					Err(SolverError::Pending) => Err(()),
				}
			}
			TypeObligation::TraitMembership {
				frame,
				subject,
				required,
				reference,
			} => {
				let env = self.normalize_env(strings, frame);
				match self
					.find_trait_impl_query(strings, env, subject, required)
				{
					Ok(Some(_)) => Ok(()),
					Ok(None) => {
						let diagnostic = report_type_does_not_implement_trait(
							&self.type_formatter(strings),
							reference.file_id,
							reference.span,
							subject,
							required,
						);
						self.diagnostics.push(diagnostic);
						Ok(())
					}
					Err(SolverError::Cycle(cycle)) => {
						let diagnostic =
							self.cycle_diagnostic(strings, &cycle, reference);
						self.diagnostics.push(diagnostic);
						Ok(())
					}
					Err(SolverError::Overflow) => {
						self.diagnostics
							.push(self.overflow_diagnostic(reference));
						Ok(())
					}
					Err(SolverError::Poisoned) => Ok(()),
					Err(SolverError::Pending) => Err(()),
				}
			}
			TypeObligation::WellFormed {
				frame,
				ty,
				reference,
			} => {
				let env = self.normalize_env(strings, frame);
				match self.normalize(
					strings,
					env,
					ty,
					NormalizationDepth::Deep,
					RewriteFlags::ALL,
				) {
					Ok(_) => Ok(()),
					Err(SolverError::Cycle(cycle)) => {
						let diagnostic =
							self.cycle_diagnostic(strings, &cycle, reference);
						self.diagnostics.push(diagnostic);
						Ok(())
					}
					Err(SolverError::Overflow) => {
						self.diagnostics
							.push(self.overflow_diagnostic(reference));
						Ok(())
					}
					Err(SolverError::Poisoned) => Ok(()),
					Err(SolverError::Pending) => Err(()),
				}
			}
			// A judgement the definition owns: its verdict holds the failure,
			// whoever asked first.
			TypeObligation::AssocValue { member, reference } => {
				// This check owns the judgement, so it asks once (which computes
				// and memoizes the verdict) and reports the failure the verdict
				// kept for it. A failure another definition owns was reported
				// there and stays silent here. Only "not decided yet" is
				// forwarded.
				match self.assoc_value(strings, member, None) {
					Ok(_) => Ok(()),
					Err(SolverError::Pending) => Err(()),
					Err(_) => {
						match self.solver.verdict(Definition::Member(member)) {
							Verdict::Resolved => Ok(()),
							// Reported by finiteness, where the cycle closed.
							Verdict::Infinite => Ok(()),
							Verdict::Overflowed => {
								self.diagnostics
									.push(self.overflow_diagnostic(reference));
								Ok(())
							}
							Verdict::Cyclic(cycle) => {
								let diagnostic = self.cycle_diagnostic(
									strings, cycle, reference,
								);
								self.diagnostics.push(diagnostic);
								Ok(())
							}
							Verdict::Poisoned => Ok(()),
							Verdict::Unchecked | Verdict::InProgress => {
								unreachable!(
									"a finished judgement has a verdict"
								)
							}
						}
					}
				}
			}
			TypeObligation::ImplRequirements {
				impl_kind,
				reference,
			} => {
				// Like `TypeObligation::AssocValue`: ask once, then report the failure the
				// impl's own verdict holds. Every selection of a failed impl
				// stays silent.
				match self.requirements_verdict(strings, impl_kind) {
					Ok(()) => Ok(()),
					Err(SolverError::Pending) => Err(()),
					Err(_) => {
						let definition = Definition::Requirements(impl_kind);
						match self.solver.verdict(definition) {
							Verdict::Resolved => Ok(()),
							Verdict::Overflowed => {
								self.diagnostics
									.push(self.overflow_diagnostic(reference));
								Ok(())
							}
							// Reported at the bound the loop closed in, not at the
							// impl: that is the requirement that names the impl
							// again.
							Verdict::Cyclic(cycle) => {
								let bound = cycle.bound.expect(
									"an impl's requirements own a loop in a bound",
								);
								let diagnostic = self.cycle_diagnostic(
									strings,
									cycle,
									self.source_clauses.span(bound),
								);
								self.diagnostics.push(diagnostic);
								Ok(())
							}
							Verdict::Poisoned => Ok(()),
							Verdict::Infinite => {
								unreachable!(
									"only a member's value is judged finite"
								)
							}
							Verdict::Unchecked | Verdict::InProgress => {
								unreachable!(
									"a finished judgement has a verdict"
								)
							}
						}
					}
				}
			}
			TypeObligation::LengthFits {
				frame,
				length,
				size,
				reference,
			} => {
				let env = self.normalize_env(strings, frame);
				match self
					.check_length_fits(strings, env, length, size, reference)
				{
					Ok(_) => Ok(()),
					Err(SolverError::Cycle(cycle)) => {
						let diagnostic =
							self.cycle_diagnostic(strings, &cycle, reference);
						self.diagnostics.push(diagnostic);
						Ok(())
					}
					Err(SolverError::Overflow) => {
						self.diagnostics
							.push(self.overflow_diagnostic(reference));
						Ok(())
					}
					Err(SolverError::Poisoned) => Ok(()),
					Err(SolverError::Pending) => Err(()),
				}
			}
			TypeObligation::ConstantType {
				frame,
				constant,
				expected,
				param,
				reference,
			} => {
				let env = self.normalize_env(strings, frame);
				match self.check_constant_type(
					strings, env, constant, expected, param, reference,
				) {
					Ok(_) => Ok(()),
					Err(SolverError::Cycle(cycle)) => {
						let diagnostic =
							self.cycle_diagnostic(strings, &cycle, reference);
						self.diagnostics.push(diagnostic);
						Ok(())
					}
					Err(SolverError::Overflow) => {
						self.diagnostics
							.push(self.overflow_diagnostic(reference));
						Ok(())
					}
					Err(SolverError::Poisoned) => Ok(()),
					Err(SolverError::Pending) => Err(()),
				}
			}
			TypeObligation::ValueType {
				frame,
				ty,
				reference,
			} => {
				let env = self.normalize_env(strings, frame);
				match self.check_value_type(strings, env, ty, reference) {
					Ok(_) => Ok(()),
					Err(SolverError::Cycle(cycle)) => {
						let diagnostic =
							self.cycle_diagnostic(strings, &cycle, reference);
						self.diagnostics.push(diagnostic);
						Ok(())
					}
					Err(SolverError::Overflow) => {
						self.diagnostics
							.push(self.overflow_diagnostic(reference));
						Ok(())
					}
					Err(SolverError::Poisoned) => Ok(()),
					Err(SolverError::Pending) => Err(()),
				}
			}
			TypeObligation::ProjectionMember {
				frame,
				projection,
				key,
				reference,
			} => {
				let env = self.normalize_env(strings, frame);
				match self.check_projection_member(
					strings, env, projection, key, reference,
				) {
					Ok(_) => Ok(()),
					Err(SolverError::Cycle(cycle)) => {
						let diagnostic =
							self.cycle_diagnostic(strings, &cycle, reference);
						self.diagnostics.push(diagnostic);
						Ok(())
					}
					Err(SolverError::Overflow) => {
						self.diagnostics
							.push(self.overflow_diagnostic(reference));
						Ok(())
					}
					Err(SolverError::Poisoned) => Ok(()),
					Err(SolverError::Pending) => Err(()),
				}
			}
		}
	}
}

impl Semantics {
	/// `bits` is representable as `ty`: an integer type, or every member of
	/// every typeset an abstract one is bounded by.
	fn check_constant_representable(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
		value: i128,
		what: &str,
		reference: SourceSpan,
	) -> Result<(), SolverError> {
		let ty = self.normalize(
			strings,
			assumption_context,
			ty,
			NormalizationDepth::Deep,
			RewriteFlags::ALL,
		)?;
		for concrete in self.concrete_types(assumption_context, ty) {
			if concrete.holds_integer(value).is_ok() {
				continue;
			}
			// A length's type is a memory's `Size`: an integer type, or the
			// members of `PointerSize`.
			let diagnostic = match concrete {
				ConcreteType::Member(typeset, member) => self
					.report_typeset_member(
						strings, what, typeset, member, reference,
					),
				ConcreteType::Target(_) => {
					self.report_out_of_range(strings, what, ty, reference)
				}
			};
			self.diagnostics.push(diagnostic);
			return Err(SolverError::Poisoned);
		}
		Ok(())
	}

	/// `ty` may be held by value: it is a `StackValue`.
	pub(super) fn check_value_type(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
		reference: SourceSpan,
	) -> Result<(), SolverError> {
		match self.stack_value_repr(strings, assumption_context, ty) {
			Ok(_) => return Ok(()),
			Err(SolverError::Poisoned) => {}
			Err(error) => return Err(error),
		}
		let Some(part) =
			self.explain_non_stack_value(strings, assumption_context, ty)?
		else {
			return Err(SolverError::Poisoned);
		};
		self.diagnostics.push(
			self.not_stack_value_diagnostic(strings, ty, part, reference),
		);
		Err(SolverError::Poisoned)
	}

	/// `ty`, held by value at `reference`, is no `StackValue` because of
	/// `part` (`explain_non_stack_value`).
	pub(super) fn not_stack_value_diagnostic(
		&self,
		strings: &StringInterner,
		ty: TypeIndex,
		part: TypeIndex,
		reference: SourceSpan,
	) -> Diagnostic<FileId> {
		let formatter = self.type_formatter(strings);
		let (found, part_name) =
			(formatter.display_type(ty), formatter.display_type(part));
		let (label, note) = match self.types.resolve(part) {
			Type::Slice { .. } => (
				"a slice",
				format!(
					"`{part_name}` is a slice, which only a pointer holds, as \
					 `M::&{part_name}`"
				),
			),
			Type::Array { .. } => (
				"an array",
				format!(
					"`{part_name}` is an array, which only a pointer holds, \
					 as `M::&{part_name}`"
				),
			),
			_ => (
				"not a `StackValue`",
				format!(
					"`{part_name}` is not known to be a `StackValue`: \
					 require `{part_name}: StackValue`"
				),
			),
		};
		let message = if part == ty {
			format!("`{found}` cannot be held by value")
		} else {
			format!(
				"`{found}` cannot be held by value, since it holds \
				 `{part_name}`"
			)
		};
		Diagnostic::error()
			.with_code(DiagnosticCode::NotStackValue.code())
			.with_message(message)
			.with_label(reference.primary_label().with_message(label))
			.with_note(note)
	}

	/// The array `length` is a non-negative integer `size` holds
	/// (`TypeObligation::LengthFits`): a literal's or an untyped constant's
	/// value, a typed constant's or a constant parameter's every value. An
	/// untyped constant is read from its own value, before it becomes a type's
	/// bits, which hold no sign.
	fn check_length_fits(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		length: TypeIndex,
		size: TypeIndex,
		reference: SourceSpan,
	) -> Result<(), SolverError> {
		let size = self.normalize(
			strings,
			assumption_context,
			size,
			NormalizationDepth::Deep,
			RewriteFlags::ALL,
		)?;
		if size == TypeIndex::ERROR {
			return Ok(());
		}
		let (known, named) = match *self.types.resolve(length) {
			Type::Value { bits } => {
				let what = format!("`{bits}`");
				return self.check_constant_representable(
					strings,
					assumption_context,
					size,
					i128::from(bits),
					&what,
					reference,
				);
			}
			Type::ConstRef { .. } | Type::GenericParam { .. } => {
				let Some(named) = self.named_constant(length) else {
					return Ok(());
				};
				(
					self.named_length(strings, assumption_context, length)?,
					named,
				)
			}
			// Inferred, or reported where it was written.
			_ => return Ok(()),
		};
		let name = self.named_constant_name(strings, named);
		match known {
			NamedLength::Known(value) => {
				let what = format!("`{name}` (`{value}`)");
				self.check_constant_representable(
					strings,
					assumption_context,
					size,
					value,
					&what,
					reference,
				)
			}
			NamedLength::Range(ty) => {
				if self.representable_implies(assumption_context, ty, size) {
					return Ok(());
				}
				let formatter = self.type_formatter(strings);
				let (ty, size) =
					(formatter.display_type(ty), formatter.display_type(size));
				self.diagnostics.push(
					Diagnostic::error()
						.with_code(
							DiagnosticCode::IntegerLiteralOutOfRange.code(),
						)
						.with_message(format!(
							"`{name}` is a `{ty}`, which `{size}` cannot always hold"
						))
						.with_label(reference.primary_label())
						.with_note(
							"a typed constant is checked through its type, whatever its value",
						),
				);
				Err(SolverError::Poisoned)
			}
			NamedLength::Assumed { subject, constant } => {
				if self.assumed_representable(
					strings,
					assumption_context,
					subject,
					constant,
					size,
				)? {
					return Ok(());
				}
				let size = self.type_formatter(strings).display_type(size);
				self.diagnostics.push(
					Diagnostic::error()
						.with_code(
							DiagnosticCode::IntegerLiteralOutOfRange.code(),
						)
						.with_message(format!(
							"`{name}` is not known to be representable as `{size}`"
						))
						.with_label(reference.primary_label())
						.with_note(format!(
							"state what it fits in a bound, as `where {{ const {name}: u32 }}`"
						)),
				);
				Err(SolverError::Poisoned)
			}
			NamedLength::NotInteger(ty) => {
				let ty = self.type_formatter(strings).display_type(ty);
				self.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::TypeMistmatch.code())
						.with_message(format!(
							"an array's length is a non-negative integer, but `{name}` is a `{ty}`"
						))
						.with_label(reference.primary_label()),
				);
				Err(SolverError::Poisoned)
			}
			// Reported where the constant fails.
			NamedLength::Failed => Ok(()),
		}
	}

	/// The value of the array `length` when it is known here and is one: a
	/// constant that is no length (negative, not an integer) has none, its
	/// failure reported by `LengthFits`.
	pub(super) fn known_length(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		length: TypeIndex,
	) -> Option<u64> {
		let length = match *self.types.resolve(length) {
			Type::ConstRef { .. } | Type::GenericParam { .. } => length,
			_ => self
				.normalize(
					strings,
					assumption_context,
					length,
					NormalizationDepth::Deep,
					RewriteFlags::ALL,
				)
				.ok()?,
		};
		match *self.types.resolve(length) {
			Type::Value { bits } => Some(bits),
			Type::ConstRef {
				constant,
				type_args,
			} => {
				let args: Box<[TypeIndex]> = self.types.list(type_args).into();
				let value = self.named_constant_value(
					strings,
					assumption_context,
					constant,
					&args,
				)?;
				u64::try_from(value).ok()
			}
			_ => None,
		}
	}

	/// A named integer constant's value, when it is known here: an untyped
	/// one's exact value, a typed one's scalar read as signed or not as its
	/// type is. Only a length's value reads it; whether a typed constant fits
	/// a length is decided by its type (`named_length`).
	fn named_constant_value(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		constant: ConstIdx,
		args: &[TypeIndex],
	) -> Option<i128> {
		let ty = self
			.declared_constant_type(strings, assumption_context, constant, args)
			.ok()?;
		if ty == TypeIndex::CONST_INT {
			return match self
				.untyped_value(strings, assumption_context, constant, args)
				.ok()?
			{
				UntypedValue::Known(value) => Some(value),
				_ => None,
			};
		}
		if !ty.is_integer() {
			return None;
		}
		let ResolvedConstant::Instance(instance) =
			self.resolve_constant(strings, constant, args).ok()?
		else {
			return None;
		};
		match self.instance_value(strings, instance, None).ok()? {
			[scalar] => scalar.exact_integer(),
			_ => None,
		}
	}

	/// What a named constant used as an array length is known to be: an
	/// untyped one's value, read from its own value, never from a type's bits;
	/// a typed one's or a parameter's type.
	fn named_length(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		length: TypeIndex,
	) -> Result<NamedLength, SolverError> {
		let (constant, type_args) = match *self.types.resolve(length) {
			Type::ConstRef {
				constant,
				type_args,
			} => (constant, type_args),
			Type::GenericParam { frame, param_index } => {
				let ParamKind::Const { ty } =
					self.generic_frames.param_kind(frame, param_index)
				else {
					unreachable!("a type parameter is no constant")
				};
				return Ok(match ty {
					TypeIndex::ERROR => NamedLength::Failed,
					_ if ty.is_integer() => NamedLength::Range(ty),
					_ => NamedLength::NotInteger(ty),
				});
			}
			_ => unreachable!("a named length is a constant or a parameter"),
		};
		let args: Box<[TypeIndex]> = self.types.list(type_args).into();
		let ty = self.declared_constant_type(
			strings,
			assumption_context,
			constant,
			&args,
		)?;
		if ty == TypeIndex::ERROR {
			return Ok(NamedLength::Failed);
		}
		if ty == TypeIndex::CONST_INT {
			return Ok(
				match self.untyped_value(
					strings,
					assumption_context,
					constant,
					&args,
				)? {
					UntypedValue::Known(value) => NamedLength::Known(value),
					UntypedValue::Abstract => NamedLength::Assumed {
						subject: args[0],
						constant,
					},
					UntypedValue::KnownFloat(_) => {
						NamedLength::NotInteger(TypeIndex::CONST_FLOAT)
					}
					UntypedValue::Failed => NamedLength::Failed,
				},
			);
		}
		// A typed constant's type is its contract: every value of it must
		// fit, whatever value it holds now, so changing that value within its
		// type never breaks a use.
		Ok(match ty.is_integer() {
			true => NamedLength::Range(ty),
			false => NamedLength::NotInteger(ty),
		})
	}

	/// A named constant's declared type, read where it is named: with its
	/// arguments substituted.
	fn declared_constant_type(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		constant: ConstIdx,
		args: &[TypeIndex],
	) -> Result<TypeIndex, SolverError> {
		let signature = &self.constants[usize::from(constant)];
		let (ty, frame) = (signature.ty, signature.generic_params);
		if args.is_empty() {
			let env = self.normalize_env(strings, frame);
			return self.normalize(
				strings,
				env,
				ty,
				NormalizationDepth::Deep,
				RewriteFlags::ALL,
			);
		}
		let ty = self.types.substitute(
			ty,
			Substitution {
				frames: &self.generic_frames,
				frame,
				args,
			},
		);
		self.normalize(
			strings,
			assumption_context,
			ty,
			NormalizationDepth::Deep,
			RewriteFlags::ALL,
		)
	}

	/// The constant a `ConstRef` or a constant parameter names.
	fn named_constant(&self, ty: TypeIndex) -> Option<NamedConstant> {
		match *self.types.resolve(ty) {
			Type::ConstRef { constant, .. } => {
				Some(NamedConstant::Item(constant))
			}
			Type::GenericParam { frame, param_index } => {
				Some(NamedConstant::Param(
					self.generic_frames.params(frame)[param_index as usize]
						.name
						.inner,
				))
			}
			_ => None,
		}
	}

	fn named_constant_name<'s>(
		&self,
		strings: &'s StringInterner,
		named: NamedConstant,
	) -> &'s str {
		strings
			.resolve(match named {
				NamedConstant::Item(constant) => {
					self.decls.name(constant).inner
				}
				NamedConstant::Param(name) => name,
			})
			.unwrap()
	}

	/// The named constant `constant`, given for the constant parameter
	/// `param`, has exactly its type `expected`, or is untyped and
	/// representable as it (`TypeObligation::ConstantType`).
	fn check_constant_type(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		constant: TypeIndex,
		expected: TypeIndex,
		param: SymbolU32,
		reference: SourceSpan,
	) -> Result<(), SolverError> {
		let Some(named) = self.named_constant(constant) else {
			unreachable!("a constant checked for its type is named")
		};
		let found = match *self.types.resolve(constant) {
			Type::ConstRef {
				constant,
				type_args,
			} => {
				let args: Box<[TypeIndex]> = self.types.list(type_args).into();
				self.declared_constant_type(
					strings,
					assumption_context,
					constant,
					&args,
				)?
			}
			_ => self
				.generic_frames
				.const_param_type(&self.types, constant)
				.expect("a named constant is an item or a parameter"),
		};
		let expected = self.normalize(
			strings,
			assumption_context,
			expected,
			NormalizationDepth::Deep,
			RewriteFlags::ALL,
		)?;
		if found == expected
			|| found == TypeIndex::ERROR
			|| expected == TypeIndex::ERROR
		{
			return Ok(());
		}
		let name = self.named_constant_name(strings, named);
		let param = strings.resolve(param).unwrap();
		// An untyped integer constant takes the parameter's type, if its value
		// is representable as it.
		if found == TypeIndex::CONST_INT
			&& let NamedConstant::Item(constant) = named
		{
			let Ok(value) = self.exact_value(strings, constant) else {
				return Ok(());
			};
			if self.value_representable(assumption_context, expected, value) {
				return Ok(());
			}
			let expected = self.type_formatter(strings).display_type(expected);
			self.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::IntegerLiteralOutOfRange.code())
					.with_message(format!(
						"`{name}` is `{value}`, which `{expected}` cannot hold"
					))
					.with_label(reference.primary_label()),
			);
			return Err(SolverError::Poisoned);
		}
		let formatter = self.type_formatter(strings);
		let (expected, found) = (
			formatter.display_type(expected),
			formatter.display_type(found),
		);
		self.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::TypeMistmatch.code())
				.with_message(format!(
					"`{param}` is a `{expected}`, but `{name}` is a `{found}`"
				))
				.with_label(reference.primary_label().with_message(format!(
					"expected `{expected}`, found `{found}`"
				))),
		);
		Err(SolverError::Poisoned)
	}
}

/// What a named constant used as an array length is known to be.
enum NamedLength {
	/// An untyped constant's value, known here.
	Known(i128),
	/// A typed constant or a constant parameter, of this integer type: any of
	/// its values.
	Range(TypeIndex),
	/// An untyped trait constant over a `Self` not known here: only a
	/// representability clause says what it fits.
	Assumed {
		subject: TypeIndex,
		constant: ConstIdx,
	},
	/// Not an integer: no length.
	NotInteger(TypeIndex),
	/// It has no value; why was reported where it is.
	Failed,
}

/// What a constant named in a type names.
#[derive(Clone, Copy)]
enum NamedConstant {
	Item(ConstIdx),
	/// A constant parameter, by its name.
	Param(SymbolU32),
}
#[cfg(test)]
mod tests {
	use std::collections::HashMap;

	use indoc::indoc;

	use super::*;
	use crate::ast::Keyword;
	use crate::testing::DiagnosticView;
	use crate::vfs::{self, Files};

	struct TestCase {
		files: Files,
		diagnostics: Vec<Diagnostic<FileId>>,
	}

	impl TestCase {
		fn new(source: &str) -> Self {
			let mut strings = Keyword::create_interner();
			let mut builder = vfs::CompilationUnitBuilder::new(&mut strings);
			builder.load_core();
			let root = builder
				.load_package(
					vfs::AbsolutePath::new("/main.wx"),
					&vfs::VirtualFileSource::from_relative(HashMap::from([(
						"main.wx".to_string(),
						source.to_string(),
					)])),
				)
				.unwrap();
			let graph = builder.build(root);
			DiagnosticView::new(
				"parse/link",
				&graph.collect_diagnostics(),
				&graph.files,
			)
			.assert_no_errors();
			let sema = crate::tir::check(&graph, &mut strings);
			Self {
				files: graph.files,
				diagnostics: sema.diagnostics,
			}
		}

		fn diagnostics(&self) -> DiagnosticView<'_> {
			DiagnosticView::new("check", &self.diagnostics, &self.files)
		}
	}

	#[test]
	fn receiver_types_reject_unrelated_types_wrappers_and_double_pointers() {
		for receiver in [
			"u32",
			"Other",
			"Wrapper<Self>",
			"heap::&heap::&Self",
			"heap::&Other",
		] {
			let source = format!(
				"memory heap: u32; struct S(); struct Other(); struct Wrapper<T>(a: T); \
				 impl S {{ func bad(self: {receiver}) {{}} }}"
			);
			let case = TestCase::new(&source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::InvalidSelfType]);
			let diagnostic = &case.diagnostics[0];
			assert!(
				diagnostic
					.message
					.starts_with("invalid `self` parameter type: `")
			);
			assert_eq!(
				diagnostic.severity,
				codespan_reporting::diagnostic::Severity::Error
			);
			assert_eq!(diagnostic.labels.len(), 1);
			let label = &diagnostic.labels[0];
			assert_eq!(
				label.style,
				codespan_reporting::diagnostic::LabelStyle::Primary
			);
			assert_eq!(
				&case.files.get(label.file_id).unwrap().source
					[label.range.clone()],
				receiver
			);
			assert_eq!(
				label.message,
				"type of `self` must be `Self` or a type that dereferences to it"
			);
			assert_eq!(
				diagnostic.notes,
				["consider changing to `Self` or `*Self`"]
			);
		}
	}

	#[test]
	fn receiver_types_are_checked_in_trait_declarations_and_impls() {
		let case = TestCase::new(indoc! {"
			trait Tr: StackValue { func bad(self: u32); }
			struct S();
			impl Tr for S { func bad(self: u32) {} }
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::InvalidSelfType,
			DiagnosticCode::InvalidSelfType,
		]);
	}

	#[test]
	fn receiver_types_accept_self_and_one_pointer_in_generic_methods() {
		let case = TestCase::new(indoc! {"
			memory heap: u32;
			struct S<T>(a: T);
			impl<T: StackValue> S<T> {
				func explicit(self: Self) {}
				func named(self: S<T>) {}
				func shared(self: heap::&Self) {}
				func exclusive(self: heap::*Self) {}
				func generic<M: Memory>(self: M::&Self) {}
				func associated(x: u32) {}
			}
			trait Tr: StackValue {
				func shared<M: Memory>(self: M::&Self);
				func exclusive<M: Memory>(self: M::*Self);
			}
			func free(x: u32) {}
		"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn receiver_types_read_aliases_and_later_associated_type_values() {
		let case = TestCase::new(indoc! {"
			memory heap: u32;
			struct S();
			impl S {
				func alias(self: Alias) {}
				func pointer_alias(self: Ref) {}
				func projected(self: Self::This) {}
				func pointer_projected(self: heap::&Self::This) {}
			}
			type Alias = S;
			type Ref = heap::&S;
			trait Identity { type This: StackValue; }
			impl Identity for S { type This = S; }
		"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn receiver_types_use_the_methods_self_refinements() {
		let case = TestCase::new(indoc! {"
			trait Tr: StackValue {
				type This: StackValue;
				func refined<Self: Tr where { This = Self }>(self: Self::This);
			}
		"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn receiver_types_do_not_add_errors_for_broken_types_or_positions() {
		for (source, code) in [
			(
				"struct S(); impl S { func f(self: Missing) {} }",
				DiagnosticCode::UndeclaredIdentifier,
			),
			(
				"struct S(); impl S { func f(self: _) {} }",
				DiagnosticCode::InferInSignature,
			),
			(
				"struct S(); type Bad = Bad; impl S { func f(self: Bad) {} }",
				DiagnosticCode::CyclicTypeAlias,
			),
			(
				"struct S(); impl S { func f(x: u8, self: u32) {} }",
				DiagnosticCode::SelfParamPosition,
			),
		] {
			let case = TestCase::new(source);
			case.diagnostics().assert_codes(&[code]);
		}
	}
}
