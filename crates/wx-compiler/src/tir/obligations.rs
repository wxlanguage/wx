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
use smallvec::SmallVec;
use string_interner::symbol::SymbolU32;

use super::clauses::{AssumptionEnvIdx, PublishedClauses};
use super::decls::{AliasIdx, ConstIdx, TraitIdx};
use super::eval::{EvaluatedConst, ResolvedConstant};
use super::literals::{
	ExactValue, MemberValues, NotRepresentable, Represented, UntypedValue,
};
use super::members::report_type_does_not_implement_trait;
use super::signatures::Semantics;
use super::solver::{
	Definition, ImplMember, NormalizationDepth, ProjectionCycle, RewriteMode,
	SolverError, Verdict,
};
use super::types::{
	GenericArgs, GenericFrameIdx, GenericFrameOwner, ImplKind, ParamKind, Type,
	TypeIndex,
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
	/// What a declaration claims about a type it gives, proven in `frame`'s
	/// own env: `type X: Ord = u32;` claims `u32: Ord`. The claim is written
	/// about the type itself, so it needs no substitution.
	Claimed {
		frame: GenericFrameIdx,
		clauses: PublishedClauses,
	},
	/// The declared bounds of `declaration`, a member of `trait_index`, whose
	/// `Self` is `receiver`.
	AssociatedType {
		declaration: AliasIdx,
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
	/// A named constant given for a constant parameter (a `ConstRef`, or
	/// another constant parameter) has exactly its type `expected`: a constant of another type is a mismatch, even one whose
	/// value would be representable; an untyped one is representable as it.
	/// Both types are compared normalized with every fact, so a constant
	/// either names is read; a constant's body therefore records it for after
	/// the values exist.
	ConstantType {
		frame: GenericFrameIdx,
		constant: TypeIndex,
		expected: TypeIndex,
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
	/// A `&mut` result, `-> &mut{p} T`, writes through: every part of
	/// `T`'s `StackValue::Flat` has `CopyOut == ()`, as an address does, so
	/// the loan's end writes nothing back. A part held by value would need
	/// that write-back (`notes/borrow-bindings.md`, 5.4). The tuple itself
	/// is no place of `p`, so only its parts are asked, unlike a `&mut`
	/// parameter of a tuple, whose `CopyOut` is the tuple.
	ExclusiveResult {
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
		name: SymbolU32,
		noun: &'static str,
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
	/// The steps are written as `env`, the scope of `site`, reads them.
	pub(super) fn cycle_diagnostic(
		&self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		cycle: &ProjectionCycle,
		site: SourceSpan,
	) -> Diagnostic<FileId> {
		let formatter = self.type_formatter_in(strings, env);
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
						RewriteMode::TypesAndValues,
					)?;
					let self_type = self.normalize(
						strings,
						env,
						self_type,
						NormalizationDepth::Deep,
						RewriteMode::TypesAndValues,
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
					let name =
						self.type_formatter_in(strings, env).display_type(ty);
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
						let diagnostic = self
							.cycle_diagnostic(strings, env, &cycle, reference);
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
							&self.type_formatter_in(strings, env),
							reference.file_id,
							reference.span,
							subject,
							required,
						);
						self.diagnostics.push(diagnostic);
						Ok(())
					}
					Err(SolverError::Cycle(cycle)) => {
						let diagnostic = self
							.cycle_diagnostic(strings, env, &cycle, reference);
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
					RewriteMode::TypesAndValues,
				) {
					Ok(_) => Ok(()),
					Err(SolverError::Cycle(cycle)) => {
						let diagnostic = self
							.cycle_diagnostic(strings, env, &cycle, reference);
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
								// Reported at the impl's value, as its
								// scope reads it.
								let env = self.assumption_envs.written(
									self.impl_frame(ImplKind::Trait(
										member.impl_index,
									))
									.expect("a judged impl has a header"),
								);
								let diagnostic = self.cycle_diagnostic(
									strings, env, cycle, reference,
								);
								self.diagnostics.push(diagnostic);
								Ok(())
							}
							Verdict::Poisoned | Verdict::Unsatisfied => Ok(()),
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
								let env = self.assumption_envs.written(
									self.impl_frame(impl_kind)
										.expect("a judged impl has a header"),
								);
								let diagnostic = self.cycle_diagnostic(
									strings,
									env,
									cycle,
									self.source_clauses.span(bound),
								);
								self.diagnostics.push(diagnostic);
								Ok(())
							}
							Verdict::Poisoned => Ok(()),
							Verdict::Infinite | Verdict::Unsatisfied => {
								unreachable!(
									"only a member's value is judged finite or bounded"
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
						let diagnostic = self
							.cycle_diagnostic(strings, env, &cycle, reference);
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
				reference,
			} => {
				let env = self.normalize_env(strings, frame);
				match self.check_constant_type(
					strings, env, constant, expected, reference,
				) {
					Ok(_) => Ok(()),
					Err(SolverError::Cycle(cycle)) => {
						let diagnostic = self
							.cycle_diagnostic(strings, env, &cycle, reference);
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
						let diagnostic = self
							.cycle_diagnostic(strings, env, &cycle, reference);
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
			TypeObligation::ExclusiveResult {
				frame,
				ty,
				reference,
			} => {
				let env = self.normalize_env(strings, frame);
				match self.check_exclusive_result(strings, env, ty, reference) {
					Ok(()) | Err(SolverError::Poisoned) => Ok(()),
					Err(SolverError::Cycle(cycle)) => {
						let diagnostic = self
							.cycle_diagnostic(strings, env, &cycle, reference);
						self.diagnostics.push(diagnostic);
						Ok(())
					}
					Err(SolverError::Overflow) => {
						self.diagnostics
							.push(self.overflow_diagnostic(reference));
						Ok(())
					}
					Err(SolverError::Pending) => Err(()),
				}
			}
			TypeObligation::ProjectionMember {
				frame,
				projection,
				name,
				noun,
				reference,
			} => {
				let env = self.normalize_env(strings, frame);
				match self.check_projection_member(
					strings, env, projection, name, noun, reference,
				) {
					Ok(_) => Ok(()),
					Err(SolverError::Cycle(cycle)) => {
						let diagnostic = self
							.cycle_diagnostic(strings, env, &cycle, reference);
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
	/// The length `value`, named as `what` says, is representable as `size`
	/// (`Semantics::check_representable`).
	fn check_length_value(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		size: TypeIndex,
		value: i128,
		what: Represented<'_>,
		reference: SourceSpan,
	) -> Result<(), SolverError> {
		match self.check_representable(
			strings,
			assumption_context,
			size,
			ExactValue::Integer(value),
			what,
			reference,
		) {
			Ok(()) => Ok(()),
			Err(NotRepresentable::Report(diagnostic)) => {
				self.diagnostics.push(diagnostic);
				Err(SolverError::Poisoned)
			}
			Err(NotRepresentable::WrongKind) => {
				unreachable!("a length's size is an integer type")
			}
		}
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
		let diagnostic = self.not_stack_value_diagnostic(
			strings,
			assumption_context,
			ty,
			part,
			reference,
		);
		self.diagnostics.push(diagnostic);
		Err(SolverError::Poisoned)
	}

	/// `TypeObligation::ExclusiveResult`: the first flat part of `ty` whose
	/// `CopyOut` is not `()` is reported. A part the solver cannot answer
	/// yet (a parameter or projection without a bound saying so) is a value
	/// for all the signature shows. A type that is no `StackValue` is
	/// `TypeObligation::ValueType`'s to report.
	fn check_exclusive_result(
		&mut self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		ty: TypeIndex,
		reference: SourceSpan,
	) -> Result<(), SolverError> {
		let flat = self.stack_value_flat(strings, env, ty)?;
		// A flat type left symbolic is over the flat tuple of the parts
		// found: `<(T, u32) as StackValue>::Flat` has the parts `T`, `u32`.
		let flat = match self.types.projection(flat) {
			Some(projection)
				if Some(projection.declaration)
					== self.decls.intrinsics.stack_value_flat =>
			{
				projection.base
			}
			_ => flat,
		};
		let parts: SmallVec<[TypeIndex; 4]> = match *self.types.resolve(flat) {
			Type::Tuple { elements } => {
				self.types.list(elements).iter().copied().collect()
			}
			_ => SmallVec::from_slice(&[flat]),
		};
		for part in parts {
			if self.stack_value_copy_out(strings, env, part)? != TypeIndex::UNIT
			{
				let diagnostic = self.exclusive_value_result_diagnostic(
					strings, env, ty, part, reference,
				);
				self.diagnostics.push(diagnostic);
				return Err(SolverError::Poisoned);
			}
		}
		Ok(())
	}

	/// E2085: a `&mut` result holds `part` by value; its write-back when the
	/// loan ends is not built yet.
	fn exclusive_value_result_diagnostic(
		&mut self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		ty: TypeIndex,
		part: TypeIndex,
		reference: SourceSpan,
	) -> Diagnostic<FileId> {
		let formatter = self.type_formatter_in(strings, env);
		let label = if part == ty {
			format!(
				"`{}` is a value borrowed exclusively",
				formatter.display_type(ty)
			)
		} else {
			format!(
				"`{}` holds `{}` by value",
				formatter.display_type(ty),
				formatter.display_type(part),
			)
		};
		Diagnostic::error()
			.with_code(DiagnosticCode::Unsupported.code())
			.with_message("a `&mut` result must be an address for now")
			.with_label(reference.primary_label().with_message(label))
			.with_note(
				"return a pointer into memory, `&mut{p} M::*T`, or a `&` result"
					.to_string(),
			)
	}

	/// E2046: `ty`, held by value at `reference`, is no `StackValue` because
	/// of `part` (`explain_non_stack_value`). The message states the bound,
	/// the label what requires it, and the note what `part` is and the fix.
	fn not_stack_value_diagnostic(
		&mut self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		ty: TypeIndex,
		part: TypeIndex,
		reference: SourceSpan,
	) -> Diagnostic<FileId> {
		let typed = self.typed_example(part);
		let formatter = self.type_formatter_in(strings, env);
		let (found, part_name, typed) = (
			formatter.display_type(ty),
			formatter.display_type(part),
			formatter.display_type(typed),
		);
		let (what, fix) = match self.types.resolve(part) {
			Type::Slice { .. } => (
				"a slice, which Wasm cannot hold on the stack",
				format!("hold a pointer to it instead: `M::*{typed}`"),
			),
			Type::Array { .. } => (
				"an array, which Wasm cannot hold on the stack",
				format!("hold a pointer to it instead: `M::*{typed}`"),
			),
			Type::ConstInt | Type::ConstFloat | Type::ConstChar => (
				"an untyped constant, with no value at runtime",
				format!("give it a type, such as `{typed}`"),
			),
			_ => (
				"not known to be a `StackValue`",
				format!("require `{part_name}: StackValue`"),
			),
		};
		let note = if part == ty {
			format!("`{part_name}` is {what}; {fix}")
		} else {
			format!("`{found}` holds `{part_name}`, {what}; {fix}")
		};
		Diagnostic::error()
			.with_code(DiagnosticCode::TraitBoundViolation.code())
			.with_message(format!(
				"the trait bound `{found}: StackValue` is not satisfied"
			))
			.with_label(
				reference
					.primary_label()
					.with_message("required to hold a value here"),
			)
			.with_note(note)
	}

	/// `ty` with a type for each untyped constant's kind in it, `i32`, `f64`
	/// or `Char`: what a suggestion writes for data of untyped constants.
	fn typed_example(&mut self, ty: TypeIndex) -> TypeIndex {
		if !self.types.has_const_kind(ty) {
			return ty;
		}
		match *self.types.resolve(ty) {
			Type::ConstInt => TypeIndex::I32,
			Type::ConstFloat => TypeIndex::F64,
			Type::ConstChar => TypeIndex::CHAR,
			Type::Array { of, length } => {
				let of = self.typed_example(of);
				self.types.intern(Type::Array { of, length })
			}
			Type::Slice { of } => {
				let of = self.typed_example(of);
				self.types.intern(Type::Slice { of })
			}
			Type::Tuple { elements } => {
				let mut elements: SmallVec<[TypeIndex; 4]> =
					self.types.list(elements).into();
				for element in &mut elements {
					*element = self.typed_example(*element);
				}
				self.types.intern_tuple(&elements)
			}
			_ => ty,
		}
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
			RewriteMode::TypesAndValues,
		)?;
		if size == TypeIndex::ERROR {
			return Ok(());
		}
		let (known, named) = match *self.types.resolve(length) {
			Type::IntValue { bits, negative } => {
				return self.check_length_value(
					strings,
					assumption_context,
					size,
					Type::exact_int_value(bits, negative),
					Represented::Unnamed,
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
			NamedLength::Known(value) => self.check_length_value(
				strings,
				assumption_context,
				size,
				value,
				Represented::Named(name),
				reference,
			),
			NamedLength::Range(ty) => {
				if self.representable_implies(assumption_context, ty, size) {
					return Ok(());
				}
				// A type wider than the length's, or signed: every value of it
				// must fit, so it is a type the length does not take.
				let formatter =
					self.type_formatter_in(strings, assumption_context);
				self.diagnostics.push(super::literals::report_mismatch(
					&formatter, reference, size, ty,
				));
				Err(SolverError::Poisoned)
			}
			NamedLength::Abstract { read, members } => {
				let Some(rejected) = self.abstract_constant_rejection(
					strings,
					assumption_context,
					read,
					members,
					size,
				)?
				else {
					return Ok(());
				};
				let diagnostic = self.report_unrepresentable_constant(
					strings,
					assumption_context,
					reference,
					read,
					size,
					rejected,
					None,
				);
				self.diagnostics.push(diagnostic);
				Err(SolverError::Poisoned)
			}
			NamedLength::NotInteger(ty) => {
				let formatter =
					self.type_formatter_in(strings, assumption_context);
				self.diagnostics.push(super::literals::report_mismatch(
					&formatter, reference, size, ty,
				));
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
					RewriteMode::TypesAndValues,
				)
				.ok()?,
		};
		match *self.types.resolve(length) {
			Type::IntValue { bits, negative } if !negative => Some(bits),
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
		let ResolvedConstant::Instance(instance) = self
			.resolve_constant(strings, assumption_context, constant, args)
			.ok()?
		else {
			return None;
		};
		match self.instance_value(strings, instance, None).ok()? {
			EvaluatedConst::Scalars(scalars) => match &scalars[..] {
				[scalar] => scalar.exact_integer(),
				_ => None,
			},
			EvaluatedConst::Int(value) => Some(*value),
			EvaluatedConst::Float(_) => None,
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
			Type::GenericParam { kind, .. } => {
				let ParamKind::Const { ty } = kind else {
					unreachable!("a type parameter is no constant")
				};
				return Ok(match ty {
					TypeIndex::ERROR => NamedLength::Failed,
					TypeIndex::CONST_INT => NamedLength::Abstract {
						read: length,
						members: MemberValues::Unknown,
					},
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
					UntypedValue::Abstract(members) => NamedLength::Abstract {
						read: length,
						members,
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
		let declared = self.constants[usize::from(constant)].ty();
		if args.is_empty() {
			let env = self.normalize_env(strings, declared.frame());
			return self.normalize(
				strings,
				env,
				declared.in_own_frame(),
				NormalizationDepth::Deep,
				RewriteMode::TypesAndValues,
			);
		}
		let ty = self.instantiate(declared, args);
		self.normalize(
			strings,
			assumption_context,
			ty,
			NormalizationDepth::Deep,
			RewriteMode::TypesAndValues,
		)
	}

	/// The constant a `ConstRef` or a constant parameter names.
	fn named_constant(&self, ty: TypeIndex) -> Option<NamedConstant> {
		match *self.types.resolve(ty) {
			Type::ConstRef { constant, .. } => {
				Some(NamedConstant::Item(constant))
			}
			Type::GenericParam { name, .. } => Some(NamedConstant::Param(name)),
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

	/// The named constant `constant`, given for a constant parameter, has
	/// exactly its type `expected`, or is untyped and representable as it
	/// (`TypeObligation::ConstantType`).
	fn check_constant_type(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		constant: TypeIndex,
		expected: TypeIndex,
		reference: SourceSpan,
	) -> Result<(), SolverError> {
		let Some(named) = self.named_constant(constant) else {
			unreachable!("a constant checked for its type is named")
		};
		let (found, const_ref) = match *self.types.resolve(constant) {
			Type::ConstRef {
				constant,
				type_args,
			} => {
				let args: Box<[TypeIndex]> = self.types.list(type_args).into();
				let ty = self.declared_constant_type(
					strings,
					assumption_context,
					constant,
					&args,
				)?;
				(ty, Some((constant, args)))
			}
			_ => (
				self.types
					.const_param_type(constant)
					.expect("a named constant is an item or a parameter"),
				None,
			),
		};
		let expected = self.normalize(
			strings,
			assumption_context,
			expected,
			NormalizationDepth::Deep,
			RewriteMode::TypesAndValues,
		)?;
		if found == expected
			|| found == TypeIndex::ERROR
			|| expected == TypeIndex::ERROR
			|| (expected == TypeIndex::CONST_INT && found.is_integer())
			|| (expected == TypeIndex::CONST_CHAR && found == TypeIndex::CHAR)
			|| (expected == TypeIndex::CHAR && found == TypeIndex::CONST_CHAR)
		{
			return Ok(());
		}
		let name = self.named_constant_name(strings, named);
		// An untyped `int` or `char` parameter takes a typed parameter's type
		// when clauses in scope prove it fits (integers never coerce to `Char`).
		if (found == TypeIndex::CONST_INT
			|| (found == TypeIndex::CONST_CHAR && expected.is_integer()))
			&& const_ref.is_none()
		{
			if self.assumed_representable(
				strings,
				assumption_context,
				constant,
				expected,
			)? {
				return Ok(());
			}
			let diagnostic = self.report_unrepresentable_constant(
				strings,
				assumption_context,
				reference,
				constant,
				expected,
				super::literals::RejectedValue::Unknown,
				None,
			);
			self.diagnostics.push(diagnostic);
			return Ok(());
		}
		// An untyped integer constant takes the parameter's type, if its value
		// is representable as it.
		if found == TypeIndex::CONST_INT
			&& let Some((const_index, args)) = const_ref
		{
			return match self.untyped_value(
				strings,
				assumption_context,
				const_index,
				&args,
			)? {
				UntypedValue::Known(value) => match self.check_representable(
					strings,
					assumption_context,
					expected,
					ExactValue::Integer(value),
					Represented::Named(name),
					reference,
				) {
					Ok(()) => Ok(()),
					Err(NotRepresentable::Report(diagnostic)) => {
						self.diagnostics.push(diagnostic);
						Err(SolverError::Poisoned)
					}
					Err(NotRepresentable::WrongKind) => {
						unreachable!(
							"a constant parameter's type is an integer"
						)
					}
				},
				UntypedValue::Abstract(members) => {
					let Some(rejected) = self.abstract_constant_rejection(
						strings,
						assumption_context,
						constant,
						members,
						expected,
					)?
					else {
						return Ok(());
					};
					let diagnostic = self.report_unrepresentable_constant(
						strings,
						assumption_context,
						reference,
						constant,
						expected,
						rejected,
						None,
					);
					self.diagnostics.push(diagnostic);
					Err(SolverError::Poisoned)
				}
				UntypedValue::KnownFloat(_) | UntypedValue::Failed => Ok(()),
			};
		}
		let formatter = self.type_formatter_in(strings, assumption_context);
		self.diagnostics.push(super::literals::report_mismatch(
			&formatter, reference, expected, found,
		));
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
	/// An untyped constant not known here, `read`: a representability
	/// clause, or a trait constant's value for each typeset member its `Self`
	/// may be, says what it fits.
	Abstract {
		read: TypeIndex,
		members: MemberValues,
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
			"heap::*heap::*Self",
			"heap::*Other",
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
			impl S: Tr { func bad(self: u32) {} }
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
				func shared(self: heap::*Self) {}
				func exclusive(self: heap::*Self) {}
				func generic<M: Memory>(self: M::*Self) {}
				func associated(x: u32) {}
			}
			trait Tr: StackValue {
				func shared<M: Memory>(self: M::*Self);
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
				func pointer_projected(self: heap::*Self::This) {}
			}
			type Alias = S;
			type Ref = heap::*S;
			trait Identity { type This: StackValue; }
			impl S: Identity { type This = S; }
		"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn receiver_types_use_the_methods_self_refinements() {
		let case = TestCase::new(indoc! {"
			trait Tr: StackValue {
				type This: StackValue;
				func refined(self: Self::This) where (Self: Tr::{ This == Self });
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
				DiagnosticCode::InferOutsideBody,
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
