//! Trait-impl conformance: whether `impl X: Tr` keeps the contract `Tr`
//! states for `X`. It is one check per impl, run after the impl's other
//! declaration checks once every signature exists (`check_declarations`), so everything an impl owes its trait is decided and
//! reported in one place:
//! - every member the impl writes is one the trait declares, of the same
//!   kind, and every declaration without a default is provided;
//! - a function's signature is the declaration's read with `Self` as the
//!   target: the same number of own type parameters and parameters, the
//!   same parameter names, the same types; a constant has the declaration's
//!   type;
//! - the target implements the trait's supertraits, with their bindings
//!   (`Self`'s clauses in the trait's frame, proved for the target);
//! - every associated type's value (the impl's own, or the default it
//!   inherits) satisfies the bounds the trait declares for it.
//!
//! Types are compared the way every equality in the checker is: the
//! declaration's type is substituted into the impl's terms (`Self` is the
//! target, the declaration's own parameters are the function's), both are
//! normalized with every fact, and the interned results are compared. Only a
//! mismatch is walked, to point at where the two differ.
//!
//! An impl function's own type parameters may assume no more than the
//! declaration's do (rustc's E0276): a caller through the trait proves only
//! the trait's bounds. The function is read in the env such a caller sees
//! (`contract_env`, rustc's hybrid `ParamEnv` in `compare_impl_method`): the
//! impl's env around it, and the declaration's clauses about its own
//! parameters. Its own clauses are proved there, and its signature is
//! compared there.

use super::clauses::{
	AssumptionEnvIdx, Clause, CompareClause, EqualityClause, PublishedClauses,
	PublishedRuns, RepresentableClause, RewriteScope, RewrittenClauses,
	SourceClauseId, TraitClause,
};
use super::decls::{
	AstNodeRef, ConstIdx, DeclKind, FieldIdx, FieldOwner, FunctionIdx,
	MemberIdx, MemberKind, SignatureQuery, TraitIdx, TraitImplIdx,
};
use super::impls::ImplTarget;
use super::members::TraitMemberSelection;
use super::obligations::BoundRequirements;
use super::resolutions::{Reference, Site};
use super::satisfaction::bound_type_args;
use super::signatures::{
	ResultOrigin, ResultOwnership, Semantics, SemanticsBuilder,
};
use super::solver::{
	Definition, ImplMember, NormalizationDepth, RewriteMode, SolverError,
	Subjects, UnsatisfiedClause, Verdict,
};
use super::types::ImplArgs;
use super::types::{
	GenericFrameIdx, GenericFrameOwner, Substitution, Type, TypeIndex, TypeList,
};
use crate::ast::{self, Spanned, StringInterner};
use crate::diagnostics::{DiagnosticCode, SourceSpan, TextSpan};
use crate::vfs::FileId;
use codespan_reporting::diagnostic::Diagnostic;
use string_interner::symbol::SymbolU32;

impl Semantics {
	/// Whether the impl provides `declaration`: selection finds a member of
	/// its kind under its name. One of another kind is reported as such, and
	/// provides nothing.
	fn provides(
		&self,
		impl_index: TraitImplIdx,
		declaration: MemberKind,
	) -> bool {
		matches!(
			self.decls.select_trait_member(impl_index, declaration),
			TraitMemberSelection::Impl(_)
		)
	}

	fn trait_member_substitution_args(
		&self,
		trait_args: TypeList,
		target: TypeIndex,
		own_params: &[TypeIndex],
	) -> Box<[TypeIndex]> {
		self.types
			.list(trait_args)
			.iter()
			.copied()
			.chain(std::iter::once(target))
			.chain(own_params.iter().copied())
			.collect()
	}

	/// The env a caller through the trait sees `function` in: the impl's
	/// env around it, and the clauses the declaration itself states with
	/// `Self` as `target` and the declaration's parameters as the
	/// function's, by position, rewritten as a frame's own are when its env
	/// is normalized. It exists for the check alone; its index is new, so its
	/// cache entries alias no declaration's. A function whose declaration
	/// states nothing is read in its impl's.
	fn contract_env(
		&mut self,
		strings: &StringInterner,
		declaration: FunctionIdx,
		function: FunctionIdx,
		trait_args: TypeList,
		target: TypeIndex,
	) -> AssumptionEnvIdx {
		let frame = self.functions[usize::from(function)].generic_params;
		let impl_env = self.impl_env(strings, function);
		let declaration_frame =
			self.functions[usize::from(declaration)].generic_params;
		let assumed = self.own_bounds(declaration_frame).assumed();
		if assumed.is_empty() {
			return impl_env;
		}
		let arguments = self.trait_member_substitution_args(
			trait_args,
			target,
			self.own_params(frame),
		);
		let clauses =
			self.instantiate_clauses(assumed, declaration_frame, &arguments);
		let own = clauses
			.final_range()
			.expect("instantiated clauses are final");
		let rewriting_env =
			self.assumption_envs.push_final(impl_env, None, own);
		let scope = RewriteScope {
			own_frame: self.own_frame(frame),
			rewriting_env,
			parent_env: impl_env,
		};
		let mut rewritten = RewrittenClauses::default();
		self.rewrite_own_clauses(strings, scope, own, &mut rewritten);
		self.lend_declared_bounds(strings, scope, own, &mut rewritten);
		if !rewritten.changed {
			return rewriting_env;
		}
		let run = self.clauses.push(&rewritten.assumed);
		self.assumption_envs.push_final(impl_env, None, run)
	}

	/// `clauses`, written in `frame`'s chain, with that chain's parameters
	/// replaced by `arguments`: a new run, the written bounds they come from
	/// kept.
	pub(super) fn instantiate_clauses(
		&mut self,
		clauses: PublishedClauses,
		frame: GenericFrameIdx,
		arguments: &[TypeIndex],
	) -> PublishedClauses {
		let Some(range) = clauses.final_range() else {
			unreachable!("every signature exists when declarations are checked")
		};
		let substitution = Substitution {
			frames: &self.generic_frames,
			frame,
			args: arguments,
		};
		let instantiated: Vec<Clause> = self
			.clauses
			.get(range)
			.iter()
			.map(|clause| match *clause {
				Clause::Trait(clause) => Clause::Trait(TraitClause {
					subject: self
						.types
						.substitute(clause.subject, substitution),
					trait_args: self
						.types
						.substitute_type_list(clause.trait_args, substitution),
					..clause
				}),
				Clause::Equality(clause) => Clause::Equality(EqualityClause {
					projection: self
						.types
						.substitute(clause.projection, substitution),
					value: self.types.substitute(clause.value, substitution),
					..clause
				}),
				Clause::Representable(clause) => {
					Clause::Representable(RepresentableClause {
						constant: self
							.types
							.substitute(clause.constant, substitution),
						ty: self.types.substitute(clause.ty, substitution),
						..clause
					})
				}
				Clause::Compare(clause) => Clause::Compare(CompareClause {
					lhs: self.types.substitute(clause.lhs, substitution),
					rhs: self.types.substitute(clause.rhs, substitution),
					..clause
				}),
			})
			.collect();
		PublishedClauses::Final(self.clauses.push(&instantiated))
	}

	/// Proves the clauses `function`'s own env states in `contract`, where
	/// they assume only the declaration's: an impl may require less than its
	/// trait, never more. Each written bound that does not follow is reported
	/// once, by the first of its clauses that fails (`T: Ord` over a trait's
	/// `T: PartialEq` is one report, not one per supertrait). Answers whether
	/// every bound follows.
	fn check_own_bounds(
		&mut self,
		strings: &StringInterner,
		trait_index: TraitIdx,
		(declaration, function): (FunctionIdx, FunctionIdx),
		contract: AssumptionEnvIdx,
	) -> Result<bool, SolverError> {
		let frame = self.functions[usize::from(function)].generic_params;
		let requirements = self.own_bounds(frame).requirements();
		if requirements.is_empty() {
			return Ok(true);
		}
		// Only what the function assumes is compared, as its normalized env
		// reads it: a clause about a type that is not abstract holds or not
		// of its own, and normalizing its env proves it at its bound. Each is read
		// where the function is written, not under the contract's
		// assumptions.
		let env = self.normalize_env(strings, frame);
		let scope = RewriteScope {
			own_frame: Some(frame),
			rewriting_env: env,
			parent_env: self.impl_env(strings, function),
		};
		let Some(own) = requirements.final_range() else {
			unreachable!("every signature exists when declarations are checked")
		};
		let mut rewritten = RewrittenClauses::default();
		self.rewrite_own_clauses(strings, scope, own, &mut rewritten);
		let clauses =
			PublishedClauses::Final(self.clauses.push(&rewritten.assumed));
		let arguments: Box<[TypeIndex]> =
			self.generic_frames.identity_args(frame).into();
		let mut failures = Vec::new();
		let holds = self.satisfies_clauses(
			strings,
			contract,
			clauses,
			Subjects::All,
			(frame, &arguments),
			Some(&mut failures),
			None,
		)?;
		if !holds {
			// The solver reports at most one failure per written bound.
			for failure in failures {
				self.report_stricter_bound(
					strings,
					env,
					trait_index,
					(declaration, function),
					failure.origin(),
					&failure,
				);
			}
		}
		Ok(holds)
	}

	/// A function's own type parameters, given its frame: none when that is
	/// the trait's or impl's around it, which a function without its own
	/// parameters is read in.
	/// The env of the impl `function` is written in.
	fn impl_env(
		&mut self,
		strings: &StringInterner,
		function: FunctionIdx,
	) -> AssumptionEnvIdx {
		let frame = self.functions[usize::from(function)].generic_params;
		let impl_frame = match self.generic_frames.owner(frame) {
			GenericFrameOwner::Function(_) => self
				.generic_frames
				.parent(frame)
				.expect("a function's own frame has its impl's around it"),
			_ => frame,
		};
		self.normalize_env(strings, impl_frame)
	}

	/// What `frame`'s function itself writes: nothing when it has no frame
	/// of its own and `frame` is its impl's or its trait's.
	fn own_bounds(&self, frame: GenericFrameIdx) -> PublishedRuns {
		match self.generic_frames.owner(frame) {
			GenericFrameOwner::Function(_) => {
				self.assumption_envs.bounds(frame)
			}
			_ => PublishedRuns::NONE,
		}
	}

	/// `frame` when it is its function's own, not its impl's or trait's.
	fn own_frame(&self, frame: GenericFrameIdx) -> Option<GenericFrameIdx> {
		matches!(
			self.generic_frames.owner(frame),
			GenericFrameOwner::Function(_)
		)
		.then_some(frame)
	}

	fn own_params(&self, frame: GenericFrameIdx) -> &[TypeIndex] {
		match self.generic_frames.owner(frame) {
			GenericFrameOwner::Function(_) => {
				self.generic_frames.param_types(frame)
			}
			_ => &[],
		}
	}

	fn trait_name<'s>(
		&self,
		strings: &'s StringInterner,
		trait_index: TraitIdx,
	) -> &'s str {
		let name = self.decls.name(trait_index).inner;
		strings.resolve(name).unwrap()
	}

	fn expected_found(
		&self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		expected: TypeIndex,
		found: TypeIndex,
	) -> String {
		let formatter = self.type_formatter_in(strings, env);
		format!(
			"expected `{}`, found `{}`",
			formatter.display_type(expected),
			formatter.display_type(found),
		)
	}

	/// The head of every function signature mismatch: E2058, naming the
	/// function and its trait.
	fn signature_mismatch(
		&self,
		strings: &StringInterner,
		trait_index: TraitIdx,
		member: MemberKind,
		function: FunctionIdx,
	) -> Diagnostic<FileId> {
		let name = self.decls.name(function).inner;
		Diagnostic::error()
			.with_code(DiagnosticCode::TraitImplSignatureMismatch.code())
			.with_message(format!(
				"{} `{}` has an incompatible signature for trait `{}`",
				member_noun(member),
				strings.resolve(name).unwrap(),
				self.trait_name(strings, trait_index),
			))
	}

	fn report_count_mismatch(
		&mut self,
		strings: &StringInterner,
		trait_index: TraitIdx,
		member: MemberKind,
		(declaration, function): (FunctionIdx, FunctionIdx),
		what: &str,
		(expected, found): (usize, usize),
	) {
		let plural = |count: usize| if count == 1 { "" } else { "s" };
		let (expected_decl, decl) = (
			&self.decls.functions[usize::from(declaration)],
			&self.decls.functions[usize::from(function)],
		);
		let diagnostic = self
			.signature_mismatch(strings, trait_index, member, function)
			.with_label(
				self.decls
					.declaration_span(decl.loc)
					.primary_label()
					.with_message(format!(
						"expected {expected} {what}{}, found {found}",
						plural(expected),
					)),
			)
			.with_label(
				self.decls
					.declaration_span(expected_decl.loc)
					.secondary_label()
					.with_message(format!(
						"the trait declares {expected} {what}{}",
						plural(expected),
					)),
			);
		self.diagnostics.push(diagnostic);
	}

	/// rustc's E0276: a bound the impl writes on its function's own type
	/// parameter that the trait's declaration does not imply. It is pointed
	/// at as written; the clause that fails is what the label names.
	fn report_stricter_bound(
		&mut self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		trait_index: TraitIdx,
		(declaration, function): (FunctionIdx, FunctionIdx),
		origin: SourceClauseId,
		failure: &UnsatisfiedClause,
	) {
		let formatter = self.type_formatter_in(strings, env);
		let requirement = match *failure {
			UnsatisfiedClause::Trait {
				subject,
				trait_index,
				..
			} => {
				let name = self.decls.name(trait_index).inner;
				format!(
					"{}: {}",
					formatter.display_type(subject),
					strings.resolve(name).unwrap(),
				)
			}
			UnsatisfiedClause::Equality {
				projection,
				required,
				..
			} => format!(
				"{} == {}",
				formatter.display_type(projection),
				formatter.display_type(required),
			),
			UnsatisfiedClause::Representable { read, ty, .. } => format!(
				"{} is representable as {}",
				formatter.display_type(read),
				formatter.display_type(ty),
			),
			UnsatisfiedClause::Compare { lhs, op, rhs, .. } => format!(
				"{} {op} {}",
				formatter.display_type(lhs),
				formatter.display_type(rhs),
			),
		};
		let expected_decl = &self.decls.functions[usize::from(declaration)];
		let name = self.decls.name(function).inner;
		let diagnostic = Diagnostic::error()
			.with_code(DiagnosticCode::ImplStricterThanTrait.code())
			.with_message(format!(
				"impl has stricter requirements than trait `{}`",
				self.trait_name(strings, trait_index),
			))
			.with_label(
				self.source_clauses
					.span(origin)
					.primary_label()
					.with_message(format!(
						"impl has extra requirement `{requirement}`"
					)),
			)
			.with_label(
				self.decls
					.declaration_span(expected_decl.loc)
					.secondary_label()
					.with_message(format!(
						"definition of `{}` from trait",
						strings.resolve(name).unwrap(),
					)),
			)
			.with_note(
				"a caller through the trait proves only the trait's bounds, so \
				 an impl may require less than its trait, never more",
			);
		self.diagnostics.push(diagnostic);
	}

	fn report_not_a_member(
		&mut self,
		strings: &StringInterner,
		trait_index: TraitIdx,
		member: MemberKind,
		name: Spanned<SymbolU32>,
		at_member: SourceSpan,
	) {
		let trait_name = self.trait_name(strings, trait_index);
		let diagnostic = Diagnostic::error()
			.with_code(DiagnosticCode::NotATraitMember.code())
			.with_message(format!(
				"{} `{}` is not a member of trait `{trait_name}`",
				member_noun(member),
				strings.resolve(name.inner).unwrap(),
			))
			.with_label(
				at_member
					.primary_label()
					.with_message(format!("not a member of `{trait_name}`")),
			);
		let diagnostic = if Some(trait_index) == self.decls.intrinsics.eq {
			diagnostic.with_note(
				"`Eq` has no members: the compiler compares every field and \
				 supplies `==`, so the impl is empty",
			)
		} else {
			diagnostic
		};
		self.diagnostics.push(diagnostic);
	}

	fn report_kind_mismatch(
		&mut self,
		strings: &StringInterner,
		trait_index: TraitIdx,
		declaration: MemberKind,
		member: MemberKind,
		at_member: SourceSpan,
	) {
		let name = self.decls.name(declaration);
		let trait_decl = &self.decls.traits[usize::from(trait_index)];
		let diagnostic = Diagnostic::error()
			.with_code(DiagnosticCode::TraitImplItemKindMismatch.code())
			.with_message(format!(
				"`{}` is {} {}, but trait `{}` declares {} {}",
				strings.resolve(name.inner).unwrap(),
				article(member),
				member_noun(member),
				self.trait_name(strings, trait_index),
				article(declaration),
				member_noun(declaration),
			))
			.with_label(
				at_member
					.primary_label()
					.with_message("does not match the trait"),
			)
			.with_label(
				SourceSpan::new(self.decls.file_id(trait_decl.loc), name.span)
					.secondary_label()
					.with_message(format!(
						"declared as {} {} here",
						article(declaration),
						member_noun(declaration),
					)),
			);
		self.diagnostics.push(diagnostic);
	}

	fn report_missing(
		&mut self,
		strings: &StringInterner,
		trait_index: TraitIdx,
		missing: &[Spanned<SymbolU32>],
		at_target: SourceSpan,
	) {
		let names = missing
			.iter()
			.map(|name| format!("`{}`", strings.resolve(name.inner).unwrap()))
			.collect::<Vec<_>>()
			.join(", ");
		let trait_file = self
			.decls
			.file_id(self.decls.traits[usize::from(trait_index)].loc);
		let mut diagnostic =
			Diagnostic::error()
				.with_code(DiagnosticCode::IncompleteTraitImpl.code())
				.with_message(format!(
					"not all members of trait `{}` are implemented",
					self.trait_name(strings, trait_index),
				))
				.with_label(at_target.primary_label().with_message(format!(
					"missing {names} in implementation"
				)));
		for name in missing {
			diagnostic = diagnostic.with_label(
				SourceSpan::new(trait_file, name.span)
					.secondary_label()
					.with_message(format!(
						"`{}` from trait",
						strings.resolve(name.inner).unwrap(),
					)),
			);
		}
		self.diagnostics.push(diagnostic);
	}

	/// Reports two unequal types, each pointed at where it is written: the
	/// walk finds the innermost part they differ in, and each side's syntax is
	/// followed along that path as far as it spells the type out. The impl's
	/// side is labelled with the parts that differ at the depth its syntax
	/// reaches; a note names the parts further in, when its syntax stops short
	/// (an alias, a projection, `Self`).
	/// `asts` are every file's trees, where each written type is read by
	/// the file it is in.
	fn report_type_mismatch(
		&mut self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		asts: &[ast::AST],
		head: Diagnostic<FileId>,
		(expected_file, expected_written): (FileId, WrittenType),
		(found_file, found_written): (FileId, WrittenType),
		(expected, found): (TypeIndex, TypeIndex),
	) {
		let mut path = Vec::new();
		self.innermost_difference(expected, found, &mut path);
		let (at_expected, _) = self.written_part(
			&asts[expected_file.as_usize()],
			expected_file,
			expected_written,
			&path,
		);
		let (at_found, depth) = self.written_part(
			&asts[found_file.as_usize()],
			found_file,
			found_written,
			&path,
		);
		let (label_expected, label_found) = match depth {
			0 => (expected, found),
			depth => (path[depth - 1].1, path[depth - 1].2),
		};
		let mut diagnostic = head
			.with_label(
				SourceSpan::new(found_file, at_found)
					.primary_label()
					.with_message(self.expected_found(
						strings,
						env,
						label_expected,
						label_found,
					)),
			)
			.with_label(
				SourceSpan::new(expected_file, at_expected)
					.secondary_label()
					.with_message("type in trait"),
			);
		if let Some(&(_, inner_expected, inner_found)) = path.last()
			&& depth < path.len()
		{
			let place = path[depth..]
				.iter()
				.map(|&(step, ..)| step.describe())
				.collect::<Vec<_>>()
				.join(" → ");
			diagnostic = diagnostic.with_note(format!(
				"they differ in {place}: {}",
				self.expected_found(strings, env, inner_expected, inner_found),
			));
		}
		self.diagnostics.push(diagnostic);
	}

	/// How far `written` spells out `path`: the span of the deepest part it
	/// reaches, and the number of steps taken to get there. Syntax spells a
	/// type's parts in a tuple, a pointer, slice or array, a function type,
	/// and a path to a struct or a function with its arguments. It stops at
	/// anything whose meaning is not spelled where it is written: an alias,
	/// a parameter, `Self`, a projection.
	fn written_part(
		&self,
		ast: &ast::AST,
		file_id: FileId,
		written: WrittenType,
		path: &[(TypePathStep, TypeIndex, TypeIndex)],
	) -> (TextSpan, usize) {
		let mut current = match written {
			WrittenType::Written(written) => written,
			WrittenType::Implied(span) => return (span, 0),
		};
		let mut taken = 0;
		loop {
			// A tuple of one is its element.
			while let ast::TypeExpression::Tuple { elements } = ast.ty(current)
				&& let &[element] = ast.list(elements)
			{
				current = element;
			}
			let Some(&(step, ..)) = path.get(taken) else {
				return (ast.type_span(current), taken);
			};
			let next = match (ast.ty(current), step) {
				(
					ast::TypeExpression::Tuple { elements },
					TypePathStep::TupleElement(index),
				) => ast.list(elements).get(index).copied(),
				(
					ast::TypeExpression::Pointer { inner, .. },
					TypePathStep::Pointee,
				)
				| (
					ast::TypeExpression::Slice { inner }
					| ast::TypeExpression::Array { inner, .. },
					TypePathStep::Element,
				) => Some(inner),
				(
					ast::TypeExpression::Array { length, .. },
					TypePathStep::Length,
				) => return (ast.const_span(length), taken + 1),
				(
					ast::TypeExpression::Pointer { memory, .. },
					TypePathStep::Memory,
				) => {
					if let Some([first, .., last] | [first @ last]) =
						memory.map(|memory| ast.list(memory))
					{
						return (
							TextSpan::new(
								first.ident.span.start,
								last.ident.span.end,
							),
							taken + 1,
						);
					}
					None
				}
				(
					ast::TypeExpression::Function { result, .. },
					TypePathStep::Result,
				) => result,
				// The parameter list is sugar for one parameter: a list of
				// several is that tuple, whose elements are its entries.
				(
					ast::TypeExpression::Function { params, .. },
					TypePathStep::Parameter,
				) => match ast.list(params) {
					[param] => Some(param.ty),
					params => match path.get(taken + 1) {
						Some(&(TypePathStep::TupleElement(index), ..))
							if index < params.len() =>
						{
							taken += 1;
							Some(params[index].ty)
						}
						_ => None,
					},
				},
				(
					ast::TypeExpression::Path(segments),
					TypePathStep::TypeArgument(index),
				) => {
					let last = ast
						.list(segments)
						.last()
						.expect("a path is never empty");
					let site =
						Site::Name(SourceSpan::new(file_id, last.ident.span));
					// Only a struct or a function spells its arguments where
					// it is named, and only its own: `index` counts the
					// frames around it too.
					let own =
						match self.resolutions.get(site).and_then(|reference| {
							match reference {
								Reference::Item { item, .. } => {
									Some(item.symbol_kind(&self.decls))
								}
								_ => None,
							}
						}) {
							Some(DeclKind::Struct(index)) => {
								self.generic_frames.own_frame(
									self.structs[usize::from(index)]
										.generic_params,
									GenericFrameOwner::Struct(index),
								)
							}
							Some(DeclKind::Function(index)) => {
								self.generic_frames.own_frame(
									self.functions[usize::from(index)]
										.generic_params,
									GenericFrameOwner::Function(index),
								)
							}
							_ => GenericFrameIdx::ROOT,
						};
					let written =
						(own != GenericFrameIdx::ROOT)
							.then(|| {
								bound_type_args(
									ast,
									ast.segment_type_args(last),
									self.generic_frames.params(own),
								)
							})
							.flatten()
							.zip(index.checked_sub(
								self.generic_frames.parent_count(own),
							))
							.and_then(|(written, at)| written.get(at).copied())
							.flatten();
					match written {
						Some(ast::GenericArgument::Type(argument)) => {
							Some(argument)
						}
						_ => None,
					}
				}
				_ => None,
			};
			let Some(next) = next else {
				return (ast.type_span(current), taken);
			};
			current = next;
			taken += 1;
		}
	}

	/// The path from two unequal types to the innermost part they differ in,
	/// each step with the parts it reaches. It descends while exactly one part
	/// differs; parts that differ in several places, or in a way that is not a
	/// part (two structs, two ownerships), are the difference themselves.
	fn innermost_difference(
		&self,
		expected: TypeIndex,
		found: TypeIndex,
		path: &mut Vec<(TypePathStep, TypeIndex, TypeIndex)>,
	) {
		let types = &self.types;
		let lists = |a, b, step: fn(usize) -> TypePathStep| {
			let (a, b) = (types.list(a), types.list(b));
			if a.len() != b.len() {
				return Vec::new();
			}
			a.iter()
				.zip(b)
				.enumerate()
				.map(|(index, (&a, &b))| (step(index), a, b))
				.collect()
		};
		let parts: Vec<(TypePathStep, TypeIndex, TypeIndex)> =
			match (types.resolve(expected), types.resolve(found)) {
				(
					&Type::Tuple { elements: a },
					&Type::Tuple { elements: b },
				) => lists(a, b, TypePathStep::TupleElement),
				(
					&Type::Struct {
						struct_index: a,
						type_args: a_args,
					},
					&Type::Struct {
						struct_index: b,
						type_args: b_args,
					},
				) if a == b => lists(a_args, b_args, TypePathStep::TypeArgument),
				(
					&Type::Function {
						func_index: a,
						type_args: a_args,
					},
					&Type::Function {
						func_index: b,
						type_args: b_args,
					},
				) if a == b => lists(a_args, b_args, TypePathStep::TypeArgument),
				(
					&Type::ConstRef {
						constant: a,
						type_args: a_args,
					},
					&Type::ConstRef {
						constant: b,
						type_args: b_args,
					},
				) if a == b => lists(a_args, b_args, TypePathStep::TypeArgument),
				(
					&Type::TypedFuncref {
						param: a_param,
						result: a_result,
					},
					&Type::TypedFuncref {
						param: b_param,
						result: b_result,
					},
				) => vec![
					(TypePathStep::Parameter, a_param, b_param),
					(TypePathStep::Result, a_result, b_result),
				],
				(
					&Type::Pointer {
						to: a_to,
						memory: a_memory,
					},
					&Type::Pointer {
						to: b_to,
						memory: b_memory,
					},
				) => vec![
					(TypePathStep::Pointee, a_to, b_to),
					(TypePathStep::Memory, a_memory, b_memory),
				],
				(
					&Type::Array {
						of: a_of,
						length: a_length,
					},
					&Type::Array {
						of: b_of,
						length: b_length,
					},
				) => vec![
					(TypePathStep::Element, a_of, b_of),
					(TypePathStep::Length, a_length, b_length),
				],
				(&Type::Slice { of: a_of }, &Type::Slice { of: b_of }) => {
					vec![(TypePathStep::Element, a_of, b_of)]
				}
				(
					&Type::Alias {
						alias: a,
						args: a_args,
					},
					&Type::Alias {
						alias: b,
						args: b_args,
					},
				) if a == b => vec![(
					TypePathStep::ProjectionBase,
					types.list(a_args)[0],
					types.list(b_args)[0],
				)],
				_ => Vec::new(),
			};
		let mut differing = parts.into_iter().filter(|(_, a, b)| a != b);
		if let (Some(part @ (_, expected, found)), None) =
			(differing.next(), differing.next())
		{
			path.push(part);
			self.innermost_difference(expected, found, path);
		}
	}

	/// Reports a check that could not finish (a cycle, an exhausted budget)
	/// at `reference`. A poisoned one was reported where it failed; only
	/// "not decided yet" is passed on.
	fn report_unfinished(
		&mut self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		result: Result<(), SolverError>,
		reference: SourceSpan,
	) -> Result<(), SolverError> {
		match result {
			Ok(()) | Err(SolverError::Poisoned) => Ok(()),
			Err(SolverError::Cycle(cycle)) => {
				let diagnostic =
					self.cycle_diagnostic(strings, env, &cycle, reference);
				self.diagnostics.push(diagnostic);
				Ok(())
			}
			Err(SolverError::Overflow) => {
				self.diagnostics.push(self.overflow_diagnostic(reference));
				Ok(())
			}
			Err(SolverError::Pending) => Err(SolverError::Pending),
		}
	}
}

/// Where a compared type is written: its syntax, or, for a type left out
/// (a function's `()` result), the span that stands for it.
#[derive(Clone, Copy)]
enum WrittenType {
	Written(ast::TypeId),
	Implied(TextSpan),
}

/// One step from a type into one of its parts, for saying where two types
/// differ.
#[derive(Clone, Copy)]
enum TypePathStep {
	TupleElement(usize),
	TypeArgument(usize),
	Parameter,
	Result,
	Pointee,
	Element,
	Length,
	Memory,
	ProjectionBase,
}

impl TypePathStep {
	fn describe(self) -> String {
		match self {
			Self::TupleElement(index) => format!("tuple element {}", index + 1),
			Self::TypeArgument(index) => format!("type argument {}", index + 1),
			Self::Parameter => "the parameter".to_owned(),
			Self::Result => "the result".to_owned(),
			Self::Pointee => "the pointee".to_owned(),
			Self::Element => "the element".to_owned(),
			Self::Length => "the length".to_owned(),
			Self::Memory => "the memory".to_owned(),
			Self::ProjectionBase => "the projection's base".to_owned(),
		}
	}
}

fn member_noun(member: MemberKind) -> &'static str {
	match member {
		MemberKind::Function(_) => "function",
		MemberKind::Method(_) => "method",
		MemberKind::Constant(_) => "constant",
		MemberKind::AssociatedType(_) => "associated type",
	}
}

fn article(member: MemberKind) -> &'static str {
	match member {
		MemberKind::AssociatedType(_) => "an",
		_ => "a",
	}
}

impl<'ast> SemanticsBuilder<'ast> {
	/// Checks what `impl_index` owes its trait. Each part is reported on its
	/// own, so one failure does not hide the next; only "not decided yet"
	/// is returned.
	pub(super) fn check_conformance(
		&mut self,
		sema: &mut Semantics,
		impl_index: TraitImplIdx,
	) -> Result<(), SolverError> {
		// An impl of an unresolved trait reported that already.
		let Some(trait_decl) =
			sema.impl_dispatch.trait_header(impl_index).trait_decl
		else {
			return Ok(());
		};
		let trait_index = trait_decl.inner;
		let header = sema.trait_impls[usize::from(impl_index)]
			.as_ref()
			.expect("every signature exists when declarations are checked");
		let (frame, header_trait_args) =
			(header.generic_params, header.trait_args);
		let target = header.target().in_own_frame();
		let impl_decl = &sema.decls.trait_impls[usize::from(impl_index)];
		let target_span = impl_decl.target_span;
		let at_target = SourceSpan::new(impl_decl.file_id, target_span);
		let owner = GenericFrameOwner::Trait(trait_index);

		self.check_members(
			sema,
			sema.assumption_envs.written(frame),
			impl_index,
			trait_index,
			header_trait_args,
			target,
			at_target,
		)?;
		if Some(trait_index) == sema.decls.intrinsics.eq {
			self.check_structural_eq(sema, target, frame, at_target)?;
		}
		if Some(trait_index) == sema.decls.intrinsics.copy {
			self.check_structural_copy(sema, target, frame, at_target)?;
		}

		// The supertraits are the clauses on the trait's `Self`; the target
		// must satisfy them where the impl is written, with its parameters'
		// bounds assumed.
		let trait_frame = sema.traits[usize::from(trait_index)].generic_params;
		let mut trait_args: Vec<TypeIndex> =
			sema.types.list(header_trait_args).to_vec();
		trait_args.push(target);
		let args = sema
			.generic_args
			.push(trait_args.into_iter().map(|ty| (ty, target_span)));
		let normalized_env = sema.normalize_env(self.strings, frame);
		let result = sema.check_bound_requirements(
			self.strings,
			normalized_env,
			BoundRequirements::Frame {
				frame: trait_frame,
				args,
			},
			at_target,
			owner,
		);
		sema.report_unfinished(
			self.strings,
			normalized_env,
			result,
			at_target,
		)?;

		for member_index in
			0..sema.decls.traits[usize::from(trait_index)].members.len()
		{
			let declaration @ MemberKind::AssociatedType(declaration_index) =
				sema.decls.traits[usize::from(trait_index)].members
					[member_index]
					.kind
			else {
				continue;
			};
			// `assoc_value` already checked the trait's bounds on this member:
			// `Ok` means they hold, `Unsatisfied` means they failed and we
			// report the diagnostic at the written value (or the impl target
			// for an inherited default), and every other error was reported by
			// its own owner.
			let member = ImplMember {
				impl_index,
				declaration: declaration_index,
			};
			let value = match sema.assoc_value(self.strings, member, None) {
				Ok(_) => continue,
				Err(SolverError::Pending) => return Err(SolverError::Pending),
				Err(_) => {
					if *sema.solver.verdict(Definition::Member(member))
						!= Verdict::Unsatisfied
					{
						continue;
					}
					match sema.impl_member_value(member) {
						Ok(value) => value,
						Err(SolverError::Pending) => {
							return Err(SolverError::Pending);
						}
						Err(_) => continue,
					}
				}
			};
			// A written value is pointed at; an inherited default is written
			// in the trait, so the impl's target stands for it.
			let reference =
				match sema.decls.select_trait_member(impl_index, declaration) {
					TraitMemberSelection::Impl(MemberKind::AssociatedType(
						provider,
					)) => {
						let entry =
							self.ast_entry(SignatureQuery::Alias(provider));
						let AstNodeRef::TraitImplAssocType { item, .. } =
							entry.node
						else {
							unreachable!("a trait impl's associated type")
						};
						let ast::Item::TypeAlias { name, body, .. } =
							self.ast(entry.file_id).item(item)
						else {
							unreachable!("a trait impl's associated type")
						};
						// One written without its type is reported where
						// it is resolved; its name stands for it.
						match body {
							Some(ty) => self.type_site(entry.file_id, ty),
							None => SourceSpan::new(entry.file_id, name.span),
						}
					}
					_ => at_target,
				};
			let normalized_env = sema.normalize_env(self.strings, frame);
			let result = sema.check_bound_requirements(
				self.strings,
				normalized_env,
				BoundRequirements::AssociatedType {
					declaration: declaration_index,
					trait_index,
					receiver: target,
					value,
				},
				reference,
				owner,
			);
			sema.report_unfinished(
				self.strings,
				normalized_env,
				result,
				reference,
			)?;
		}
		Ok(())
	}

	/// What an `Eq` impl owes beyond its trait, which has no members: the
	/// compiler compares every field of the target, so each must be `Eq`
	/// under the impl's bounds (that the impl is in the target's module is
	/// checked with its locality); and it supplies the target's `PartialEq`,
	/// so none may be written. A target without fields (an integer) owes
	/// only the last.
	fn check_structural_eq(
		&mut self,
		sema: &mut Semantics,
		target: TypeIndex,
		frame: GenericFrameIdx,
		at_target: SourceSpan,
	) -> Result<(), SolverError> {
		if let Some(written) = ImplTarget::from_type(sema.types.resolve(target))
			.and_then(|key| {
				sema.impl_dispatch.trait_candidates(key).iter().find_map(
					|&(trait_index, written)| {
						(Some(trait_index) == sema.decls.intrinsics.partial_eq)
							.then_some(written)
					},
				)
			}) {
			let impl_decl = &sema.decls.trait_impls[usize::from(written)];
			let (file_id, span) = (impl_decl.file_id, impl_decl.target_span);
			let ty = sema
				.type_formatter_in(
					self.strings,
					sema.assumption_envs.written(frame),
				)
				.display_type(target);
			let diagnostic = Diagnostic::error()
				.with_code(DiagnosticCode::DuplicateTraitImpl.code())
				.with_message(format!(
					"`{ty}` is `Eq`, so its `PartialEq` is the compiler's"
				))
				.with_label(
					SourceSpan::new(file_id, span)
						.primary_label()
						.with_message("remove this impl"),
				)
				.with_label(
					at_target
						.secondary_label()
						.with_message("`Eq` is implemented here"),
				)
				.with_note(
					"the compiler supplies `==` for an `Eq` type, comparing \
					 every field, so the type has one `==`",
				);
			sema.diagnostics.push(diagnostic);
		}
		let eq = sema.decls.intrinsics.eq.expect("core declares `Eq`");
		self.check_structural_fields(sema, target, frame, at_target, eq, "Eq")
	}

	/// What a `Copy` impl owes beyond its trait: only structs opt into `Copy`
	/// by impl (primitives, enums, items and references are `Copy` by compiler
	/// rule), and every field of the struct must be `Copy` under the impl's
	/// bounds.
	fn check_structural_copy(
		&mut self,
		sema: &mut Semantics,
		target: TypeIndex,
		frame: GenericFrameIdx,
		at_target: SourceSpan,
	) -> Result<(), SolverError> {
		let copy = sema.decls.intrinsics.copy.expect("core declares `Copy`");
		if sema
			.decls
			.intrinsics
			.implements_structurally(sema.types.resolve(target), copy)
			== Some(true)
		{
			let ty = sema
				.type_formatter_in(
					self.strings,
					sema.assumption_envs.written(frame),
				)
				.display_type(target);
			sema.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::DuplicateTraitImpl.code())
					.with_message(format!(
						"`{ty}` is already `Copy` by compiler rule"
					))
					.with_label(
						at_target
							.primary_label()
							.with_message("remove this impl"),
					),
			);
			return Ok(());
		}
		self.check_structural_fields(
			sema, target, frame, at_target, copy, "Copy",
		)
	}

	/// Checks that every field of a struct `target` satisfies `trait_index`
	/// under `frame`'s bounds, reporting the first field that does not.
	fn check_structural_fields(
		&mut self,
		sema: &mut Semantics,
		target: TypeIndex,
		frame: GenericFrameIdx,
		at_target: SourceSpan,
		trait_index: TraitIdx,
		trait_name: &str,
	) -> Result<(), SolverError> {
		let Type::Struct {
			struct_index,
			type_args,
		} = *sema.types.resolve(target)
		else {
			return Ok(());
		};
		let fields = sema.structs[usize::from(struct_index)].field_types();
		let args = ImplArgs::from(sema.types.list(type_args));
		// Read one field at a time: instantiating may store more lists.
		let field_types: Vec<TypeIndex> = (0..fields.len())
			.map(|at| {
				let field = fields.get(&sema.types, at);
				sema.instantiate(field, &args)
			})
			.collect();
		let owner = FieldOwner::Struct(struct_index);
		let field_range = owner.fields(&sema.decls);
		let struct_file = sema.decls.file_id(owner.loc(&sema.decls));
		let field_site = |sema: &Semantics, at: usize| {
			let field = FieldIdx::new(at as u32);
			let name = sema
				.decls
				.fields
				.name(field_range, field)
				.map(|name| self.strings.resolve(name).unwrap().to_owned());
			let span = sema.decls.fields.name_span(field_range, field);
			(name, SourceSpan::new(struct_file, span))
		};
		let normalized_env = sema.normalize_env(self.strings, frame);
		let at = match sema.first_part_without_trait(
			self.strings,
			normalized_env,
			&field_types,
			trait_index,
		) {
			Ok(at) => at,
			Err(error) => {
				return sema.report_unfinished(
					self.strings,
					normalized_env,
					Err(error),
					at_target,
				);
			}
		};
		if let Some(at) = at {
			let (name, site) = field_site(sema, at);
			let name = name.map_or("a field".to_owned(), |n| format!("`{n}`"));
			let formatter =
				sema.type_formatter_in(self.strings, normalized_env);
			let ty = formatter.display_type(target);
			let field_ty = formatter.display_type(field_types[at]);
			let mut diagnostic = Diagnostic::error()
				.with_code(DiagnosticCode::TraitBoundViolation.code())
				.with_message(format!(
					"`{trait_name}` for `{ty}` needs field {name} to be \
					 `{trait_name}`, but `{field_ty}` is not known to be"
				))
				.with_label(site.primary_label().with_message(format!(
					"`{field_ty}` is not `{trait_name}`"
				)))
				.with_label(at_target.secondary_label().with_message(format!(
					"`{trait_name}` is implemented here"
				)));
			if sema.types.is_param_or_projection(field_types[at]) {
				diagnostic = diagnostic.with_note(format!(
					"require it on the impl: `{field_ty}: {trait_name}`"
				));
			}
			sema.diagnostics.push(diagnostic);
		}
		Ok(())
	}

	/// The impl's members against the trait's declarations, in the order the
	/// impl writes them, then the declarations it leaves out. Each side is a
	/// lookup in the other's bindings. A member is matched to the declaration
	/// of its name, of its own tier first: one of the other tier is the
	/// declaration it was meant to provide, of another kind. A declaration is
	/// missing when the impl does not provide it (`provides`) and it has no
	/// default.
	fn check_members(
		&mut self,
		sema: &mut Semantics,
		impl_env: AssumptionEnvIdx,
		impl_index: TraitImplIdx,
		trait_index: TraitIdx,
		trait_args: TypeList,
		target: TypeIndex,
		at_target: SourceSpan,
	) -> Result<(), SolverError> {
		let impl_decl = &sema.decls.trait_impls[usize::from(impl_index)];
		let impl_file = impl_decl.file_id;
		for index in 0..impl_decl.members.len() {
			let impl_decl = &sema.decls.trait_impls[usize::from(impl_index)];
			let member = impl_decl.members[index].kind;
			let name = sema.decls.name(member);
			// A second member of one name was reported as a duplicate.
			if impl_decl.bindings.get(&name.inner)
				!= Some(&MemberIdx::new(index as u32))
			{
				continue;
			}
			let at_member = SourceSpan::new(impl_file, name.span);
			let trait_decl = &sema.decls.traits[usize::from(trait_index)];
			let Some(&declaration_index) = trait_decl.bindings.get(&name.inner)
			else {
				sema.report_not_a_member(
					self.strings,
					trait_index,
					member,
					name,
					at_member,
				);
				continue;
			};
			let declaration =
				trait_decl.members[usize::from(declaration_index)].kind;
			match (declaration, member) {
				(
					MemberKind::Function(expected)
					| MemberKind::Method(expected),
					MemberKind::Function(found) | MemberKind::Method(found),
				) => {
					let result = self.compare_function(
						sema,
						trait_index,
						declaration,
						expected,
						found,
						trait_args,
						target,
					);
					sema.report_unfinished(
						self.strings,
						impl_env,
						result,
						at_member,
					)?;
				}
				(
					MemberKind::Constant(expected),
					MemberKind::Constant(found),
				) => {
					let result = self.compare_constant(
						sema,
						trait_index,
						expected,
						found,
						trait_args,
						target,
					);
					sema.report_unfinished(
						self.strings,
						impl_env,
						result,
						at_member,
					)?;
				}
				(
					MemberKind::AssociatedType(_),
					MemberKind::AssociatedType(_),
				) => {}
				_ => sema.report_kind_mismatch(
					self.strings,
					trait_index,
					declaration,
					member,
					at_member,
				),
			}
		}

		let trait_decl = &sema.decls.traits[usize::from(trait_index)];
		let missing: Vec<Spanned<SymbolU32>> = trait_decl
			.members
			.iter()
			.filter(|member| {
				!sema.provides(impl_index, member.kind)
					&& !self.has_default(sema, member.kind)
			})
			.map(|member| sema.decls.name(member.kind))
			.collect();
		if !missing.is_empty() {
			sema.report_missing(self.strings, trait_index, &missing, at_target);
		}
		Ok(())
	}

	/// Whether the trait's declaration supplies what an impl omits.
	fn has_default(&self, sema: &Semantics, declaration: MemberKind) -> bool {
		match declaration {
			MemberKind::AssociatedType(index) => sema
				.alias(index)
				.is_some_and(|declaration| declaration.value.is_some()),
			MemberKind::Function(index) | MemberKind::Method(index) => {
				let entry = self.ast_entry(SignatureQuery::Function(index));
				let AstNodeRef::TraitFunction { item, .. } = entry.node else {
					return false;
				};
				matches!(
					self.ast(entry.file_id).item(item),
					ast::Item::Function { body: Some(_), .. }
				)
			}
			MemberKind::Constant(index) => {
				let entry = self.ast_entry(SignatureQuery::Const(index));
				let AstNodeRef::TraitConst { item, .. } = entry.node else {
					return false;
				};
				matches!(
					self.ast(entry.file_id).item(item),
					ast::Item::Const { value: Some(_), .. }
				)
			}
		}
	}

	/// The impl's `function` against the trait's `declaration`, read in the
	/// env a caller through the trait sees (`contract_env`): `Self` is
	/// `target`, and the declaration's own type parameters are the
	/// function's, by position, assuming what the declaration's do. Reports
	/// the first difference: the number of own type parameters, a bound the
	/// declaration does not imply, the number of parameters, then each
	/// parameter's name and type in order, then the result.
	fn compare_function(
		&mut self,
		sema: &mut Semantics,
		trait_index: TraitIdx,
		member: MemberKind,
		declaration: FunctionIdx,
		function: FunctionIdx,
		trait_args: TypeList,
		target: TypeIndex,
	) -> Result<(), SolverError> {
		let declaration_frame =
			sema.functions[usize::from(declaration)].generic_params;
		let frame = sema.functions[usize::from(function)].generic_params;
		let (expected_own, own) = (
			sema.own_params(declaration_frame).len(),
			sema.own_params(frame).len(),
		);
		if expected_own != own {
			sema.report_count_mismatch(
				self.strings,
				trait_index,
				member,
				(declaration, function),
				"type parameter",
				(expected_own, own),
			);
			return Ok(());
		}
		let contract = sema.contract_env(
			self.strings,
			declaration,
			function,
			trait_args,
			target,
		);
		if !sema.check_own_bounds(
			self.strings,
			trait_index,
			(declaration, function),
			contract,
		)? {
			return Ok(());
		}
		let (expected_signature, signature) = (
			&sema.functions[usize::from(declaration)],
			&sema.functions[usize::from(function)],
		);
		let (expected_params, expected_result) = (
			expected_signature.param_types(),
			expected_signature.return_type(),
		);
		let (found_params, found_result) = (
			signature.param_types().in_own_frame(),
			signature.return_type().in_own_frame(),
		);
		let params = sema.types.list(found_params).len();
		let expected_count = expected_params.len();
		if expected_count != params {
			sema.report_count_mismatch(
				self.strings,
				trait_index,
				member,
				(declaration, function),
				"parameter",
				(expected_count, params),
			);
			return Ok(());
		}
		let arguments = sema.trait_member_substitution_args(
			trait_args,
			target,
			sema.own_params(frame),
		);
		// The result is compared as one more position, after the parameters.
		for position in 0..=params {
			let (expected, found) = if position < params {
				(
					expected_params.get(&sema.types, position),
					sema.types.list(found_params)[position],
				)
			} else {
				(expected_result, found_result)
			};
			// A type that failed to lower was reported where it is written,
			// and the parameter is not understood well enough to compare,
			// its name included.
			if sema.types.has_error(expected.as_written())
				|| sema.types.has_error(found)
			{
				continue;
			}
			if position < params {
				let names = |function: FunctionIdx| {
					sema.decls.params.names(
						sema.decls.functions[usize::from(function)].params,
					)[position]
				};
				let (expected_name, name) =
					(names(declaration), names(function));
				let spanned = |function: FunctionIdx| {
					let params =
						sema.decls.functions[usize::from(function)].params;
					sema.decls.params.name(params, position).map(|inner| {
						Spanned {
							inner,
							span: sema.decls.params.name_span(params, position),
						}
					})
				};
				// A concrete call names the impl's parameters, so the impl keeps
				// every name the trait gives. A name the parser reported missing
				// is compared with nothing.
				if let (Some(expected), Some(found)) =
					(spanned(declaration), spanned(function))
					&& expected_name != name
				{
					self.report_name_mismatch(
						sema,
						trait_index,
						member,
						(declaration, function),
						(expected, found),
					);
					return Ok(());
				}
				let expected_mode =
					sema.decls.param_mode(declaration, position);
				let found_mode = sema.decls.param_mode(function, position);
				if expected_mode != found_mode {
					let decl_file = sema.decls.file_id(
						sema.decls.functions[usize::from(declaration)].loc,
					);
					let impl_file = sema.decls.file_id(
						sema.decls.functions[usize::from(function)].loc,
					);
					let decl_params =
						sema.decls.functions[usize::from(declaration)].params;
					let impl_params =
						sema.decls.functions[usize::from(function)].params;
					let decl_span = SourceSpan::new(
						decl_file,
						sema.decls.params.name_span(decl_params, position),
					);
					let impl_span = SourceSpan::new(
						impl_file,
						sema.decls.params.name_span(impl_params, position),
					);
					let diagnostic = sema
						.signature_mismatch(
							self.strings,
							trait_index,
							member,
							function,
						)
						.with_label(impl_span.primary_label().with_message(
							format!(
								"expected {} parameter here, found {}",
								expected_mode.label(),
								found_mode.label(),
							),
						))
						.with_label(
							decl_span
								.secondary_label()
								.with_message("declared in trait here"),
						);
					sema.diagnostics.push(diagnostic);
					return Ok(());
				}
			}
			let expected = sema.instantiate(expected, &arguments);
			let expected = sema.normalize(
				self.strings,
				contract,
				expected,
				NormalizationDepth::Deep,
				RewriteMode::TypesAndValues,
			)?;
			let found = sema.normalize(
				self.strings,
				contract,
				found,
				NormalizationDepth::Deep,
				RewriteMode::TypesAndValues,
			)?;
			// Normalizing may still meet an error (a projection with no value),
			// which was reported where it belongs.
			if expected == found
				|| sema.types.has_error(expected)
				|| sema.types.has_error(found)
			{
				continue;
			}
			let (expected_syntax, syntax) = (
				self.function_syntax(declaration),
				self.function_syntax(function),
			);
			let (expected_file, found_file) = (
				sema.decls.file_id(
					sema.decls.functions[usize::from(declaration)].loc,
				),
				sema.decls
					.file_id(sema.decls.functions[usize::from(function)].loc),
			);
			// A left-out result is `()`; its function's name stands for it.
			let written = |file_id, syntax: &ast::FunctionHeader| {
				if position < params {
					// A parameter with no type written has the error type,
					// which matches anything; its name stands for it.
					let param = self.ast(file_id).list(syntax.params)[position];
					param.ty.map_or(
						WrittenType::Implied(param.binding.name.span),
						WrittenType::Written,
					)
				} else {
					syntax.result.map_or(
						WrittenType::Implied(syntax.name.span),
						WrittenType::Written,
					)
				}
			};
			let head = sema.signature_mismatch(
				self.strings,
				trait_index,
				member,
				function,
			);
			let env = sema.normalize_env(self.strings, frame);
			sema.report_type_mismatch(
				self.strings,
				env,
				self.asts,
				head,
				(expected_file, written(expected_file, &expected_syntax)),
				(found_file, written(found_file, &syntax)),
				(expected, found),
			);
			return Ok(());
		}
		self.compare_result_borrow(
			sema,
			trait_index,
			member,
			(declaration, function),
		);
		Ok(())
	}

	/// What the impl's result borrows against the trait's: the same mode of
	/// the same parameter, or owned in both. A call through the trait reads
	/// the declaration's, so an impl that differs would hand out a borrow its
	/// callers do not track, or track one it does not hand out.
	fn compare_result_borrow(
		&self,
		sema: &mut Semantics,
		trait_index: TraitIdx,
		member: MemberKind,
		(declaration, function): (FunctionIdx, FunctionIdx),
	) {
		let ownership = |function: FunctionIdx| {
			sema.functions[usize::from(function)].result_ownership()
		};
		let (expected, found) = (ownership(declaration), ownership(function));
		if expected == found
			|| expected == ResultOwnership::Error
			|| found == ResultOwnership::Error
		{
			return;
		}
		let describe = |function: FunctionIdx, ownership: ResultOwnership| {
			let ResultOwnership::Borrowed(borrow) = ownership else {
				return "an owned result".to_string();
			};
			let at = match borrow.origin {
				ResultOrigin::Parameter(at) => usize::from(at),
				ResultOrigin::Static => {
					return "a result borrowing static data".to_string();
				}
			};
			let params = sema.decls.functions[usize::from(function)].params;
			let name = sema.decls.params.names(params)[at];
			format!(
				"a result borrowing `{}` ({})",
				name.and_then(|name| self.strings.resolve(name))
					.unwrap_or("?"),
				borrow.mode.as_str(),
			)
		};
		let site = |function: FunctionIdx| {
			let file_id = sema
				.decls
				.file_id(sema.decls.functions[usize::from(function)].loc);
			let syntax = self.function_syntax(function);
			let span = syntax.result.map_or(syntax.name.span, |result| {
				self.ast(file_id).type_span(result)
			});
			SourceSpan::new(file_id, span)
		};
		let (expected_text, found_text) =
			(describe(declaration, expected), describe(function, found));
		let (expected_site, found_site) = (site(declaration), site(function));
		let diagnostic = sema
			.signature_mismatch(self.strings, trait_index, member, function)
			.with_label(found_site.primary_label().with_message(format!(
				"expected {expected_text}, found {found_text}"
			)))
			.with_label(
				expected_site
					.secondary_label()
					.with_message("declared in trait here"),
			);
		sema.diagnostics.push(diagnostic);
	}

	/// The impl's constant against the trait's `declaration`, with `Self` as
	/// `target`.
	fn compare_constant(
		&mut self,
		sema: &mut Semantics,
		trait_index: TraitIdx,
		declaration: ConstIdx,
		constant: ConstIdx,
		trait_args: TypeList,
		target: TypeIndex,
	) -> Result<(), SolverError> {
		let expected = sema.constants[usize::from(declaration)].ty();
		let signature = &sema.constants[usize::from(constant)];
		let frame = signature.generic_params;
		let found = signature.ty().in_own_frame();
		let arguments =
			sema.trait_member_substitution_args(trait_args, target, &[]);
		let expected = sema.instantiate(expected, &arguments);
		let normalized_env = sema.normalize_env(self.strings, frame);
		let expected = sema.normalize(
			self.strings,
			normalized_env,
			expected,
			NormalizationDepth::Deep,
			RewriteMode::TypesAndValues,
		)?;
		let found = sema.normalize(
			self.strings,
			normalized_env,
			found,
			NormalizationDepth::Deep,
			RewriteMode::TypesAndValues,
		)?;
		if expected == found
			|| sema.types.has_error(expected)
			|| sema.types.has_error(found)
		{
			return Ok(());
		}
		// A constant whose type is left out is reported and typed `ERROR`, so
		// both are written here.
		let expected_entry = self.ast_entry(SignatureQuery::Const(declaration));
		let AstNodeRef::TraitConst { item, .. } = expected_entry.node else {
			unreachable!("a trait's constant")
		};
		let ast::Item::Const {
			ty: Some(expected_ty),
			..
		} = self.ast(expected_entry.file_id).item(item)
		else {
			unreachable!("a trait's constant")
		};
		let found_entry = self.ast_entry(SignatureQuery::Const(constant));
		let AstNodeRef::TraitImplConstant { item, .. } = found_entry.node
		else {
			unreachable!("a trait impl's constant")
		};
		let ast::Item::Const { ty: Some(ty), .. } =
			self.ast(found_entry.file_id).item(item)
		else {
			unreachable!("a trait impl's constant with a written type")
		};
		let name = sema.decls.name(constant).inner;
		let (expected_file, found_file) =
			(expected_entry.file_id, found_entry.file_id);
		let head = Diagnostic::error()
			.with_code(DiagnosticCode::TraitImplConstTypeMismatch.code())
			.with_message(format!(
				"constant `{}` has an incompatible type for trait `{}`",
				self.strings.resolve(name).unwrap(),
				sema.trait_name(self.strings, trait_index),
			));
		sema.report_type_mismatch(
			self.strings,
			normalized_env,
			self.asts,
			head,
			(expected_file, WrittenType::Written(expected_ty)),
			(found_file, WrittenType::Written(ty)),
			(expected, found),
		);
		Ok(())
	}

	/// The written signature of a trait's or a trait impl's function, for
	/// its spans.
	fn function_syntax(&self, function: FunctionIdx) -> ast::FunctionHeader {
		let entry = self.ast_entry(SignatureQuery::Function(function));
		let ast = self.ast(entry.file_id);
		match entry.node {
			AstNodeRef::TraitFunction { item, .. } => {
				let ast::Item::Function { header, .. } = ast.item(item) else {
					unreachable!("a trait's function")
				};
				header
			}
			AstNodeRef::TraitImplFunction { item, .. } => {
				let ast::Item::Function { header, .. } = ast.item(item) else {
					unreachable!("a trait impl's function")
				};
				header
			}
			_ => unreachable!("a trait's or a trait impl's function"),
		}
	}

	/// A parameter's name is part of the trait's contract: a call by name
	/// through the trait uses it, and a concrete call uses the impl's own
	/// names. So an impl keeps every name the trait gives. Only the name is
	/// compared; whether its local is `mut` is the body's own.
	fn report_name_mismatch(
		&mut self,
		sema: &mut Semantics,
		trait_index: TraitIdx,
		member: MemberKind,
		(declaration, function): (FunctionIdx, FunctionIdx),
		(expected, found): (Spanned<SymbolU32>, Spanned<SymbolU32>),
	) {
		let describe = |name: Spanned<SymbolU32>| {
			format!("`{}`", self.strings.resolve(name.inner).unwrap())
		};
		let diagnostic = sema
			.signature_mismatch(self.strings, trait_index, member, function)
			.with_label(
				SourceSpan::new(
					sema.decls.file_id(
						sema.decls.functions[usize::from(function)].loc,
					),
					found.span,
				)
				.primary_label()
				.with_message(format!(
					"expected {}, found {}",
					describe(expected),
					describe(found),
				)),
			)
			.with_label(
				SourceSpan::new(
					sema.decls.file_id(
						sema.decls.functions[usize::from(declaration)].loc,
					),
					expected.span,
				)
				.secondary_label()
				.with_message("parameter in trait"),
			)
			.with_note(
				"a parameter's name is part of the trait's contract: a call \
				 by name may use it, so an impl keeps it",
			);
		sema.diagnostics.push(diagnostic);
	}
}

#[cfg(test)]
mod tests {
	use codespan_reporting::diagnostic::Diagnostic;
	use indoc::indoc;

	use super::*;
	use crate::diagnostics::DiagnosticCode;
	use crate::testing::DiagnosticView;
	use crate::tir::signatures::tests::{recovered_source_graph, source_graph};
	use crate::vfs::Files;

	/// A checked `Semantics`, with the files it was checked from.
	struct TestCase {
		files: Files,
		sema: Semantics,
	}

	impl TestCase {
		fn new(source: &str) -> Self {
			let mut strings = crate::symbols::Keyword::create_interner();
			let graph = source_graph(source, &mut strings);
			let sema = crate::tir::check(&graph, &mut strings);
			Self {
				files: graph.files,
				sema,
			}
		}

		fn diagnostics(&self) -> DiagnosticView<'_> {
			DiagnosticView::new(
				"conformance",
				&self.sema.diagnostics,
				&self.files,
			)
		}
	}

	/// An `Eq` impl is empty, written with a block or without one; every
	/// field is `Eq` under its bounds, and the written bound on a generic
	/// impl is what makes a parameter's field `Eq`.
	#[test]
	fn an_eq_impl_whose_fields_are_eq_reports_nothing() {
		let case = TestCase::new(indoc! {"
			enum Color(value: u8) { Red = 0 }
			struct Errno(code: u16, color: Color, at: (u32, Char));
			impl Errno: Eq {}
			struct Pair<T>(a: T, b: T);
			impl<T: Eq> Pair<T>: Eq;
			func same(a: Pair<Errno>, b: Pair<Errno>) -> Bool { a == b }
		"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn an_eq_impl_needs_every_field_eq() {
		let case = TestCase::new(indoc! {"
			struct Reading(at: u32, value: f32);
			impl Reading: Eq {}
			struct Pair<T>(a: T, b: T);
			impl<T: StackValue> Pair<T>: Eq {}
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
		case.diagnostics().assert_error_saying(
			"`Eq` for `Reading` needs field `value` to be `Eq`, but `f32` is \
			 not known to be",
		);
		assert_eq!(
			case.sema.diagnostics[1].notes,
			["require it on the impl: `T: Eq`"]
		);
	}

	#[test]
	fn an_eq_impl_has_no_members_and_no_written_partial_eq() {
		let case = TestCase::new(indoc! {"
			struct Errno(code: u16);
			impl Errno: PartialEq {
				func eq(&self: Self, &other: Self) -> Bool { self.code == other.code }
			}
			impl Errno: Eq {
				func eq(&self: Self, &other: Self) -> Bool { Bool::True }
			}
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::NotATraitMember,
			DiagnosticCode::DuplicateTraitImpl,
		]);
		case.diagnostics().assert_error_saying(
			"`Errno` is `Eq`, so its `PartialEq` is the compiler's",
		);
	}

	#[test]
	fn builtin_copy_types_and_tuples_satisfy_copy() {
		let case = TestCase::new(indoc! {"
			use ptr::RawPtr;

			memory heap: u32;
			global g: u32 = 0;
			enum Color(value: u8) { Red = 0 }
			struct Owned(p: heap::*u8);
			struct Plain(x: u32);
			func helper(x: i32) -> i32 { x }

			func need_copy<T: Copy>(x: T) {}

			func ok(
				a: u8,
				b: f64,
				v: f32x4,
				r: funcref,
				tf: func(i32) -> i32,
				c: Color,
				ch: Char,
				rp: RawPtr<heap, u8>,
				opt: Option<u32>,
				lay: Layout<heap>,
			) {
				need_copy(a);
				need_copy(b);
				need_copy(v);
				need_copy(r);
				need_copy(tf);
				need_copy(c);
				need_copy(ch);
				need_copy(rp);
				need_copy(opt);
				need_copy(lay);
				need_copy(heap);
				need_copy(g);
				need_copy(helper);
				need_copy(());
				need_copy((a, b, c, rp));
			}

			func rejected(
				p: heap::*u8,
				s: heap::*[u8],
				arr: heap::*[u8; 4],
				owned: Owned,
				plain: Plain,
			) {
				need_copy(p);
				need_copy(s);
				need_copy(arr);
				need_copy((1: u32, p));
				need_copy(owned);
				need_copy(plain);
			}
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
	}

	#[test]
	fn a_copy_impl_for_a_struct_requires_every_field_copy() {
		let case = TestCase::new(indoc! {"
			memory heap: u32;
			enum Color(value: u8) { Red = 0 }
			struct Good(code: u16, value: f32, color: Color, at: (u32, Char));
			impl Good: Copy;

			struct Pair<T>(a: T, b: T);
			impl<T: Copy> Pair<T>: Copy;

			func need_copy<T: Copy>(x: T) {}
			func use_good(x: Pair<Good>) { need_copy(x); }

			struct HoldsPtr(id: u32, ptr: heap::*u8);
			impl HoldsPtr: Copy;

			struct Unbounded<T>(x: T);
			impl<T: StackValue> Unbounded<T>: Copy;
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
		case.diagnostics().assert_error_saying(
			"`Copy` for `HoldsPtr` needs field `ptr` to be `Copy`, but \
			 `heap::*u8` is not known to be",
		);
		assert_eq!(
			case.sema.diagnostics[1].notes,
			["require it on the impl: `T: Copy`"]
		);
	}

	#[test]
	fn a_copy_impl_rejects_builtin_targets_and_members() {
		let case = TestCase::new(indoc! {"
			enum Color(value: u8) { Red = 0 }
			impl Color: Copy;

			struct Tag(id: u32);
			impl Tag: Copy {
				func extra(self: Self) {}
			}
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::DuplicateTraitImpl,
			DiagnosticCode::NotATraitMember,
		]);
		case.diagnostics()
			.assert_error_saying("`Color` is already `Copy` by compiler rule");
	}

	#[test]
	fn an_associated_type_value_satisfies_its_declared_bound() {
		let case = TestCase::new(indoc! {"
			trait Size {}
			impl u32: Size {}
			trait Container { type Item: Size; }
			struct Bag();
			impl Bag: Container { type Item = u32; }
		"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn an_associated_type_value_violating_its_declared_bound_is_reported() {
		let case = TestCase::new(indoc! {"
			trait Size {}
			trait Container { type Item: Size; }
			struct Bag();
			impl Bag: Container { type Item = u8; }
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		case.diagnostics()
			.assert_error_saying("the trait bound `u8: Size` is not satisfied");
	}

	#[test]
	fn an_inherited_default_is_checked_against_the_bound_per_impl() {
		let case = TestCase::new(indoc! {"
			trait Size {}
			trait Container { type Item: Size = u8; }
			struct Bag();
			impl Bag: Container {}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
	}

	/// A target that does not resolve leaves nothing to prove supertraits
	/// for, but a value's bound does not depend on it.
	#[test]
	fn an_impl_of_an_unresolved_target_still_checks_its_values() {
		let case = TestCase::new(indoc! {"
			trait Size {}
			trait Container: Size + StackValue { type Item: Size; func f(self: Self); }
			impl Missing: Container { type Item = u8; func f(self: Self) {} }
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UndeclaredIdentifier,
			DiagnosticCode::TraitBoundViolation,
		]);
		case.diagnostics()
			.assert_error_saying("the trait bound `u8: Size` is not satisfied");
	}

	#[test]
	fn a_value_naming_an_impl_parameter_needs_the_parameter_bounded() {
		let case = TestCase::new(indoc! {"
			trait Size {}
			trait Container { type Item: Size; }
			struct Bounded<T>();
			struct Unbounded<T>();
			impl<T: Size> Bounded<T>: Container { type Item = T; }
			impl<T> Unbounded<T>: Container { type Item = T; }
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		case.diagnostics()
			.assert_error_saying("the trait bound `T: Size` is not satisfied");
	}

	#[test]
	fn a_nested_equality_on_an_associated_type_is_proved_for_the_value() {
		let case = TestCase::new(indoc! {"
			trait Inner { type Value; }
			struct Good();
			struct Bad();
			impl Good: Inner { type Value = u32; }
			impl Bad: Inner { type Value = u8; }
			trait Outer { type Item: Inner::{ Value == u32 }; }
			struct A();
			struct B();
			impl A: Outer { type Item = Good; }
			impl B: Outer { type Item = Bad; }
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AssocTypeEqualityMismatch]);
	}

	#[test]
	fn an_impl_requires_its_traits_supertraits() {
		let case = TestCase::new(indoc! {"
			trait Base {}
			trait Derived: Base {}
			struct Both();
			struct Only();
			impl Both: Base {}
			impl Both: Derived {}
			impl Only: Derived {}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		case.diagnostics().assert_error_saying(
			"the trait bound `Only: Base` is not satisfied",
		);
	}

	#[test]
	fn a_generic_impl_proves_its_supertraits_with_its_own_bounds() {
		let case = TestCase::new(indoc! {"
			trait Marker {}
			trait Base {}
			trait Derived: Base {}
			struct W<T>();
			struct V<T>();
			impl<T: Marker> W<T>: Base {}
			impl<T: Marker> W<T>: Derived {}
			impl<T: Marker> V<T>: Base {}
			impl<T> V<T>: Derived {}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		case.diagnostics().assert_error_saying(
			"the trait bound `V<T>: Base` is not satisfied",
		);
	}

	#[test]
	fn a_supertraits_binding_is_proved_for_the_target() {
		let case = TestCase::new(indoc! {"
			trait Base { type Out; }
			trait Derived: Base::{ Out == u32 } {}
			struct Good();
			struct Bad();
			impl Good: Base { type Out = u32; }
			impl Good: Derived {}
			impl Bad: Base { type Out = u8; }
			impl Bad: Derived {}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AssocTypeEqualityMismatch]);
	}

	/// The source text a diagnostic's label covers.
	fn labelled<'s>(
		source: &'s str,
		diagnostic: &Diagnostic<FileId>,
		index: usize,
	) -> &'s str {
		&source[diagnostic.labels[index].range.clone()]
	}

	const PRELUDE: &str = "
		struct Box<T>();
	";

	#[test]
	fn an_impl_that_keeps_the_contract_reports_nothing() {
		let source = format!(
			"{PRELUDE}{}",
			indoc! {"
			trait Store: StackValue {
				type Item: StackValue;
				func get(self: Self) -> Box<Self::Item>;
				func put(self: Self, item: Self::Item, at: u32);
				func swap<A: StackValue, B: StackValue>(a: A, b: B) -> (B, A);
				func kept(self: Self) -> u32 { 0 }
				const ZERO: Self;
			}
			struct Bag<T>();
			impl<T: StackValue> Bag<T>: Store {
				type Item = T;
				func get(self: Self) -> Box<T> { Box() }
				func put(self: Self, mut item: T, at: u32) {}
				func swap<X: StackValue, Y: StackValue>(a: X, b: Y) -> (Y, X) { (b, a) }
				const ZERO: Bag<T> = Bag();
			}
		"}
		);
		let case = TestCase::new(&source);
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_declaration_without_a_default_must_be_provided() {
		let case = TestCase::new(&format!(
			"{PRELUDE}{}",
			indoc! {"
				trait Store: StackValue {
					type Item;
					type Kept = u8;
					func get(self: Self) -> u32;
					func kept(self: Self) {}
					const N: u32;
					const K: u32 = 0;
				}
				struct Bag();
				impl Bag: Store {}
			"}
		));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::IncompleteTraitImpl]);
		assert_eq!(
			case.sema.diagnostics[0].labels[0].message,
			"missing `Item`, `get`, `N` in implementation"
		);
	}

	#[test]
	fn a_member_of_another_kind_does_not_provide_its_declaration() {
		let case = TestCase::new(&format!(
			"{PRELUDE}{}",
			indoc! {"
				trait Store { func size() -> u32; type Item; }
				struct Bag();
				impl Bag: Store { const size: u32 = 0; func Item() {} }
			"}
		));
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitImplItemKindMismatch,
			DiagnosticCode::TraitImplItemKindMismatch,
			DiagnosticCode::IncompleteTraitImpl,
		]);
		case.diagnostics().assert_error_saying(
			"`size` is a constant, but trait `Store` declares a function",
		);
		case.diagnostics().assert_error_saying(
			"`Item` is a function, but trait `Store` declares an associated \
			 type",
		);
	}

	/// A default supplies the declaration, so a member of another kind is
	/// reported only as such, not also as missing.
	#[test]
	fn a_member_of_another_kind_is_reported_once_where_the_trait_has_a_default()
	{
		let case = TestCase::new(&format!(
			"{PRELUDE}{}",
			indoc! {"
				trait Store { func size() -> u32 { 0 } }
				struct Bag();
				impl Bag: Store { type size = u32; }
			"}
		));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitImplItemKindMismatch]);
	}

	#[test]
	fn a_member_the_trait_does_not_declare_is_reported() {
		let case = TestCase::new(&format!(
			"{PRELUDE}{}",
			indoc! {"
				trait Store {}
				struct Bag();
				impl Bag: Store { func extra() {} type Extra = u8; }
			"}
		));
		case.diagnostics().assert_codes(&[
			DiagnosticCode::NotATraitMember,
			DiagnosticCode::NotATraitMember,
		]);
		case.diagnostics().assert_error_saying(
			"function `extra` is not a member of trait `Store`",
		);
	}

	#[test]
	fn parameter_names_are_part_of_the_contract() {
		let source = format!(
			"{PRELUDE}{}",
			indoc! {"
			trait Store: StackValue {
				func renamed(self: Self, rhs: u32);
				func kept(self: Self, at: u32);
				func receiver(self: Self);
			}
			struct Bag();
			impl Bag: Store {
				func renamed(self: Self, other: u32) {}
				func kept(self: Self, at: u32) {}
				func receiver(this: Self) {}
			}
		"}
		);
		let case = TestCase::new(&source);
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitImplSignatureMismatch,
			DiagnosticCode::TraitImplSignatureMismatch,
		]);
		let [renamed, receiver] = &case.sema.diagnostics[..] else {
			unreachable!()
		};
		assert_eq!(labelled(&source, renamed, 0), "other");
		assert_eq!(renamed.labels[0].message, "expected `rhs`, found `other`");
		assert_eq!(labelled(&source, renamed, 1), "rhs");
		assert_eq!(receiver.labels[0].message, "expected `self`, found `this`");
	}

	/// A name the parser reported missing, in the trait or in the impl, is
	/// compared with nothing, so it is reported once.
	#[test]
	fn a_missing_parameter_name_is_not_a_mismatch() {
		let source = format!(
			"{PRELUDE}{}",
			indoc! {"
			trait Store: StackValue {
				func a(self: Self, _: u32);
				func b(self: Self, at: u32);
			}
			struct Bag();
			impl Bag: Store {
				func a(self: Self, at: u32) {}
				func b(self: Self, _: u32) {}
			}
		"}
		);
		let mut strings = crate::symbols::Keyword::create_interner();
		let graph = recovered_source_graph(&source, &mut strings);
		let sema = crate::tir::check(&graph, &mut strings);
		DiagnosticView::new("conformance", &sema.diagnostics, &graph.files)
			.assert_none();
	}

	#[test]
	fn the_counts_of_type_parameters_and_parameters_must_match() {
		let case = TestCase::new(&format!(
			"{PRELUDE}{}",
			indoc! {"
				trait Store: StackValue {
					func generic<T: StackValue>(x: T);
					func arity(self: Self, a: u32);
				}
				struct Bag();
				impl Bag: Store {
					func generic<T: StackValue, U>(x: T) {}
					func arity(self: Self) {}
				}
			"}
		));
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitImplSignatureMismatch,
			DiagnosticCode::TraitImplSignatureMismatch,
		]);
		assert_eq!(
			case.sema.diagnostics[0].labels[0].message,
			"expected 1 type parameter, found 2"
		);
		assert_eq!(
			case.sema.diagnostics[1].labels[0].message,
			"expected 2 parameters, found 1"
		);
	}

	#[test]
	fn own_type_parameters_correspond_by_position() {
		let case = TestCase::new(&format!(
			"{PRELUDE}{}",
			indoc! {"
				trait Store { func pair<A: StackValue, B: StackValue>(a: A, b: B); }
				struct Bag();
				impl Bag: Store { func pair<A: StackValue, B: StackValue>(a: B, b: A) {} }
			"}
		));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitImplSignatureMismatch]);
		assert_eq!(
			case.sema.diagnostics[0].labels[0].message,
			"expected `A`, found `B`"
		);
	}

	#[test]
	fn a_difference_is_pointed_at_where_each_side_writes_it() {
		let source = format!(
			"{PRELUDE}{}",
			indoc! {"
			trait Store: StackValue { func put(self: Self, slot: Box<(u8, u32)>); }
			struct Bag();
			impl Bag: Store { func put(self: Self, slot: Box<(u8, u64)>) {} }
		"}
		);
		let case = TestCase::new(&source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitImplSignatureMismatch]);
		let diagnostic = &case.sema.diagnostics[0];
		let impl_side = source.rfind("u64").unwrap();
		assert_eq!(diagnostic.labels[0].range.start, impl_side);
		assert_eq!(diagnostic.labels[0].message, "expected `u32`, found `u64`");
		assert_eq!(labelled(&source, diagnostic, 1), "u32");
		assert!(diagnostic.notes.is_empty());
	}

	#[test]
	fn a_difference_behind_a_projection_points_at_the_projection() {
		let source = format!(
			"{PRELUDE}{}",
			indoc! {"
			trait Store: StackValue { type Item; func get(self: Self) -> Box<Self::Item>; }
			struct Bag();
			impl Bag: Store { type Item = u8; func get(self: Self) -> Box<u16> { Box() } }
		"}
		);
		let case = TestCase::new(&source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitImplSignatureMismatch]);
		let diagnostic = &case.sema.diagnostics[0];
		assert_eq!(labelled(&source, diagnostic, 0), "u16");
		assert_eq!(diagnostic.labels[0].message, "expected `u8`, found `u16`");
		assert_eq!(labelled(&source, diagnostic, 1), "Self::Item");
	}

	#[test]
	fn a_difference_behind_an_alias_is_named_in_a_note() {
		let source = format!(
			"{PRELUDE}{}",
			indoc! {"
			type Alias = Box<(u8, u64)>;
			trait Store: StackValue { func put(self: Self, slot: Box<(u8, u32)>); }
			struct Bag();
			impl Bag: Store { func put(self: Self, slot: Alias) {} }
		"}
		);
		let case = TestCase::new(&source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitImplSignatureMismatch]);
		let diagnostic = &case.sema.diagnostics[0];
		assert_eq!(labelled(&source, diagnostic, 0), "Alias");
		assert_eq!(
			diagnostic.notes,
			[
				"they differ in type argument 1 → tuple element 2: expected \
			  `u32`, found `u64`"
			]
		);
	}

	#[test]
	fn a_left_out_result_is_unit_pointed_at_by_the_name() {
		let source = format!(
			"{PRELUDE}{}",
			indoc! {"
			trait Store: StackValue { func count(self: Self) -> u32; }
			struct Bag();
			impl Bag: Store { func count(self: Self) {} }
		"}
		);
		let case = TestCase::new(&source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitImplSignatureMismatch]);
		let diagnostic = &case.sema.diagnostics[0];
		assert_eq!(labelled(&source, diagnostic, 0), "count");
		assert_eq!(diagnostic.labels[0].message, "expected `u32`, found `()`");
	}

	#[test]
	fn a_constant_has_its_declarations_type_with_self_as_the_target() {
		let source = format!(
			"{PRELUDE}{}",
			indoc! {"
			trait Store { const SELF: Self; const N: u32; }
			struct Bag();
			impl Bag: Store { const SELF: Bag = Bag(); const N: u64 = 0; }
		"}
		);
		let case = TestCase::new(&source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitImplConstTypeMismatch]);
		case.diagnostics().assert_error_saying(
			"constant `N` has an incompatible type for trait `Store`",
		);
		assert_eq!(labelled(&source, &case.sema.diagnostics[0], 0), "u64");
	}

	/// An untyped constant is a kind of its own: it implements only an
	/// untyped declaration, and a typed one only a typed declaration.
	#[test]
	fn an_untyped_constant_implements_only_an_untyped_declaration() {
		let source = format!(
			"{PRELUDE}{}",
			indoc! {"
			trait Untyped { const N: int; }
			trait Typed { const N: u32; }
			struct Bag();
			impl Bag: Untyped { const N: u32 = 3; }
			impl Bag: Typed { const N: int = 3; }
		"}
		);
		let case = TestCase::new(&source);
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitImplConstTypeMismatch,
			DiagnosticCode::TraitImplConstTypeMismatch,
		]);
		let found: Vec<_> = case
			.sema
			.diagnostics
			.iter()
			.map(|diagnostic| labelled(&source, diagnostic, 0))
			.collect();
		assert_eq!(found, ["u32", "int"]);
	}

	const ORDERING: &str = "
		trait PartialEq {}
		trait PartialOrd: PartialEq {}
		trait Eq: PartialEq {}
		trait Ord: PartialOrd + Eq {}
		trait Container { type Item: StackValue; }
		struct Bag();
	";

	#[test]
	fn an_impl_function_may_require_less_than_or_as_much_as_its_trait() {
		let case = TestCase::new(&format!(
			"{PRELUDE}{ORDERING}{}",
			indoc! {"
				trait Sorter {
					func fewer<T: StackValue + PartialEq>(x: T);
					func same<T: StackValue + PartialOrd>(x: T);
					func implied<T: StackValue + Ord>(x: T);
				}
				impl Bag: Sorter {
					func fewer<T: StackValue>(x: T) {}
					func same<T: StackValue + PartialOrd>(x: T) {}
					func implied<T: StackValue + PartialEq>(x: T) {}
				}
			"}
		));
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_stricter_bound_is_reported_once_where_it_is_written() {
		let source = format!(
			"{PRELUDE}{ORDERING}{}",
			indoc! {"
			trait Sorter { func sort<T: StackValue + PartialEq>(x: T); }
			impl Bag: Sorter { func sort<T: StackValue + Ord>(x: T) {} }
		"}
		);
		let case = TestCase::new(&source);
		// `Ord` brings `PartialOrd` and `Eq`, which do not follow either; the
		// written bound is the one report.
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ImplStricterThanTrait]);
		case.diagnostics().assert_error_saying(
			"impl has stricter requirements than trait `Sorter`",
		);
		let diagnostic = &case.sema.diagnostics[0];
		assert_eq!(labelled(&source, diagnostic, 0), "Ord");
		assert_eq!(
			diagnostic.labels[0].message,
			"impl has extra requirement `T: Ord`"
		);
		assert_eq!(labelled(&source, diagnostic, 1), "sort");
	}

	#[test]
	fn an_extra_equality_is_a_stricter_requirement() {
		let case = TestCase::new(&format!(
			"{PRELUDE}{ORDERING}{}",
			indoc! {"
				trait Store { func take<U: StackValue + Container>(x: U); }
				impl Bag: Store {
					func take<U: StackValue + Container::{ Item == u32 }>(x: U) {}
				}
			"}
		));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ImplStricterThanTrait]);
		assert_eq!(
			case.sema.diagnostics[0].labels[0].message,
			"impl has extra requirement `U::Item == u32`"
		);
	}

	#[test]
	fn a_conflicting_equality_is_a_stricter_requirement() {
		let case = TestCase::new(&format!(
			"{PRELUDE}{ORDERING}{}",
			indoc! {"
				trait Store { func take<U: StackValue + Container::{ Item == u8 }>(x: U); }
				impl Bag: Store {
					func take<U: StackValue + Container::{ Item == u16 }>(x: U) {}
				}
			"}
		));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ImplStricterThanTrait]);
		assert_eq!(
			case.sema.diagnostics[0].labels[0].message,
			"impl has extra requirement `U::Item == u16`"
		);
	}

	/// The declaration's `Item: PartialEq` reads `V: PartialEq` by its own
	/// `Item = V`, so the function's `V: PartialEq` follows.
	#[test]
	fn a_contract_reads_its_clauses_by_its_own_equalities() {
		let case = TestCase::new(&format!(
			"{PRELUDE}{ORDERING}{}",
			indoc! {"
				trait Store {
					func take<U: StackValue + Container::{ Item == V } + Container::{ Item: PartialEq }, V>(x: U);
				}
				impl Bag: Store {
					func take<U: StackValue + Container::{ Item == V }, V: PartialEq>(x: U) {}
				}
			"}
		));
		case.diagnostics().assert_none();
	}

	/// The function's `Item: PartialEq` reads `V: PartialEq` by its own
	/// `Item = V`, which the declaration states.
	#[test]
	fn an_impl_function_reads_its_clauses_by_its_own_equalities() {
		let case = TestCase::new(&format!(
			"{PRELUDE}{ORDERING}{}",
			indoc! {"
				trait Store {
					func take<U: StackValue + Container::{ Item == V }, V: PartialEq>(x: U);
				}
				impl Bag: Store {
					func take<U: StackValue + Container::{ Item == V } + Container::{ Item: PartialEq }, V>(x: U) {}
				}
			"}
		));
		case.diagnostics().assert_none();
	}

	/// A bound nested on a projection is proved like one on the parameter:
	/// `Item: PartialEq` follows from the trait's `Item: Ord`, `Item: Ord`
	/// follows from nothing.
	#[test]
	fn a_nested_bound_is_proved_from_the_traits() {
		let case = TestCase::new(&format!(
			"{PRELUDE}{ORDERING}{}",
			indoc! {"
				trait Store {
					func strict<U: StackValue + Container>(x: U);
					func loose<U: StackValue + Container::{ Item: Ord }>(x: U);
				}
				impl Bag: Store {
					func strict<U: StackValue + Container::{ Item: Ord }>(x: U) {}
					func loose<U: StackValue + Container::{ Item: PartialEq }>(x: U) {}
				}
			"}
		));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ImplStricterThanTrait]);
		assert_eq!(
			case.sema.diagnostics[0].labels[0].message,
			"impl has extra requirement `U::Item: Ord`"
		);
	}

	#[test]
	fn self_in_a_declarations_bound_is_the_impls_target() {
		let case = TestCase::new(&format!(
			"{PRELUDE}{ORDERING}{}",
			indoc! {"
				trait Into { type Out; }
				trait Convert { func from<T: StackValue + Into::{ Out == Self }>(x: T); }
				impl Bag: Convert {
					func from<T: StackValue + Into::{ Out == Bag }>(x: T) {}
				}
			"}
		));
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_signature_is_compared_under_the_traits_assumptions() {
		let case = TestCase::new(&format!(
			"{PRELUDE}{ORDERING}{}",
			indoc! {"
				trait Store {
					func read<U: Container::{ Item == u32 }>(x: U::Item);
					func write<U: Container::{ Item == u32 }>(x: u32);
				}
				impl Bag: Store {
					func read<U: Container>(x: u32) {}
					func write<U: Container>(x: U::Item) {}
				}
			"}
		));
		// Both read `U::Item` as `u32`, the trait's equality, though the impl
		// does not repeat it.
		case.diagnostics().assert_none();
	}
}
