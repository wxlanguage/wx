//! Resolves `use` imports demand-driven and memoized against cycles, once
//! `decls.rs`'s prescan has populated every namespace's bindings and every
//! `use` item/path segment.

use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use codespan_reporting::diagnostic::Diagnostic;
use string_interner::symbol::SymbolU32;

use crate::{
	ast::{Spanned, StringInterner},
	diagnostics::{DiagnosticCode, SourceSpan, TextSpan},
	symbols::Keyword,
	vfs::FileId,
};

use super::decls::{
	Binding, BindingKey, BindingLookup, BindingTarget, DeclKind, Declarations,
	DuplicateDefinitionDiagnostic, GlobCandidate, GlobImport, ItemLoc,
	Namespace, NamespaceDeclarations, Namespaces, NotFoundReason,
	PackageChainIdx, Scope, Tier, UseItemDecl, UseItemIndex, UseItemKind,
	UsePathIndex, UsePathSegment, Visibility,
};
use super::paths::explain_not_found;
use super::resolutions::{NameResolutions, Reference, Site};

/// Outcome of looking up one `BindingKey` slot for a `use` leaf's target
/// name. Kept distinct from a plain `Option<ItemLoc>` so the caller can
/// tell "nothing by this name here" apart from "something's here, but not
/// visible" — resolution proceeds either way (both carry the `ItemLoc`),
/// but only `Absent` means there's truly nothing to install.
#[derive(Clone, Copy)]
enum ImportSlot {
	Accessible(ItemLoc, Visibility, PackageChainIdx),
	Inaccessible(ItemLoc, Visibility, PackageChainIdx),
	/// No binding for this key at all — genuinely nothing by this name;
	/// `NotFoundReason` says why.
	Absent(NotFoundReason),
	/// A binding exists, but it's an `Error`-recovery placeholder from an
	/// earlier failure already diagnosed elsewhere. Kept distinct from
	/// `Absent` so a consulting `use` item knows not to report "not
	/// found" a second time for the same underlying problem — see its
	/// use in `compute_import_item`.
	Poisoned,
}

impl ImportSlot {
	/// The `BindingTarget` a local binding should install for this slot,
	/// paired with the consulted binding's own visibility — needed to cap
	/// the new binding's visibility (see [`Visibility::cap`]), so a `pub
	/// use` can't escalate a private item's reach. `None` when there's
	/// nothing to install at all; a poisoned slot installs an error, so its
	/// uses stay silent.
	fn resolved(self) -> Option<(BindingTarget, Visibility, PackageChainIdx)> {
		match self {
			Self::Accessible(key, visibility, chain) => {
				Some((BindingTarget::Accessible(key), visibility, chain))
			}
			Self::Inaccessible(key, visibility, chain) => {
				Some((BindingTarget::Inaccessible(key), visibility, chain))
			}
			Self::Poisoned => Some((
				BindingTarget::Error,
				Visibility::Public,
				PackageChainIdx::EMPTY,
			)),
			Self::Absent(_) => None,
		}
	}

	/// The slot once its inaccessibility has been reported: usable, so
	/// nothing reading the installed binding reports it again.
	fn recovered(self) -> Self {
		match self {
			Self::Inaccessible(key, visibility, chain) => {
				Self::Accessible(key, visibility, chain)
			}
			slot => slot,
		}
	}
}

/// A segment of a `use` path that nothing visible binds. It is reported
/// once every import is resolved ([`report_unresolved_imports`]): what
/// explains it, such as where the item can be imported from instead, depends
/// on what other imports bind.
pub(super) struct UnresolvedImport {
	/// The scope the `use` is written in.
	accessor: Scope,
	/// The path before the segment; `None` for a path's first segment.
	prefix: Option<UsePathIndex>,
	name: SymbolU32,
	span: SourceSpan,
	/// The tier `reason` was found in.
	tier: Tier,
	reason: NotFoundReason,
}

#[derive(Clone, Copy)]
enum ResolveStatus<T> {
	Pending,
	Resolving,
	Resolved(T),
	Error,
}

enum ResolveStep<T> {
	Ready(Result<T, ()>),
	/// This slot was still `Resolving` — a cycle just closed. Unlike
	/// `Ready(Err(()))`, nobody has reported this yet; the caller must.
	Cycle,
	Proceed,
}

impl<T: Copy> ResolveStatus<T> {
	/// `Ready`/`Cycle` short-circuit the caller. `Proceed` means the slot
	/// has been marked `Resolving` — a re-entrant `poll` on it now sees the
	/// cycle.
	fn poll(&mut self) -> ResolveStep<T> {
		match *self {
			Self::Resolved(v) => ResolveStep::Ready(Ok(v)),
			Self::Error => ResolveStep::Ready(Err(())),
			Self::Resolving => {
				*self = Self::Error;
				ResolveStep::Cycle
			}
			Self::Pending => {
				*self = Self::Resolving;
				ResolveStep::Proceed
			}
		}
	}

	/// Settles a slot that was `Proceed`d on, from the result of doing the
	/// actual work, and hands that same result back.
	fn finish(&mut self, result: Result<T, ()>) -> Result<T, ()> {
		*self = match result {
			Ok(v) => Self::Resolved(v),
			Err(()) => Self::Error,
		};
		result
	}
}

/// Everything import resolution needs, split out of
/// `DeclarationsBuilder` along the line that actually matters here:
/// `namespaces` (bindings get inserted into it) and `diagnostics` are still
/// mutated; namespace owner records and
/// `use_items`/`use_paths`/`pending_named_imports` are frozen by
/// the time this phase runs. Storing the frozen parts as borrows (not the
/// owned `Vec`/`HashMap` fields `DeclarationsBuilder` has) means
/// reading them never competes with the `&mut self` calls that touch
/// `namespaces`/`diagnostics`.
pub(super) struct ImportResolver<'r> {
	diagnostics: &'r mut Vec<Diagnostic<FileId>>,
	resolutions: &'r mut NameResolutions,
	strings: &'r StringInterner,
	namespaces: &'r mut Namespaces,
	declarations: NamespaceDeclarations<'r>,

	use_items: &'r [UseItemDecl],
	use_paths: &'r [UsePathSegment],
	pending_named_imports:
		&'r FxHashMap<(Scope, SymbolU32), SmallVec<[UseItemIndex; 1]>>,
	pending_glob_targets: &'r FxHashMap<Scope, SmallVec<[UseItemIndex; 1]>>,

	path_state: &'r mut [ResolveStatus<(Namespace, PackageChainIdx)>],
	item_state: &'r mut [ResolveStatus<()>],
	/// Every `use` item currently being resolved, innermost last — pushed
	/// and popped, generically, by `ensure_import_item` for both named leaves
	/// and globs, in lockstep with `item_state` flipping to/from
	/// `Resolving`. Unlike `item_state`'s flat per-item fact, this
	/// preserves the actual call chain, so `resolve_stack[pos..]` can name
	/// a whole loop, not just report that one exists.
	resolve_stack: Vec<UseItemIndex>,
	unresolved_imports: Vec<UnresolvedImport>,
}

impl<'r> ImportResolver<'r> {
	/// Entry point for `DeclarationsBuilder::resolve_imports` — the
	/// only thing `decls.rs` needs to know about this module. Keeps every
	/// other field/method on `ImportResolver` private to this file.
	pub(super) fn resolve_imports(
		diagnostics: &mut Vec<Diagnostic<FileId>>,
		resolutions: &mut NameResolutions,
		strings: &StringInterner,
		namespaces: &mut Namespaces,
		declarations: NamespaceDeclarations<'_>,
		use_items: &[UseItemDecl],
		use_paths: &[UsePathSegment],
		pending_named_imports: &FxHashMap<
			(Scope, SymbolU32),
			SmallVec<[UseItemIndex; 1]>,
		>,
		pending_glob_targets: &FxHashMap<Scope, SmallVec<[UseItemIndex; 1]>>,
	) -> Vec<UnresolvedImport> {
		let mut path_state = vec![ResolveStatus::Pending; use_paths.len()];
		let mut item_state = vec![ResolveStatus::Pending; use_items.len()];
		let mut resolver = ImportResolver {
			diagnostics,
			resolutions,
			strings,
			namespaces,
			declarations,
			use_items,
			use_paths,
			pending_named_imports,
			pending_glob_targets,
			path_state: &mut path_state,
			item_state: &mut item_state,
			resolve_stack: Vec::new(),
			unresolved_imports: Vec::new(),
		};

		// A named leaf installs a real binding; a glob only ever records a
		// lookup-time fallback edge (`ScopeTable::glob_imports`) plus, if
		// `pub`, chases the target's own `pub` globs so cycles are caught
		// here rather than at some arbitrary later lookup.
		for index in 0..use_items.len() {
			resolver.ensure_import_item(UseItemIndex::new(
				u32::try_from(index).unwrap(),
			));
		}
		resolver.namespaces.precompute_package_chain_concats();
		resolver.unresolved_imports
	}

	/// What `key` binds for `accessor` in `target`, or, for a path's first
	/// segment (`None`), unqualified: in `accessor` itself, else in the core
	/// prelude. Each scope read is settled first.
	fn lookup(
		&mut self,
		accessor: Scope,
		target: Option<Namespace>,
		key: BindingKey,
		current: UseItemIndex,
	) -> BindingLookup {
		match target {
			Some(target) => {
				if let Some(scope) = self.namespaces.as_scope(target) {
					self.settle(scope, key.symbol, current);
				}
				self.namespaces.lookup_interning(
					self.use_items,
					accessor,
					target,
					key,
				)
			}
			None => {
				let prelude = self
					.namespaces
					.package_scope(self.namespaces.core_package());
				self.settle(accessor, key.symbol, current);
				self.settle(prelude, key.symbol, current);
				self.namespaces.lookup_unqualified_interning(
					self.use_items,
					accessor,
					key,
				)
			}
		}
	}

	/// Resolves every pending `use` that may bind `name` in `scope`, so a
	/// lookup there reads its final bindings. A name can come from a `use`
	/// not resolved yet, a re-export or an alias a path continues through:
	///
	///   use inner::helper;
	///   mod inner { pub use other::helper; }
	///
	///   use alias::helper;
	///   use real as alias;
	///
	/// Skips `current`, the item whose resolution asks: a bare `use foo;`
	/// or `use x::x;` is a candidate for its own name, and forcing it would
	/// be forcing itself. A candidate already being resolved is skipped when
	/// a definition answers the name anyway, since re-entering it would
	/// report a cycle that is not there.
	fn settle(&mut self, scope: Scope, name: SymbolU32, current: UseItemIndex) {
		// A glob may bring in any name, so every one in `scope` is resolved,
		// but one already being resolved is left to finish: its path is what
		// asks (`pub use self::b::*;`), and a cycle through globs is
		// `compute_glob_import`'s to report.
		if let Some(globs) = self.pending_glob_targets.get(&scope) {
			for &glob in globs {
				if !matches!(
					self.item_state[usize::from(glob)],
					ResolveStatus::Resolving
				) {
					self.ensure_import_item(glob);
				}
			}
		}
		let Some(candidates) = self.pending_named_imports.get(&(scope, name))
		else {
			return;
		};
		for &candidate in candidates {
			if candidate == current {
				continue;
			}
			if matches!(
				self.item_state[usize::from(candidate)],
				ResolveStatus::Resolving
			) {
				let bindings = &self.namespaces.symbols(scope.into()).bindings;
				let defined = [BindingKey::ty(name), BindingKey::value(name)]
					.iter()
					.filter_map(|key| bindings.get(key))
					.any(|binding| {
						!matches!(binding.target, BindingTarget::Error)
					});
				if defined {
					continue;
				}
			}
			self.ensure_import_item(candidate);
		}
	}

	fn insert_binding(
		&mut self,
		scope: Scope,
		key: BindingKey,
		binding: Binding,
		span: TextSpan,
	) {
		let namespace = Namespace::from(scope);
		if self
			.namespaces
			.try_insert_binding(namespace, key, binding)
			.is_err()
		{
			self.report_duplicate(scope, key, span);
		}
	}

	/// Binds a `use` leaf's local name in both tiers. The leaf is one
	/// declaration, so a clash in either tier is reported once, the
	/// value's first.
	fn insert_type_and_value(
		&mut self,
		scope: Scope,
		symbol: SymbolU32,
		ty: Binding,
		value: Binding,
		span: TextSpan,
	) {
		let namespace = Namespace::from(scope);
		let value_key = BindingKey::value(symbol);
		let type_key = BindingKey::ty(symbol);
		let value = self
			.namespaces
			.try_insert_binding(namespace, value_key, value);
		let ty = self.namespaces.try_insert_binding(namespace, type_key, ty);
		match (value, ty) {
			(Err(_), _) => self.report_duplicate(scope, value_key, span),
			(Ok(()), Err(_)) => self.report_duplicate(scope, type_key, span),
			(Ok(()), Ok(())) => {}
		}
	}

	fn report_duplicate(
		&mut self,
		scope: Scope,
		key: BindingKey,
		span: TextSpan,
	) {
		let namespace = Namespace::from(scope);
		let collision_span = self
			.namespaces
			.symbols(namespace)
			.bindings
			.get(&key)
			.expect(
				"a rejected insertion must leave the existing binding in place",
			)
			.declaration_span(self.namespaces, self.use_items);
		self.diagnostics.push(
			DuplicateDefinitionDiagnostic {
				strings: self.strings,
				key,
				definitions: (
					collision_span,
					SourceSpan::new(self.namespaces.file_id(namespace), span),
				),
			}
			.report(),
		);
	}

	fn ensure_import_item(&mut self, index: UseItemIndex) {
		match self.item_state[usize::from(index)].poll() {
			ResolveStep::Ready(_) => return,
			ResolveStep::Cycle => {
				let item = &self.use_items[usize::from(index)];
				let namespace = item.namespace;
				match item.kind {
					UseItemKind::Name { name, alias, .. } => {
						let local_name = alias.unwrap_or(name);
						let visibility = Visibility::from(item.pub_at);

						// `index`'s own (still-paused, outer) call already
						// pushed it here before ever reaching this
						// re-entrant one, so it's always found.
						let pos = self
							.resolve_stack
							.iter()
							.position(|&stacked| stacked == index)
							.expect(
								"an item whose poll() just found itself \
								 Resolving must already be on resolve_stack",
							);
						let diagnostic = self.report_cyclic_import(
							"cyclic import",
							"this import depends on itself",
							&self.resolve_stack[pos..],
						);
						self.diagnostics.push(diagnostic);

						let binding = Binding::import(
							BindingTarget::Error,
							visibility,
							index,
							PackageChainIdx::EMPTY,
						);
						self.insert_type_and_value(
							namespace,
							local_name.inner,
							binding.clone(),
							binding,
							local_name.span,
						);
					}
					// A glob item is never re-entered through this generic
					// path: `compute_glob_import` chases a target's globs
					// through `resolve_stack`, not `ensure_import_item`,
					// checking for re-entrancy itself *before* ever calling
					// back in — see `glob_cycle_is_unsafe`. So by the time
					// `ensure_import_item` would poll a glob item that's
					// already `Resolving`, something upstream failed to
					// guard against it.
					UseItemKind::Glob { .. } => unreachable!(
						"glob cycles are detected and reported via \
						 resolve_stack in compute_glob_import, not here"
					),
				}
				return;
			}
			ResolveStep::Proceed => {}
		}

		self.resolve_stack.push(index);
		self.compute_import_item(index);
		self.resolve_stack.pop();
		let _ = self.item_state[usize::from(index)].finish(Ok(()));
	}

	/// Dispatches to whichever kind `index` actually is — `ensure_import_item`
	/// is the only thing that touches `item_state` and marks the item
	/// resolved once this returns, so both `compute_*` functions below are
	/// free to `return` early on failure.
	fn compute_import_item(&mut self, index: UseItemIndex) {
		let item = &self.use_items[usize::from(index)];
		match item.kind {
			UseItemKind::Name {
				name,
				alias,
				prefix,
			} => self.compute_named_import(index, name, alias, prefix),
			UseItemKind::Glob { path, .. } => {
				self.compute_glob_import(index, path);
			}
		}
	}

	/// The actual named-import resolution logic.
	fn compute_named_import(
		&mut self,
		index: UseItemIndex,
		name: Spanned<SymbolU32>,
		alias: Option<Spanned<SymbolU32>>,
		prefix: Option<UsePathIndex>,
	) {
		let item = &self.use_items[usize::from(index)];
		let namespace = item.namespace;

		let (scope, prefix_chain) = match prefix {
			Some(prefix) => {
				match self.ensure_import_path(namespace, prefix, index) {
					Ok((ns, chain)) => (Some(ns), chain),
					Err(()) => return,
				}
			}
			// Bare `use foo;` — looked up as the first segment of any
			// `use` path is.
			None => (None, PackageChainIdx::EMPTY),
		};
		// `use a::` with no name: the parser reported it, and the prefix is
		// resolved; there is nothing to bind.
		if name.inner == Keyword::Error.symbol() {
			return;
		}

		let (mut type_decl, type_ambiguity) = self.resolve_member_decl(
			namespace,
			scope,
			prefix_chain,
			BindingKey::ty(name.inner),
			name.span,
			index,
		);
		let (mut value_decl, value_ambiguity) = self.resolve_member_decl(
			namespace,
			scope,
			prefix_chain,
			BindingKey::value(name.inner),
			name.span,
			index,
		);
		// Both tiers can name the same candidates (a function is a type and
		// a value), but the leaf is one name: report its ambiguity once.
		if let Some(diagnostic) = value_ambiguity.or(type_ambiguity) {
			self.diagnostics.push(diagnostic);
		}

		let local_name = alias.unwrap_or(name);
		let declared_visibility = Visibility::from(item.pub_at);

		// A leaf imports whatever it can. An inaccessible namespace next to an
		// accessible one is installed `Inaccessible`, unreported: the type of
		// `pub struct P(x: u32)` is importable though its constructor is not,
		// and whoever uses the constructor reports it. With nothing accessible
		// the `use` itself is the error, reported once, here, and installed
		// `Accessible`: having been reported, there is nothing left to defer.
		match (type_decl, value_decl) {
			(ImportSlot::Accessible(..), _)
			| (_, ImportSlot::Accessible(..)) => {}
			(ImportSlot::Inaccessible(loc, _, _), _)
			| (_, ImportSlot::Inaccessible(loc, _, _)) => {
				let file_id = self.namespaces.file_id(namespace.into());
				let diagnostic = report_private_identifier(
					self.namespaces,
					self.strings,
					name.inner,
					SourceSpan::new(file_id, name.span),
					Some(loc),
				);
				self.diagnostics.push(diagnostic);
				type_decl = type_decl.recovered();
				value_decl = value_decl.recovered();
			}
			_ => {}
		}

		// Nothing usable came out of either namespace — either genuinely
		// nothing by this name exists (`Absent`), or it does but is
		// itself an already-diagnosed `Errored` placeholder. Only the
		// former gets a fresh report, here, at the `use` site — but
		// either way, this item installs its *own* `Error` placeholder
		// under its local name, so a later `use` re-exporting it finds
		// `Errored` too and stays silent, however many hops deep the
		// chain goes, instead of hitting genuine `Absent` again and
		// reporting the same underlying problem a second time.
		if matches!(type_decl, ImportSlot::Absent(_) | ImportSlot::Poisoned)
			&& matches!(
				value_decl,
				ImportSlot::Absent(_) | ImportSlot::Poisoned
			) {
			if let (
				ImportSlot::Absent(type_reason),
				ImportSlot::Absent(value_reason),
			) = (type_decl, value_decl)
			{
				// The type tier's reason, unless only the value tier has one.
				let (tier, reason) = match type_reason {
					NotFoundReason::Unbound => (Tier::Value, value_reason),
					_ => (Tier::Type, type_reason),
				};
				let file_id = self.namespaces.file_id(namespace.into());
				self.unresolved_imports.push(UnresolvedImport {
					accessor: namespace,
					prefix,
					name: name.inner,
					span: SourceSpan::new(file_id, name.span),
					tier,
					reason,
				});
			}
			let binding = Binding::import(
				BindingTarget::Error,
				declared_visibility,
				index,
				PackageChainIdx::EMPTY,
			);
			self.insert_type_and_value(
				namespace,
				local_name.inner,
				binding.clone(),
				binding,
				local_name.span,
			);
			return;
		}

		let (type_decl, value_decl) =
			(type_decl.resolved(), value_decl.resolved());
		// One leaf re-exports one name, however many tiers it fills.
		let reexports_private = [type_decl, value_decl]
			.into_iter()
			.flatten()
			.any(|(target, source_visibility, _)| {
				declared_visibility == Visibility::Public
					&& source_visibility == Visibility::Private
					&& matches!(target, BindingTarget::Accessible(_))
			});
		if reexports_private {
			let file_id = self.namespaces.file_id(Namespace::from(namespace));
			let diagnostic = self.report_private_reexport(
				name.inner,
				SourceSpan::new(file_id, name.span),
			);
			self.diagnostics.push(diagnostic);
		}
		let binding = |(target, source_visibility, chain): (
			BindingTarget,
			Visibility,
			PackageChainIdx,
		)| {
			Binding::import(
				target,
				declared_visibility.cap(source_visibility),
				index,
				chain,
			)
		};
		match (type_decl.map(binding), value_decl.map(binding)) {
			(Some(ty), Some(value)) => self.insert_type_and_value(
				namespace,
				local_name.inner,
				ty,
				value,
				local_name.span,
			),
			(Some(ty), None) => self.insert_binding(
				namespace,
				BindingKey::ty(local_name.inner),
				ty,
				local_name.span,
			),
			(None, Some(value)) => self.insert_binding(
				namespace,
				BindingKey::value(local_name.inner),
				value,
				local_name.span,
			),
			(None, None) => unreachable!(
				"a leaf with nothing in either tier returned above"
			),
		}
	}

	/// Resolves a glob's path and the target's glob edges. Rejects cycles
	/// that any accessor could traverse, including private glob cycles on
	/// an ancestor chain. The lookup itself needs no cycle-tracking state.
	fn compute_glob_import(&mut self, index: UseItemIndex, path: UsePathIndex) {
		let namespace = self.use_items[usize::from(index)].namespace;

		let Ok((target, chain)) =
			self.ensure_import_path(namespace, path, index)
		else {
			return;
		};

		let mut unsafe_cycle = false;
		if let Some(candidates) = self
			.namespaces
			.as_scope(target)
			.and_then(|scope| self.pending_glob_targets.get(&scope))
		{
			for &candidate in candidates {
				// O(1) first: `item_state[candidate] == Resolving` iff
				// `candidate` is on `resolve_stack` right now — the two are
				// pushed/popped in lockstep around the exact same
				// `poll()`/`finish()` window in `ensure_import_item` — so this
				// is exactly as accurate as searching the stack directly,
				// just without walking it for every candidate examined,
				// cyclic or not (the overwhelmingly common case).
				if matches!(
					self.item_state[usize::from(candidate)],
					ResolveStatus::Resolving
				) {
					let pos = self
						.resolve_stack
						.iter()
						.position(|&stacked| stacked == candidate)
						.expect(
							"item_state and resolve_stack are kept in \
							 lockstep, so a Resolving item is always found \
							 here",
						);
					if self.glob_cycle_is_unsafe(&self.resolve_stack[pos..]) {
						let diagnostic = self.report_cyclic_import(
							"cyclic glob import",
							"this glob import depends on itself",
							&self.resolve_stack[pos..],
						);
						self.diagnostics.push(diagnostic);
						unsafe_cycle = true;
					}
					// A safe cycle needs nothing further here: `candidate`
					// is already mid-resolution further up this very
					// stack, and that frame will record its own edge (or
					// not) once it gets back control.
					continue;
				}
				self.ensure_import_item(candidate);
			}
		}

		if unsafe_cycle {
			// Never install a cycle that recursive lookup could walk forever.
			return;
		}
		self.namespaces
			.scope_mut(namespace)
			.glob_imports
			.push(GlobImport {
				use_item: index,
				namespace: target,
				chain,
			});
	}

	/// A public edge is crossable by any accessor; a private one only by
	/// an accessor inside its declaring scope. All private scopes must lie
	/// on one ancestor chain for a single accessor to traverse the cycle.
	/// Sibling private globs remain safe: nobody is inside both scopes.
	fn glob_cycle_is_unsafe(&self, cycle: &[UseItemIndex]) -> bool {
		let mut deepest: Option<Scope> = None;
		for use_item in cycle.iter().copied() {
			let item = &self.use_items[usize::from(use_item)];
			if item.pub_at.is_some() {
				continue;
			}
			let candidate = item.namespace;
			deepest = Some(match deepest {
				None => candidate,
				Some(deepest)
					if self.namespaces.contains(candidate, deepest) =>
				{
					deepest
				}
				Some(deepest)
					if self.namespaces.contains(deepest, candidate) =>
				{
					candidate
				}
				Some(_) => return false,
			});
		}
		true
	}

	/// A single `BindingKey` slot lookup — deliberately simpler than
	/// `binding_to_import_scope`: the terminal leaf of a `use` can be any
	/// def kind (function, struct, const...), not just a namespace, so
	/// there's no namespace-entry requirement here, just visibility and
	/// `Def`-ness.
	fn resolve_member_decl(
		&mut self,
		accessor: Scope,
		scope: Option<Namespace>,
		prefix_chain: PackageChainIdx,
		key: BindingKey,
		span: TextSpan,
		current: UseItemIndex,
	) -> (ImportSlot, Option<Diagnostic<FileId>>) {
		let source_span =
			SourceSpan::new(self.namespaces.file_id(accessor.into()), span);

		let (target, visibility, reachable, member_chain) =
			match self.lookup(accessor, scope, key, current) {
				BindingLookup::NotFound { reason } => {
					return (ImportSlot::Absent(reason), None);
				}
				BindingLookup::Found {
					target,
					visibility,
					reachable,
					import,
					chain,
				} => {
					if let Some(loc) = target.loc() {
						self.resolutions.record(
							Site::new(key.tier, source_span),
							Reference::from_lookup(loc, import),
						);
					}
					(target, visibility, reachable, chain)
				}
				// Recovered as an error, as any path's ambiguity is.
				BindingLookup::Ambiguous(mut candidates) => {
					let ambiguity = report_ambiguous_identifier(
						self.namespaces,
						self.strings,
						key.symbol,
						source_span,
						&mut candidates,
					);
					return (ImportSlot::Poisoned, Some(ambiguity));
				}
			};
		let chain = self
			.namespaces
			.concat_package_chains(prefix_chain, member_chain);
		// Nothing is reported here: whether an inaccessible slot is an error
		// depends on the leaf's other namespace (`compute_named_import`), and
		// an ambiguity is the leaf's to report once.
		let slot = match target {
			// Already inaccessible at an earlier link in a re-export chain —
			// can't become more accessible by being re-exported further.
			BindingTarget::Inaccessible(loc) => {
				ImportSlot::Inaccessible(loc, visibility, chain)
			}
			BindingTarget::Accessible(loc) if reachable => {
				ImportSlot::Accessible(loc, visibility, chain)
			}
			BindingTarget::Accessible(loc) => {
				ImportSlot::Inaccessible(loc, visibility, chain)
			}
			// An `Error`-recovery placeholder — already diagnosed by
			// whoever caused that, nothing new to report here.
			BindingTarget::Error => ImportSlot::Poisoned,
		};
		(slot, None)
	}

	fn ensure_import_path(
		&mut self,
		origin: Scope,
		path: UsePathIndex,
		current_item: UseItemIndex,
	) -> Result<(Namespace, PackageChainIdx), ()> {
		match self.path_state[usize::from(path)].poll() {
			ResolveStep::Ready(result) => return result,
			ResolveStep::Cycle => {
				// A path-segment cycle, not an item cycle — `path_state` is
				// keyed by `UsePathIndex`, which a segment can share across
				// several items (`use a::{b, c};`), so there's no single
				// `resolve_stack` frame to build a full-chain report from.
				let segment = self.use_paths[usize::from(path)];
				let file_id = self.namespaces.file_id(origin.into());
				let diagnostic = Diagnostic::error()
					.with_code(DiagnosticCode::CyclicImport.code())
					.with_message("cyclic import")
					.with_label(
						SourceSpan::new(file_id, segment.segment.span)
							.primary_label()
							.with_message(
								"import resolution cycles back to itself here",
							),
					);
				self.diagnostics.push(diagnostic);
				return Err(());
			}
			ResolveStep::Proceed => {}
		}

		let result = self.compute_import_path(origin, path, current_item);
		self.path_state[usize::from(path)].finish(result)
	}

	/// The actual path-segment resolution logic, free to `match`/return
	/// however it likes — `ensure_import_path` above is the only thing that
	/// touches `path_state`, and it always feeds this function's result to
	/// `finish`, so nothing here can leave a slot stuck `Resolving`.
	fn compute_import_path(
		&mut self,
		origin: Scope,
		path: UsePathIndex,
		current_item: UseItemIndex,
	) -> Result<(Namespace, PackageChainIdx), ()> {
		let segment = self.use_paths[usize::from(path)];
		match segment.parent {
			None => self.binding_to_import_scope(
				None,
				PackageChainIdx::EMPTY,
				origin,
				path,
				current_item,
			),
			// Every segment after the first looks its own name up inside
			// the namespace the previous segment resolved to; only the
			// first is looked up unqualified (the `None` branch above),
			// since there's no prior scope yet to look inside of.
			Some(parent) => {
				let (parent_scope, parent_chain) =
					self.ensure_import_path(origin, parent, current_item)?;
				self.binding_to_import_scope(
					Some(parent_scope),
					parent_chain,
					origin,
					path,
					current_item,
				)
			}
		}
	}

	/// Looks up `path`'s own segment in `target_namespace`'s bindings (or
	/// unqualified, for a first segment: `None`),
	/// records both kinds of access (the binding slot itself, and — if it
	/// points to a real def — the def), and validates it as a walkable
	/// scope. `accessor` is who's asking, for the visibility check and for
	/// `source_span`'s file (a `use` path is always written in one file,
	/// regardless of which namespace each segment resolves into).
	/// `current_item` is the `use` item whose resolution drives this call,
	/// which `lookup` does not force: a path segment can be shared across a
	/// group's branches (`use a::{b, c};`), but only one item triggered
	/// computing it.
	fn binding_to_import_scope(
		&mut self,
		target_namespace: Option<Namespace>,
		parent_chain: PackageChainIdx,
		accessor: Scope,
		path: UsePathIndex,
		current_item: UseItemIndex,
	) -> Result<(Namespace, PackageChainIdx), ()> {
		let segment = self.use_paths[usize::from(path)];
		let key = BindingKey::ty(segment.segment.inner);

		let source_span = SourceSpan::new(
			self.namespaces.file_id(accessor.into()),
			segment.segment.span,
		);

		let (target, reachable, lookup_chain) =
			match self.lookup(accessor, target_namespace, key, current_item) {
				BindingLookup::NotFound { reason } => {
					self.unresolved_imports.push(UnresolvedImport {
						accessor,
						prefix: segment.parent,
						name: segment.segment.inner,
						span: source_span,
						tier: Tier::Type,
						reason,
					});
					return Err(());
				}
				BindingLookup::Found {
					target,
					reachable,
					import,
					chain,
					..
				} => {
					if let Some(loc) = target.loc() {
						self.resolutions.record(
							Site::new(key.tier, source_span),
							Reference::from_lookup(loc, import),
						);
					}
					(target, reachable, chain)
				}
				BindingLookup::Ambiguous(mut candidates) => {
					let diagnostic = report_ambiguous_identifier(
						self.namespaces,
						self.strings,
						segment.segment.inner,
						source_span,
						&mut candidates,
					);
					self.diagnostics.push(diagnostic);
					return Err(());
				}
			};

		if !reachable {
			// Reported here and now, not deferred like a leaf's
			// `BindingTarget::Inaccessible` — this *is* the reference
			// site, so there's nothing to defer to. Walking continues
			// past it (rather than bailing) so a genuinely separate
			// problem further down the path — the next segment, or the
			// leaf, not existing — still gets its own diagnostic instead
			// of being silently swallowed by this one.
			let diagnostic = report_private_identifier(
				self.namespaces,
				self.strings,
				segment.segment.inner,
				source_span,
				target.loc(),
			);
			self.diagnostics.push(diagnostic);
		}
		let BindingTarget::Accessible(loc) = target else {
			return Err(());
		};

		match self.declarations.entered_by(self.namespaces, loc) {
			Some(namespace) => {
				let mut chain = self
					.namespaces
					.concat_package_chains(parent_chain, lookup_chain);
				if let DeclKind::PackageInstance(id) = self.namespaces.kind(loc)
					&& !self.namespaces.package_instances()[usize::from(id)]
						.is_self_package()
				{
					chain = self.namespaces.append_package_chain(chain, id);
				}
				Ok((namespace, chain))
			}
			None => {
				let diagnostic = report_cannot_use_as_namespace(
					self.namespaces,
					self.strings,
					segment.segment.inner,
					source_span,
					loc,
				);
				self.diagnostics.push(diagnostic);
				Err(())
			}
		}
	}

	/// Reconstructs the literal `::`-joined text of a `use` path prefix, as
	/// the user wrote it, from `path`'s root down to (but not including) the
	/// segment that failed — purely for naming what was searched in a
	/// diagnostic; nothing else needs this text. A bare leaf with no prefix
	/// at all has no `path` to pass here — callers handle that `None` case
	/// themselves, since an empty path has nothing for this to walk.
	fn format_import_path(&self, path: UsePathIndex) -> String {
		written_use_path(self.strings, self.use_paths, path)
	}

	/// The label for one frame of a reported cycle: the source path it's
	/// importing from, not the local name it binds:
	///
	///   mod a { pub use super::b::x; }
	///   mod b { pub use super::a::x; }
	///
	/// Both bind the local name `x`, so showing that would read as
	/// `x -> x -> x`; the source path (`super::b::x`, `super::a::x`) is
	/// what actually tells the two hops apart. A glob has no local name
	/// to fall back on anyway, so this keeps named leaves consistent.
	fn cycle_frame_label(&self, index: UseItemIndex) -> (String, SourceSpan) {
		let item = &self.use_items[usize::from(index)];
		let file_id = self.namespaces.file_id(item.namespace.into());
		match item.kind {
			UseItemKind::Name { name, prefix, .. } => {
				let leaf = self.strings.resolve(name.inner).unwrap();
				let text = match prefix {
					Some(prefix) => {
						format!("{}::{leaf}", self.format_import_path(prefix))
					}
					None => leaf.to_string(),
				};
				(text, SourceSpan::new(file_id, name.span))
			}
			UseItemKind::Glob { path, span } => {
				let text = format!("{}::*", self.format_import_path(path));
				(text, SourceSpan::new(file_id, span))
			}
		}
	}

	/// Reports a cyclic import, naming every item in the loop rather than
	/// only the edge that happened to close it (mirrors
	/// `report_cyclic_type_dependency`'s use of `sig_stack`, on signature
	/// cycles). Shared by named-leaf and glob cycles, which differ only in
	/// wording, not shape — callers pass `message`/`primary_label`
	/// directly rather than this function reconstructing them from a
	/// flag. `frames` is the cycle as `resolve_stack` recorded it.
	fn report_cyclic_import(
		&self,
		message: &str,
		primary_label: &str,
		frames: &[UseItemIndex],
	) -> Diagnostic<FileId> {
		let (first_text, first_span) = self.cycle_frame_label(frames[0]);
		let mut diagnostic = Diagnostic::error()
			.with_code(DiagnosticCode::CyclicImport.code())
			.with_message(message)
			.with_label(first_span.primary_label().with_message(primary_label));

		let mut texts = Vec::with_capacity(frames.len());
		texts.push(first_text);
		for &frame in &frames[1..] {
			let (text, span) = self.cycle_frame_label(frame);
			diagnostic = diagnostic.with_label(
				span.secondary_label().with_message("through here"),
			);
			texts.push(text);
		}

		// A cycle closes back onto its first item, so that name repeats at
		// the end. Only worth spelling out once two items are involved — a
		// self-referential one is already clear from its single label.
		if texts.len() > 1 {
			diagnostic = diagnostic.with_note(format!(
				"cycle: `{}` -> `{}`",
				texts.join("` -> `"),
				texts[0],
			));
		}

		diagnostic
	}

	fn report_private_reexport(
		&self,
		name: SymbolU32,
		span: SourceSpan,
	) -> Diagnostic<FileId> {
		let name = self.strings.resolve(name).unwrap();
		Diagnostic::error()
			.with_code(DiagnosticCode::PrivateReexport.code())
			.with_message(format!(
				"`{name}` is private, and cannot be re-exported"
			))
			.with_label(span.primary_label())
			.with_note(format!(
				"consider marking `{name}` as `pub` in the imported module"
			))
	}
}

/// Modelled on rustc's E0659: several `pub use path::*;` re-exports supply
/// the same name, and nothing here picks one over another. The labels
/// point at the responsible `pub use` edges, not the ultimate definitions
/// — each definition is perfectly fine on its own, and it's exposing more
/// than one of them under the same name that isn't.
///
/// A free function, not an `ImportResolver` method — `paths.rs`'s general
/// path walker hits the exact same `BindingLookup::Ambiguous` case (rustc
/// reports the same E0659 regardless of whether the ambiguous name was
/// reached through a bare reference, a `use` import, or an arbitrary path
/// segment, verified empirically against all three), and pulls this in
/// from here rather than duplicating it, since ambiguity is fundamentally
/// a glob-import concept that belongs with the rest of import resolution.
pub(super) fn report_ambiguous_identifier(
	namespaces: &Namespaces,
	strings: &StringInterner,
	name: SymbolU32,
	span: SourceSpan,
	candidates: &mut [GlobCandidate],
) -> Diagnostic<FileId> {
	let resolved_name = strings.resolve(name).unwrap();
	let mut diagnostic = Diagnostic::error()
		.with_code(DiagnosticCode::AmbiguousIdentifier.code())
		.with_message(format!("`{resolved_name}` is ambiguous"))
		.with_label(span.primary_label().with_message("ambiguous name"));
	// In the order the globs are written, not the order they resolved in.
	// Stable, so the candidates one glob led to keep their order.
	candidates.sort_by_key(|candidate| usize::from(candidate.glob));
	for (index, candidate) in candidates.iter().enumerate() {
		let loc = candidate.target.loc().expect(
			"an ambiguity candidate always carries a real DefKey — \
			 CandidateMerge::push never lets a BindingTarget::Error \
			 become one",
		);
		let noun = namespaces.kind(loc).noun();
		let also = if index == 0 { "" } else { "also " };
		diagnostic = diagnostic.with_label(
			candidate.span.secondary_label().with_message(format!(
				"could {also}refer to the {noun} imported here"
			)),
		);
	}
	diagnostic.with_note(format!(
		"consider adding an explicit import of `{resolved_name}` to disambiguate"
	))
}

/// Reports each `use` path segment nothing visible binds, explained as a
/// path's own is ([`explain_not_found`]), now that every import is resolved.
pub(super) fn report_unresolved_imports(
	decls: &Declarations,
	strings: &StringInterner,
	use_paths: &[UsePathSegment],
	unresolved: Vec<UnresolvedImport>,
	diagnostics: &mut Vec<Diagnostic<FileId>>,
) {
	for import in unresolved {
		let name = strings.resolve(import.name).unwrap();
		let (full_path, label_message) = match import.prefix {
			Some(prefix) => {
				let prefix_text = written_use_path(strings, use_paths, prefix);
				(
					format!("{prefix_text}::{name}"),
					format!("no `{name}` in `{prefix_text}`"),
				)
			}
			None => (name.to_string(), "not found in this module".to_string()),
		};
		let diagnostic = Diagnostic::error()
			.with_code(DiagnosticCode::UnresolvedImport.code())
			.with_message(format!("unresolved import `{full_path}`"))
			.with_label(
				import.span.primary_label().with_message(label_message),
			);
		diagnostics.push(explain_not_found(
			decls,
			strings,
			import.accessor,
			import.name,
			import.tier,
			import.reason,
			diagnostic,
		));
	}
}

/// The `::`-joined text of a `use` path, as written, from its root down to
/// `path`: what a diagnostic names as searched.
fn written_use_path(
	strings: &StringInterner,
	use_paths: &[UsePathSegment],
	path: UsePathIndex,
) -> String {
	let mut segments = Vec::new();
	let mut current = Some(path);
	while let Some(index) = current {
		let segment = use_paths[usize::from(index)];
		segments.push(strings.resolve(segment.segment.inner).unwrap());
		current = segment.parent;
	}
	segments.reverse();
	segments.join("::")
}

/// A free function for the same reason `report_ambiguous_identifier` is:
/// `paths.rs` hits the same "resolved, but not visible" case and reuses
/// this rather than duplicating it.
///
/// `loc` is `Option` so the message can name the item's kind when
/// known (matching rustc's `` struct `Priv` is private ``) — `None` only
/// for a `Found(BindingTarget::Error, _)` reached through an
/// already-errored glob candidate (see `CandidateMerge::push`), which has
/// a `Visibility` to fail the check with but no real item behind it.
pub(super) fn report_private_identifier(
	namespaces: &Namespaces,
	strings: &StringInterner,
	name: SymbolU32,
	span: SourceSpan,
	loc: Option<ItemLoc>,
) -> Diagnostic<FileId> {
	let name = strings.resolve(name).unwrap();
	let noun = loc.map(|loc| namespaces.kind(loc).noun());
	let message = match noun {
		Some(noun) => format!("{noun} `{name}` is private"),
		None => format!("`{name}` is private"),
	};
	Diagnostic::error()
		.with_code(DiagnosticCode::PrivateItem.code())
		.with_message(message)
		.with_label(span.primary_label().with_message("this item is not `pub`"))
}

/// A free function for the same reason its siblings above are: `paths.rs`'s
/// general path walker hits this too (a segment resolved to something
/// real, but there are more segments after it and it isn't a namespace).
///
/// `imports.rs`'s call site is a permanent fact about `use` paths — they
/// can only ever traverse namespace-graph entries. `paths.rs`'s is only
/// provisional: it stops being automatically fatal once `impls.rs`'s
/// dispatch tables let a caller try member-lookup first. That's a
/// difference in whether a caller invokes this at all, not in what it says
/// once it does — hence one function, not two.
///
/// `loc` is required, not `Option`, unlike `report_private_identifier`:
/// both call sites already know they have a real item in hand (a
/// `BindingTarget::Error` mid-path is handled — or skipped — before either
/// one gets here).
pub(super) fn report_cannot_use_as_namespace(
	namespaces: &Namespaces,
	strings: &StringInterner,
	name: SymbolU32,
	span: SourceSpan,
	loc: ItemLoc,
) -> Diagnostic<FileId> {
	let name = strings.resolve(name).unwrap();
	let noun = namespaces.kind(loc).noun();
	Diagnostic::error()
		.with_code(DiagnosticCode::CannotUseAsNamespace.code())
		.with_message(format!("cannot use {noun} `{name}` as a namespace"))
		.with_label(span.primary_label())
}

#[cfg(test)]
mod tests {
	use std::collections::HashMap;

	use indoc::indoc;

	use super::*;
	use crate::testing::DiagnosticView;
	use crate::tir::decls::{Declarations, Tier};
	use crate::vfs;

	/// Builds definitions and inspects the bindings installed by `use` resolution.
	struct TestCase {
		graph: vfs::CompilationUnit,
		strings: StringInterner,
		decls: Declarations,
		diagnostics: Vec<Diagnostic<FileId>>,
	}

	impl TestCase {
		fn from_graph(
			graph: vfs::CompilationUnit,
			mut strings: StringInterner,
		) -> Self {
			let parser_diagnostics = graph.collect_parser_diagnostics();
			DiagnosticView::new("parse", &parser_diagnostics, &graph.files)
				.assert_no_errors();
			let linker_diagnostics = graph.collect_linker_diagnostics();
			DiagnosticView::new("link", &linker_diagnostics, &graph.files)
				.assert_no_errors();

			let mut diagnostics = Vec::new();
			let mut resolutions = NameResolutions::default();
			let (decls, ast_nodes) = Declarations::build(
				&graph.packages,
				&graph.asts,
				&graph.files,
				&mut strings,
				&mut diagnostics,
				&mut resolutions,
				graph.core_package,
				graph.root_package,
			);
			// Only Phase 1 (decls.rs + this module) is under test here —
			// `ast_nodes` is Phase 2's input, and dropping it now is what
			// lets `decls` (and `graph`, moved below) outlive this
			// constructor with no lingering borrow between them.
			drop(ast_nodes);

			TestCase {
				graph,
				strings,
				decls,
				diagnostics,
			}
		}

		fn new(source: &str) -> Self {
			let mut strings = crate::symbols::Keyword::create_interner();
			let mut builder = vfs::CompilationUnitBuilder::new(&mut strings);
			builder.load_core();
			let root_id = builder
				.load_package(
					vfs::AbsolutePath::new("/main.wx"),
					&vfs::VirtualFileSource::from_relative(HashMap::from([(
						"main.wx".to_string(),
						source.to_string(),
					)])),
				)
				.unwrap();
			Self::from_graph(builder.build(root_id), strings)
		}

		fn new_workspace(
			entry_path: vfs::AbsolutePath,
			workspace: HashMap<vfs::AbsolutePath, String>,
		) -> Self {
			let mut strings = crate::symbols::Keyword::create_interner();
			let mut builder = vfs::CompilationUnitBuilder::new(&mut strings);
			builder.load_core();
			let root_id = builder
				.load_package(
					entry_path,
					&vfs::VirtualFileSource::new(workspace),
				)
				.unwrap();
			Self::from_graph(builder.build(root_id), strings)
		}

		fn root_namespace(&self) -> Namespace {
			self.decls
				.namespaces
				.package_scope(self.decls.root_package)
				.into()
		}

		fn diagnostics(&self) -> DiagnosticView<'_> {
			DiagnosticView::new("prescan", &self.diagnostics, &self.graph.files)
		}

		/// Inspects a stored binding without following glob imports or checking privacy.
		fn direct_binding(
			&self,
			namespace: Namespace,
			tier: Tier,
			name: &str,
		) -> Option<&Binding> {
			let symbol = self.strings.get(name)?;
			self.decls
				.namespaces
				.symbols(namespace)
				.bindings
				.get(&BindingKey::new(tier, symbol))
		}

		#[track_caller]
		fn expect_direct_decl(
			&self,
			namespace: Namespace,
			tier: Tier,
			name: &str,
		) -> ItemLoc {
			let target = self
				.direct_binding(namespace, tier, name)
				.map(|binding| binding.target);
			let Some(BindingTarget::Accessible(key)) = target else {
				panic!(
					"expected an Accessible direct {} binding for `{name}` in {namespace:?}, got {target:?}",
					tier.noun(),
				);
			};
			key
		}

		/// Follows a bound name to the namespace it names — e.g. the
		/// namespace a `mod inner { ... }` or `mod inner;` declares.
		#[track_caller]
		fn child_namespace(
			&self,
			namespace: Namespace,
			name: &str,
		) -> Namespace {
			let key = self.expect_direct_decl(namespace, Tier::Type, name);
			self.decls.entered_by(key).unwrap_or_else(|| {
				panic!(
					"`{name}` is not a namespace: {:?}",
					key.symbol_kind(&self.decls)
				)
			})
		}

		/// The namespaces `namespace` glob-imports, in declaration order.
		fn glob_targets(&self, namespace: Namespace) -> Vec<Namespace> {
			let scope = self
				.decls
				.namespaces
				.as_scope(namespace)
				.expect("only a scope has globs");
			self.decls
				.namespaces
				.scope(scope)
				.glob_imports
				.iter()
				.map(|glob| glob.namespace)
				.collect()
		}
	}

	#[test]
	fn use_binds_to_the_same_decl_as_the_original() {
		let case = TestCase::new(indoc! {"
			mod inner {
				pub func helper() -> i32 { 1 }
			}
			use inner::helper;
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let inner = case.child_namespace(root, "inner");
		let original = case.expect_direct_decl(inner, Tier::Value, "helper");
		let imported = case.expect_direct_decl(root, Tier::Value, "helper");
		assert_eq!(imported, original);
	}

	#[test]
	fn use_resolves_an_enum_variant() {
		let case = TestCase::new(indoc! {"
			enum Color { Red, Green, Blue }
			use Color::Red;
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let color = case.child_namespace(root, "Color");
		let original = case.expect_direct_decl(color, Tier::Value, "Red");
		let imported = case.expect_direct_decl(root, Tier::Value, "Red");
		assert_eq!(imported, original);
	}

	/// Every other test in this module resolves within a single virtual
	/// file, same as `mod { ... }` blocks — this pins down that a `use`
	/// target behind a `mod math;` file declaration resolves exactly the
	/// same way across the file boundary.
	#[test]
	fn use_resolves_a_name_declared_in_another_file() {
		let case = TestCase::new_workspace(
			vfs::AbsolutePath::new("/main.wx"),
			HashMap::from([
				(
					vfs::AbsolutePath::new("/main.wx"),
					"mod math;\nuse math::add;".to_string(),
				),
				(
					vfs::AbsolutePath::new("/math.wx"),
					"pub func add() -> i32 { 1 }".to_string(),
				),
			]),
		);
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let math = case.child_namespace(root, "math");
		let original = case.expect_direct_decl(math, Tier::Value, "add");
		let imported = case.expect_direct_decl(root, Tier::Value, "add");
		assert_eq!(imported, original);
	}

	#[test]
	fn use_with_alias_binds_under_the_alias_name() {
		let case = TestCase::new(indoc! {"
			func add() -> i32 { 1 }
			use add as sub;
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let original = case.expect_direct_decl(root, Tier::Value, "add");
		let aliased = case.expect_direct_decl(root, Tier::Value, "sub");
		assert_eq!(aliased, original);
	}

	#[test]
	fn use_of_private_item_reports_immediately_and_recovers_as_accessible() {
		let case = TestCase::new(indoc! {"
			mod inner {
				func secret() -> i32 { 1 }
			}
			use inner::secret;
		"});
		// A `use` is itself a reference site with everything needed to
		// check accessibility right now, so privacy is reported here
		// rather than deferred — deferring would risk the problem never
		// being reported at all if nothing else ever consults this
		// binding again.
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::PrivateItem]);
		case.diagnostics().assert_error_with(
			DiagnosticCode::PrivateItem,
			|diagnostic| {
				assert_eq!(diagnostic.message, "function `secret` is private")
			},
		);

		let root = case.root_namespace();
		case.expect_direct_decl(root, Tier::Value, "secret");
	}

	#[test]
	fn use_imports_both_namespaces_when_a_name_occupies_both() {
		let case = TestCase::new(indoc! {"
			mod x {
				pub type Y = u32;

				pub const Y: u32 = 42;
			}

			use x::Y;
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		case.expect_direct_decl(root, Tier::Type, "Y");
		case.expect_direct_decl(root, Tier::Value, "Y");
	}

	#[test]
	fn unresolved_leaf_reports_unresolved_import() {
		let case = TestCase::new(indoc! {"
			mod math {
				pub mod inner {
					pub func helper() -> i32 { 1 }
				}
			}

			use math::inner::add;
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnresolvedImport]);
		case.diagnostics().assert_error_with(
			DiagnosticCode::UnresolvedImport,
			|diagnostic| {
				assert_eq!(
					diagnostic.message,
					"unresolved import `math::inner::add`"
				);
				assert!(
					diagnostic
						.labels
						.iter()
						.any(|label| label.message
							== "no `add` in `math::inner`"),
					"{:#?}",
					diagnostic.labels
				);
			},
		);
	}

	#[test]
	fn reexporting_an_unresolved_import_does_not_report_again() {
		// `nonexistent` fails to resolve once, at its own `use` item —
		// `outer`'s re-export of that same (nonexistent) name should
		// propagate the already-diagnosed error state silently, not
		// produce a second, redundant "unresolved import" diagnostic.
		let case = TestCase::new(indoc! {"
			use nonexistent;

			mod outer {
				pub use super::nonexistent;
			}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnresolvedImport]);
	}

	#[test]
	fn aliased_reimport_of_an_unresolved_name_does_not_report_again() {
		// Both items search for the same (nonexistent) `undefined` — the
		// alias only changes what *local* name the second one installs,
		// not what it searches for, so it must still find the first
		// item's `Errored` placeholder and stay silent.
		let case = TestCase::new(indoc! {"
			use undefined;
			use undefined as defined;
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnresolvedImport]);
	}

	#[test]
	fn private_segment_does_not_block_a_deeper_unresolved_error() {
		// `inner` is private *and* `add` doesn't exist inside it — walking
		// must not stop at the first problem, so both get reported.
		let case = TestCase::new(indoc! {"
			mod math {
				mod inner {
					pub func helper() -> i32 { 1 }
				}
			}

			use math::inner::add;
		"});

		case.diagnostics().assert_codes(&[
			DiagnosticCode::PrivateItem,
			DiagnosticCode::UnresolvedImport,
		]);
	}

	#[test]
	fn private_path_segment_reports_private_item() {
		let case = TestCase::new(indoc! {"
			mod outer {
				mod inner {
					pub func helper() -> i32 { 1 }
				}
			}

			use outer::inner::helper;
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::PrivateItem]);
		case.diagnostics().assert_error_with(
			DiagnosticCode::PrivateItem,
			|diagnostic| {
				assert_eq!(diagnostic.message, "module `inner` is private")
			},
		);
	}

	#[test]
	fn non_module_path_prefix_reports_not_a_namespace() {
		let case = TestCase::new(indoc! {"
			struct Helper( x: i32 );

			use Helper::something;
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CannotUseAsNamespace]);
		case.diagnostics().assert_error_with(
			DiagnosticCode::CannotUseAsNamespace,
			|diagnostic| {
				assert_eq!(
					diagnostic.message,
					"cannot use struct `Helper` as a namespace"
				)
			},
		);
	}

	/// Covers three properties of the same mutually-recursive re-export at
	/// once (previously three separate tests, each compiling this identical
	/// fixture on its own): the diagnostic's message, that a cycle does not
	/// also cascade into a spurious "unresolved import" for one of its own
	/// participants while the resolver unwinds it, and that the note names
	/// each hop by its source path (not the shared local name `x`, which
	/// would tell a reader nothing about which `x` is which).
	#[test]
	fn mutually_recursive_reexports_report_cyclic_import() {
		let case = TestCase::new(indoc! {"
			mod a {
				pub use super::b::x;
			}

			mod b {
				pub use super::a::x;
			}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicImport]);
		case.diagnostics().assert_error_with(
			DiagnosticCode::CyclicImport,
			|diagnostic| {
				assert_eq!(diagnostic.message, "cyclic import");
				assert!(
					diagnostic.notes.iter().any(|note| note
						== "cycle: `super::b::x` -> `super::a::x` -> `super::b::x`"),
					"expected the full chain in a note, got: {:?}",
					diagnostic.notes
				);
			},
		);
	}

	#[test]
	fn direct_definition_anchors_an_apparent_import_cycle() {
		let case = TestCase::new(indoc! {"
			mod a {
				pub func x() -> i32 { 1 }
				pub use super::b::x;
			}

			mod b {
				pub use super::a::x;
			}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::DuplicateDefinition]);
	}

	#[test]
	fn pending_import_still_fills_the_other_symbol_namespace() {
		let case = TestCase::new(indoc! {"
			use a::X;

			mod a {
				pub const X: i32 = 1;
				pub use super::source::X;
			}

			mod source {
				pub type X = u32;
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		case.expect_direct_decl(root, Tier::Type, "X");
		case.expect_direct_decl(root, Tier::Value, "X");
	}

	/// Both definitions competing here are the local `use` declarations. The
	/// original function in `a` is merely the first import's target and should
	/// not be presented as the previous definition of the local binding.
	#[test]
	fn duplicate_named_import_labels_the_first_use() {
		let source = indoc! {"
			mod a {
				pub func pick() -> i32 { 1 }
			}
			mod b {
				pub func pick() -> i32 { 2 }
			}

			use a::pick;
			use b::pick;
		"};
		let case = TestCase::new(source);
		let expected_start =
			source.find("use a::pick").unwrap() + "use a::".len();

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::DuplicateDefinition]);
		case.diagnostics().assert_error_with(
			DiagnosticCode::DuplicateDefinition,
			|diagnostic| {
				let secondary = diagnostic
					.labels
					.iter()
					.find(|label| {
						label.style
							== codespan_reporting::diagnostic::LabelStyle::Secondary
					})
					.expect(
						"duplicate definition should identify the first binding",
					);
				assert_eq!(secondary.range, expected_start..expected_start + 4);
			},
		);
	}

	#[test]
	fn reexport_chain_of_two_hops_resolves_to_the_original_decl() {
		let case = TestCase::new(indoc! {"
			mod a {
				mod b {
					pub func f() -> i32 { 1 }
				}
				pub use b::f;
			}
			use a::f;
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let a = case.child_namespace(root, "a");
		let b = case.child_namespace(a, "b");
		let original = case.expect_direct_decl(b, Tier::Value, "f");
		let reexported = case.expect_direct_decl(root, Tier::Value, "f");
		assert_eq!(reexported, original);
	}

	#[test]
	fn self_referential_single_hop_reports_unresolved_not_cyclic() {
		// `super::a` loops straight back to `a` itself, so naively this
		// looks the same as a genuine cycle — but nothing *other* than
		// this very item ever claims to define `x`, so there's no real
		// multi-step dependency loop, just a name that doesn't exist.
		// Matches rustc: this is E0433 ("unresolved import"), not E0391
		// ("cycle detected").
		let case = TestCase::new(indoc! {"
			mod a {
				pub use super::a::x;
			}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnresolvedImport]);
		case.diagnostics().assert_error_with(
			DiagnosticCode::UnresolvedImport,
			|diagnostic| {
				assert_eq!(
					diagnostic.message,
					"unresolved import `super::a::x`"
				);
			},
		);
	}

	#[test]
	fn self_referential_path_prefix_reports_unresolved_not_cyclic() {
		// Same shape as the leaf-level self-reference above, but through
		// the prefix instead: `x`'s own use item registers itself as a
		// candidate for the prefix segment "x", so forcing it from
		// within the prefix's lookup would force this exact
		// resolution from inside itself — a single unresolvable claim,
		// not a genuine multi-item cycle.
		let case = TestCase::new(indoc! {"
			use x::x;
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnresolvedImport]);
		case.diagnostics().assert_error_with(
			DiagnosticCode::UnresolvedImport,
			|diagnostic| {
				assert_eq!(diagnostic.message, "unresolved import `x`")
			},
		);
	}

	#[test]
	fn use_group_binds_every_name() {
		let case = TestCase::new(indoc! {"
			mod math {
				pub func add() -> i32 { 1 }
				pub func sub() -> i32 { 2 }
			}
			use math::{add, sub};
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		case.expect_direct_decl(root, Tier::Value, "add");
		case.expect_direct_decl(root, Tier::Value, "sub");
	}

	#[test]
	fn use_before_the_module_it_imports_from_still_resolves() {
		let case = TestCase::new(indoc! {"
			use inner::helper;
			mod inner {
				pub func helper() -> i32 { 1 }
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		case.expect_direct_decl(root, Tier::Value, "helper");
	}

	#[test]
	fn use_via_self_crate_and_super() {
		let case = TestCase::new(indoc! {"
			mod outer {
				pub func helper() -> i32 { 1 }
				use self::helper as via_self;
				mod inner {
					use super::helper as via_super;
					use package::outer::helper as via_crate;
				}
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let outer = case.child_namespace(root, "outer");
		let inner = case.child_namespace(outer, "inner");

		case.expect_direct_decl(outer, Tier::Value, "via_self");
		case.expect_direct_decl(inner, Tier::Value, "via_super");
		case.expect_direct_decl(inner, Tier::Value, "via_crate");
	}

	#[test]
	fn use_path_starts_in_the_core_prelude() {
		let case = TestCase::new(indoc! {"
			use Bool::*;
			use Ordering::Less;
			mod inner {
				use Ordering as Order;
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let core = case
			.decls
			.namespaces
			.package_scope(case.decls.namespaces.core_package())
			.into();
		let ordering = case.child_namespace(core, "Ordering");
		assert_eq!(
			case.expect_direct_decl(root, Tier::Value, "Less"),
			case.expect_direct_decl(ordering, Tier::Value, "Less"),
		);
		assert_eq!(
			case.glob_targets(root),
			[case.child_namespace(core, "Bool")]
		);
		let inner = case.child_namespace(root, "inner");
		assert_eq!(
			case.expect_direct_decl(inner, Tier::Type, "Order"),
			case.expect_direct_decl(core, Tier::Type, "Ordering"),
		);
	}

	#[test]
	fn use_path_finds_its_own_scope_before_the_prelude() {
		let case = TestCase::new(indoc! {"
			mod Ordering {
				pub func Less() {}
			}
			use Ordering::Less;
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let own = case.child_namespace(root, "Ordering");
		assert_eq!(
			case.expect_direct_decl(root, Tier::Value, "Less"),
			case.expect_direct_decl(own, Tier::Value, "Less"),
		);
	}

	#[test]
	fn import_only_claims_the_namespace_it_occupies() {
		let case = TestCase::new(indoc! {"
			const Y: i32 = 1;

			mod x {
				pub type Y = u32;
			}

			use x::Y;
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		case.expect_direct_decl(root, Tier::Value, "Y");
		case.expect_direct_decl(root, Tier::Type, "Y");
	}

	#[test]
	fn reexport_of_a_public_item_stays_accessible() {
		// Control case — no capping needed here (pub -> pub), so this
		// should already pass and should keep passing once capping exists.
		let case = TestCase::new(indoc! {"
			mod inner {
				pub func helper() -> i32 { 1 }
				pub use helper as public_helper;
			}
			use inner::public_helper;
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		case.expect_direct_decl(root, Tier::Value, "public_helper");
	}

	#[test]
	fn reexport_cannot_escalate_a_private_items_visibility() {
		// Two independent problems, two diagnostics: `inner`'s own `pub
		// use` of a private item is reported where it's declared (E0364-
		// style), and root's plain `use` of the resulting (still capped
		// private) `public_secret` is *itself* a reference site with
		// everything needed to check accessibility, so it's reported
		// there too rather than silently deferred. Having reported both,
		// each recovers as `Accessible` rather than cascading further.
		let case = TestCase::new(indoc! {"
			mod inner {
				func secret() -> i32 { 1 }
				pub use secret as public_secret;
			}
			use inner::public_secret;
		"});

		case.diagnostics().assert_codes(&[
			DiagnosticCode::PrivateReexport,
			DiagnosticCode::PrivateItem,
		]);

		let root = case.root_namespace();
		case.expect_direct_decl(root, Tier::Value, "public_secret");
	}

	#[test]
	fn pub_import_block_is_visible_and_private_import_block_is_not() {
		let case = TestCase::new(indoc! {r#"
			mod inner {
				pub import "env" as exposed {
					func ping();
				}
				import "env" as hidden {
					func secret();
				}
				pub use hidden::*;
			}
			use inner::exposed::ping;
			use inner::secret;
			use inner::hidden::secret as leak;
		"#});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::PrivateItem]);

		let root = case.root_namespace();
		case.expect_direct_decl(root, Tier::Value, "ping");
		case.expect_direct_decl(root, Tier::Value, "secret");
	}

	#[test]
	fn path_prefix_forward_reference_still_resolves() {
		// `alias` is a `use`-created module alias, not a direct `mod` —
		// unlike a direct declaration (already in place before any `use`
		// resolves, from Phase 1a), an alias only exists once its own
		// `use` item resolves. A path prefix depending on it must force
		// that resolution the same way a leaf name would, regardless of
		// which one appears first in the file.
		let case = TestCase::new(indoc! {"
			use alias::helper;
			use real as alias;
			mod real {
				pub func helper() -> i32 { 1 }
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		case.expect_direct_decl(root, Tier::Value, "helper");
	}

	#[test]
	fn repeated_unresolved_path_prefix_reports_independently() {
		// Unlike a leaf name, `nonexistent` here is never itself the
		// install target of any `use` item — `foo` and `bar` are — so
		// there's no shared binding slot for one to have already
		// diagnosed on the other's behalf. Each is an independent guess
		// at an unclaimed name, and rustc reports both; there's nothing
		// to propagate.
		let case = TestCase::new(indoc! {"
			use nonexistent::foo;
			use nonexistent::bar;
		"});

		case.diagnostics().assert_codes(&[
			DiagnosticCode::UnresolvedImport,
			DiagnosticCode::UnresolvedImport,
		]);
	}

	#[test]
	fn plain_glob_records_a_fallback_edge_to_its_target() {
		let case = TestCase::new(indoc! {"
			mod math {
				pub func add() -> i32 { 1 }
			}
			use math::*;
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let math = case.child_namespace(root, "math");
		assert_eq!(case.glob_targets(root), vec![math]);
		// A plain glob never installs a binding — only the fallback edge.
		assert!(case.direct_binding(root, Tier::Value, "add").is_none());
	}

	#[test]
	fn mutually_private_globs_are_not_a_cycle() {
		// Neither `use` is `pub`, so consulting one module's glob target
		// never chases that target's *own* globs — each edge is a leaf.
		// This is the case that would need real fixed-point iteration in
		// a Rust-style resolver; here it's just two independent, harmless
		// facts.
		let case = TestCase::new(indoc! {"
			mod a {
				use package::b::*;
			}

			mod b {
				use package::a::*;
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let a = case.child_namespace(root, "a");
		let b = case.child_namespace(root, "b");
		assert_eq!(case.glob_targets(a), vec![b]);
		assert_eq!(case.glob_targets(b), vec![a]);
	}

	#[test]
	fn self_targeting_pub_glob_reports_cyclic_import() {
		let case = TestCase::new(indoc! {"
			pub use package::*;
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicImport]);
	}

	#[test]
	fn acyclic_pub_glob_chain_resolves_without_diagnostics() {
		// `c -> b -> a`, a DAG rather than a cycle — resolving `a`'s
		// re-export surface (empty, no further `pub` globs of its own)
		// must not be mistaken for a cycle just because it's reached
		// twice, once via `b` and once via `c`'s recursion into `b`.
		let case = TestCase::new(indoc! {"
			mod a {
				pub func helper() -> i32 { 1 }
			}
			mod b {
				pub use package::a::*;
			}
			mod c {
				pub use package::b::*;
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let a = case.child_namespace(root, "a");
		let b = case.child_namespace(root, "b");
		let c = case.child_namespace(root, "c");
		assert_eq!(case.glob_targets(b), vec![a]);
		assert_eq!(case.glob_targets(c), vec![b]);
	}

	#[test]
	fn named_use_reaches_through_a_pub_glob_reexport() {
		// `b` doesn't define `helper` itself — it only sees it via its own
		// `pub use a::*;` — so `use b::helper;` has to fall through
		// `lookup`'s indirect half to find it at all.
		let case = TestCase::new(indoc! {"
			mod a {
				pub func helper() -> i32 { 1 }
			}
			mod b {
				pub use package::a::*;
			}
			use b::helper;
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let a = case.child_namespace(root, "a");
		let original = case.expect_direct_decl(a, Tier::Value, "helper");
		let reexported = case.expect_direct_decl(root, Tier::Value, "helper");
		assert_eq!(reexported, original);
	}

	#[test]
	fn named_use_reaches_through_a_glob_written_after_it() {
		let case = TestCase::new(indoc! {"
			use b::helper;
			mod b {
				pub use package::a::*;
			}
			mod a {
				pub func helper() -> i32 { 1 }
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let a = case.child_namespace(root, "a");
		assert_eq!(
			case.expect_direct_decl(root, Tier::Value, "helper"),
			case.expect_direct_decl(a, Tier::Value, "helper"),
		);
	}

	#[test]
	fn use_path_continues_through_a_glob_written_after_it() {
		let case = TestCase::new(indoc! {"
			use b::inner::helper;
			mod b {
				pub use package::a::*;
			}
			mod a {
				pub mod inner {
					pub func helper() -> i32 { 1 }
				}
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let inner =
			case.child_namespace(case.child_namespace(root, "a"), "inner");
		assert_eq!(
			case.expect_direct_decl(root, Tier::Value, "helper"),
			case.expect_direct_decl(inner, Tier::Value, "helper"),
		);
	}

	#[test]
	fn a_glob_whose_path_starts_in_its_own_scope_resolves() {
		// Resolving the glob's path looks in `a`, which settles `a`'s
		// globs: the glob itself, which is left to finish.
		let case = TestCase::new(indoc! {"
			use a::helper;
			mod a {
				pub use self::inner::*;
				pub mod inner {
					pub func helper() -> i32 { 1 }
				}
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let a = case.child_namespace(root, "a");
		let inner = case.child_namespace(a, "inner");
		assert_eq!(case.glob_targets(a), [inner]);
		assert_eq!(
			case.expect_direct_decl(root, Tier::Value, "helper"),
			case.expect_direct_decl(inner, Tier::Value, "helper"),
		);
	}

	#[test]
	fn an_ambiguous_use_is_recovered_as_an_error() {
		// Only the value tier is ambiguous: a constant is a value, a
		// function both a value and a type.
		let case = TestCase::new(indoc! {"
			mod a {
				pub func pick() -> i32 { 1 }
			}
			mod b {
				pub const pick: i32 = 2;
			}
			mod hub {
				pub use package::a::*;
				pub use package::b::*;
			}
			use hub::pick;
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AmbiguousIdentifier]);

		let root = case.root_namespace();
		let value = case.direct_binding(root, Tier::Value, "pick").unwrap();
		assert!(matches!(value.target, BindingTarget::Error));
		let a = case.child_namespace(root, "a");
		assert_eq!(
			case.expect_direct_decl(root, Tier::Type, "pick"),
			case.expect_direct_decl(a, Tier::Type, "pick"),
		);
	}

	#[test]
	fn private_glob_reexport_does_not_leak_to_named_use() {
		// Same shape as above, but `b`'s glob isn't `pub` — so `b` can use
		// `helper` in its own body, but nothing outside `b` can reach it
		// through `b`, named or otherwise.
		let case = TestCase::new(indoc! {"
			mod a {
				pub func helper() -> i32 { 1 }
			}
			mod b {
				use package::a::*;
			}
			use b::helper;
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnresolvedImport]);
	}

	#[test]
	fn two_pub_globs_disagreeing_on_a_name_report_ambiguous_reexport() {
		let case = TestCase::new(indoc! {"
			mod a {
				pub func pick() -> i32 { 1 }
			}
			mod b {
				pub func pick() -> i32 { 2 }
			}
			mod hub {
				pub use package::a::*;
				pub use package::b::*;
			}
			use hub::pick;
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AmbiguousIdentifier]);
	}

	#[test]
	fn ambiguous_reexport_names_each_candidates_decl_kind() {
		// A function and a constant, not two functions, so the "function"
		// vs "constant" wording is actually exercised.
		let case = TestCase::new(indoc! {"
			mod a {
				pub func pick() -> i32 { 1 }
			}
			mod b {
				pub const pick: i32 = 2;
			}
			mod hub {
				pub use package::a::*;
				pub use package::b::*;
			}
			use hub::pick;
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AmbiguousIdentifier]);
		case.diagnostics().assert_error_with(
			DiagnosticCode::AmbiguousIdentifier,
			|diagnostic| {
				let secondary: Vec<_> = diagnostic
					.labels
					.iter()
					.filter(|label| {
						label.style
							== codespan_reporting::diagnostic::LabelStyle::Secondary
					})
					.map(|label| label.message.as_str())
					.collect();
				assert_eq!(
					secondary,
					vec![
						"could refer to the function imported here",
						"could also refer to the constant imported here",
					]
				);
			},
		);
	}

	#[test]
	fn diamond_reexport_through_two_pub_globs_is_not_ambiguous() {
		// `b` and `c` both re-export everything from `a`, and `d` globs
		// both `b` and `c` — the same `a::helper` is reached twice, once
		// via each edge. That's a diamond, not a conflict: both edges name
		// the exact same `ItemLoc`, so it must collapse into one candidate
		// rather than reading as two re-exports disagreeing on the name.
		let case = TestCase::new(indoc! {"
			mod a {
				pub func helper() -> i32 { 1 }
			}
			mod b {
				pub use package::a::*;
			}
			mod c {
				pub use package::a::*;
			}
			mod d {
				pub use package::b::*;
				pub use package::c::*;
			}
			use d::helper;
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let a = case.child_namespace(root, "a");
		let original = case.expect_direct_decl(a, Tier::Value, "helper");
		let imported = case.expect_direct_decl(root, Tier::Value, "helper");
		assert_eq!(imported, original);
	}

	#[test]
	fn broken_glob_edge_does_not_make_a_real_candidate_ambiguous() {
		// `broken` re-exports a name that doesn't exist under the alias
		// `helper`, which installs its own `Error`-recovery placeholder
		// under that key. `d` globs both `a` (the real `helper`) and
		// `broken` (the placeholder) — the placeholder must not read as a
		// second, competing candidate: that would both misreport a
		// perfectly fine `helper` as ambiguous and re-diagnose a problem
		// `broken`'s own `use` already reported.
		let case = TestCase::new(indoc! {"
			mod a {
				pub func helper() -> i32 { 1 }
			}
			mod broken {
				pub use package::a::nonexistent_fn as helper;
			}
			mod d {
				pub use package::a::*;
				pub use package::broken::*;
			}
			use d::helper;
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnresolvedImport]);
	}

	#[test]
	fn all_glob_edges_broken_does_not_cascade() {
		// Unlike `broken_glob_edge_does_not_make_a_real_candidate_ambiguous`,
		// `hub` here has no real candidate at all — every edge it walks is
		// broken, so `Candidates::Error` has to survive all the way to
		// `finish` as the final result (`Found(Error, _)`, not `NotFound`).
		// If it didn't, `use hub::helper;` would fall through to a second,
		// redundant "unresolved import" diagnostic on top of the one
		// `broken`'s own `use` already reported.
		let case = TestCase::new(indoc! {"
			mod a {
				pub func something_else() -> i32 { 1 }
			}
			mod broken {
				pub use package::a::nonexistent_fn as helper;
			}
			mod hub {
				pub use package::broken::*;
			}
			use hub::helper;
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnresolvedImport]);
	}

	#[test]
	fn private_candidate_does_not_participate_in_ambiguity() {
		// `a::pick` is public, `b::pick` is private — `hub` re-exports both
		// under the same name. Only `a::pick` is a real option for an
		// accessor outside `b`'s own subtree, so this must resolve cleanly
		// to it rather than reporting a spurious ambiguity between a real
		// choice and one that was never actually reachable.
		let case = TestCase::new(indoc! {"
			mod a {
				pub func pick() -> i32 { 1 }
			}
			mod b {
				func pick() -> i32 { 2 }
			}
			mod hub {
				pub use package::a::*;
				pub use package::b::*;
			}
			use hub::pick;
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let a = case.child_namespace(root, "a");
		let a_pick = case.expect_direct_decl(a, Tier::Value, "pick");
		let resolved = case.expect_direct_decl(root, Tier::Value, "pick");
		assert_eq!(resolved, a_pick);
	}

	#[test]
	fn private_candidate_does_not_participate_in_ambiguity_regardless_of_glob_order()
	 {
		// Same shape as above with the two globs declared in the opposite
		// order — the outcome must not depend on which glob happened to be
		// written (and therefore walked) first. This ordering specifically
		// exercises the case where the unreachable `b::pick` is the first
		// real candidate seen (so it's provisionally kept, deferred, as
		// the sole candidate) and the later, reachable `a::pick` has to
		// *replace* it outright rather than merge into an ambiguity — as
		// opposed to the other test's ordering, where the reachable one
		// arrives first and the unreachable one is simply turned away.
		let case = TestCase::new(indoc! {"
			mod a {
				pub func pick() -> i32 { 1 }
			}
			mod b {
				func pick() -> i32 { 2 }
			}
			mod hub {
				pub use package::b::*;
				pub use package::a::*;
			}
			use hub::pick;
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let a = case.child_namespace(root, "a");
		let a_pick = case.expect_direct_decl(a, Tier::Value, "pick");
		let resolved = case.expect_direct_decl(root, Tier::Value, "pick");
		assert_eq!(resolved, a_pick);
	}

	#[test]
	fn local_definition_silently_wins_over_a_colliding_pub_glob() {
		// The exact shape from the design discussion: a local `X` must
		// never even trigger a duplicate-definition check against
		// something a glob happens to also offer under the same name.
		let case = TestCase::new(indoc! {"
			mod a {
				pub const X: i32 = 0;
			}
			pub use a::*;
			const X: i32 = 1;
			use X as selected;
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let local = case.expect_direct_decl(root, Tier::Value, "X");
		assert_eq!(local.namespace, root);
		let selected = case.expect_direct_decl(root, Tier::Value, "selected");
		assert_eq!(selected, local);
	}

	#[test]
	fn glob_of_unresolved_path_reports_unresolved_import() {
		// A glob's own path is resolved eagerly, same as a named import's —
		// only *ambiguity between candidates* is on-demand, not the path
		// itself. `math` exists but `inner` doesn't, so this must report
		// exactly like the named-import equivalent
		// (`unresolved_leaf_reports_unresolved_import`) does.
		let case = TestCase::new(indoc! {"
			mod math {
				pub func helper() -> i32 { 1 }
			}

			use math::inner::*;
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnresolvedImport]);
		case.diagnostics().assert_error_with(
			DiagnosticCode::UnresolvedImport,
			|diagnostic| {
				assert_eq!(
					diagnostic.message,
					"unresolved import `math::inner`"
				);
				assert!(
					diagnostic
						.labels
						.iter()
						.any(|label| label.message == "no `inner` in `math`"),
					"{:#?}",
					diagnostic.labels
				);
			},
		);
	}

	#[test]
	fn glob_of_non_module_path_reports_not_a_namespace() {
		// Mirrors `non_module_path_prefix_reports_not_a_namespace`, but for
		// a glob's own path rather than a named leaf's prefix.
		let case = TestCase::new(indoc! {"
			struct Helper( x: i32 );

			use Helper::*;
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CannotUseAsNamespace]);
		case.diagnostics().assert_error_with(
			DiagnosticCode::CannotUseAsNamespace,
			|diagnostic| {
				assert_eq!(
					diagnostic.message,
					"cannot use struct `Helper` as a namespace"
				)
			},
		);
	}

	#[test]
	fn named_use_silently_wins_over_a_colliding_pub_glob() {
		// Mirrors `local_definition_silently_wins_over_a_colliding_pub_glob`,
		// but the shadowing declaration is itself a `use` rather than a
		// direct definition. A named `use` and a direct item both install a
		// *direct* binding via `insert_binding`, and `lookup` only ever
		// falls back to a glob's fallback edge when no direct binding
		// exists — so this should resolve to `b::pick` without a
		// duplicate-definition or ambiguity diagnostic, the same way the
		// direct-definition case does.
		let case = TestCase::new(indoc! {"
			mod a {
				pub func pick() -> i32 { 1 }
			}
			mod b {
				pub func pick() -> i32 { 2 }
			}
			pub use a::*;
			use b::pick;
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let b = case.child_namespace(root, "b");
		let b_pick = case.expect_direct_decl(b, Tier::Value, "pick");
		let resolved = case.expect_direct_decl(root, Tier::Value, "pick");
		assert_eq!(resolved, b_pick);
	}

	#[test]
	fn unreferenced_ambiguous_glob_names_report_nothing() {
		// Same shape as `two_pub_globs_disagreeing_on_a_name_report_ambiguous_reexport`,
		// but nothing ever consults `hub::pick` — no `use hub::pick;`, no
		// other reference. Ambiguity between glob candidates is only ever
		// computed on demand (inside `resolve_member_decl`/
		// `binding_to_import_scope`, both driven by an actual lookup), so
		// two globs merely *disagreeing* on a name, unreferenced, must
		// produce no diagnostic at all — matching rustc, where an ambiguous
		// glob import (E0659) is only ever reported at a use site.
		let case = TestCase::new(indoc! {"
			mod a {
				pub func pick() -> i32 { 1 }
			}
			mod b {
				pub func pick() -> i32 { 2 }
			}
			mod hub {
				pub use package::a::*;
				pub use package::b::*;
			}
		"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn three_way_mutual_pub_globs_report_cyclic_import() {
		// Cycle detection is generic per-item `Resolving` state, not
		// pairwise special-cased — worth checking it still finds exactly
		// one cycle, not three (one per participant), once the loop has
		// three hops instead of two.
		let case = TestCase::new(indoc! {"
			mod a {
				pub use package::b::*;
			}
			mod b {
				pub use package::c::*;
			}
			mod c {
				pub use package::a::*;
			}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicImport]);
	}

	#[test]
	fn use_group_with_glob_branch_binds_every_name() {
		// `scan_use_tree`'s `Group` arm recurses into `Name`, `Path`,
		// `Group` and `Glob` branches alike — this exercises a glob branch
		// sitting alongside a named one in the same group.
		let case = TestCase::new(indoc! {"
			mod a {
				pub mod b {
					pub func helper() -> i32 { 1 }
				}
				pub func c() -> i32 { 2 }
			}
			use a::{b::*, c};
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		case.expect_direct_decl(root, Tier::Value, "c");

		let a = case.child_namespace(root, "a");
		let b = case.child_namespace(a, "b");
		assert_eq!(
			case.glob_targets(root),
			vec![b],
			"the glob branch of the group should record its own fallback edge"
		);
	}

	#[test]
	fn nested_self_targeting_pub_glob_reports_cyclic_import() {
		// Extends `self_targeting_pub_glob_reports_cyclic_import` (root
		// only) to a non-root namespace, checking that `self` resolves to
		// the enclosing namespace itself in the general case, not just at
		// the package root.
		let case = TestCase::new(indoc! {"
			mod inner {
				pub use self::*;
			}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicImport]);
	}

	#[test]
	fn self_targeting_private_glob_reports_cyclic_import() {
		// The private counterpart of `self_targeting_pub_glob_reports_cyclic_import`.
		// A self-glob is always a genuine cycle regardless of visibility —
		// `contains(inner, inner)` trivially holds, so *any*
		// accessor already inside `inner` (including `inner` itself) can
		// walk this edge forever. This used to overflow the stack instead
		// of reaching this diagnostic, since nothing stopped the
		// self-referential edge from ever being recorded.
		let case = TestCase::new(indoc! {"
			mod inner {
				use self::*;
				use undefined_name;
			}
		"});

		case.diagnostics().assert_codes(&[
			DiagnosticCode::CyclicImport,
			DiagnosticCode::UnresolvedImport,
		]);
	}

	#[test]
	fn mutually_pub_globs_do_not_overflow_when_actually_looked_up() {
		// `mutually_pub_globs_report_cyclic_import` only checks that the
		// cycle itself is diagnosed; it never exercises a lookup that would
		// actually walk `glob_imports` through the pair. Doing so used to
		// overflow the stack, because the old pub-only cycle chase reported
		// a diagnostic without ever stopping the cyclic edge from being
		// recorded — `indirect_lookup` had nothing stopping it from walking
		// straight back and forth between `a` and `b` forever.
		let case = TestCase::new(indoc! {"
			mod a {
				pub use package::b::*;
			}
			mod b {
				pub use package::a::*;
			}
			use a::whatever;
		"});

		case.diagnostics().assert_codes(&[
			DiagnosticCode::CyclicImport,
			DiagnosticCode::UnresolvedImport,
		]);
	}

	#[test]
	fn nested_mutual_private_globs_report_cyclic_import() {
		// Both private edges are visible from `inner`, so reject the cycle
		// before recursive lookup can enter it.
		let case = TestCase::new(indoc! {"
			mod a {
				use package::a::inner::*;
				mod inner {
					use super::*;
					use undefined_name;
				}
			}
		"});

		case.diagnostics().assert_codes(&[
			DiagnosticCode::CyclicImport,
			DiagnosticCode::UnresolvedImport,
		]);
	}

	#[test]
	fn sibling_private_globs_still_resolve_a_name_without_overflow() {
		// Extends `mutually_private_globs_are_not_a_cycle` with an actual
		// lookup through the pair (a plain, still-legal case per the
		// language design: sibling private glob cycles are never walkable
		// by any single accessor, so they're deliberately left standing).
		let case = TestCase::new(indoc! {"
			mod a {
				use package::b::*;
				pub func only_in_a() -> i32 { 1 }
			}
			mod b {
				use package::a::*;
				use only_in_a as selected;
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let a = case.child_namespace(root, "a");
		let b = case.child_namespace(root, "b");
		let original = case.expect_direct_decl(a, Tier::Value, "only_in_a");
		let selected = case.expect_direct_decl(b, Tier::Value, "selected");
		assert_eq!(selected, original);
	}

	#[test]
	fn cyclic_named_reexports_report_the_full_loop() {
		// Aliased in both directions — the label shows each frame's
		// *source* path (`super::b::y`, `super::a::x`), not the local
		// name it's renamed to on arrival, since the source is what
		// actually explains the dependency between the two hops.
		let case = TestCase::new(indoc! {"
			mod a {
				pub use super::b::y as x;
			}
			mod b {
				pub use super::a::x as y;
			}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicImport]);
		case.diagnostics().assert_error_with(
			DiagnosticCode::CyclicImport,
			|diagnostic| {
				assert!(
					diagnostic.notes.iter().any(|note| note
						== "cycle: `super::b::y` -> `super::a::x` -> `super::b::y`"),
					"expected the full chain in a note, got: {:?}",
					diagnostic.notes
				);
				// One primary label for the item whose re-entrant lookup
				// closed the loop, plus one secondary label per other
				// item in it.
				assert_eq!(
					diagnostic.labels.len(),
					2,
					"expected one label per item in the two-item cycle"
				);
			},
		);
	}

	#[test]
	fn cyclic_glob_reexports_report_the_full_loop() {
		// Direct two-node case. Same shape as a named cycle's diagnostic —
		// one primary label plus one secondary per remaining hop, and a
		// `cycle: ...` note — but with glob-specific wording ("cyclic glob
		// import", "this glob import depends on itself").
		let case = TestCase::new(indoc! {"
			mod a {
				pub use package::b::*;
			}
			mod b {
				pub use package::a::*;
			}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicImport]);
		case.diagnostics().assert_error_with(
			DiagnosticCode::CyclicImport,
			|diagnostic| {
				assert_eq!(diagnostic.message, "cyclic glob import");

				let primary = diagnostic
					.labels
					.iter()
					.find(|label| {
						label.style
							== codespan_reporting::diagnostic::LabelStyle::Primary
					})
					.expect("expected a primary label");
				assert_eq!(
					primary.message,
					"this glob import depends on itself"
				);

				let secondary: Vec<_> = diagnostic
					.labels
					.iter()
					.filter(|label| {
						label.style
							== codespan_reporting::diagnostic::LabelStyle::Secondary
					})
					.map(|label| label.message.as_str())
					.collect();
				assert_eq!(secondary, vec!["through here"]);

				assert!(
					diagnostic.notes.iter().any(|note| note
						== "cycle: `package::b::*` -> `package::a::*` -> `package::b::*`"),
					"expected the full chain in a note, got: {:?}",
					diagnostic.notes
				);
			},
		);
	}

	#[test]
	fn three_way_cyclic_glob_reexports_report_every_hop() {
		// Extends the direct two-node case to three hops — matches the
		// exact shape requested for the diagnostic: primary label on the
		// glob where the cycle starts/closes, the remaining imports as
		// secondary labels in traversal order, and the starting glob's own
		// target path repeated at the end of the `cycle: ...` note.
		let case = TestCase::new(indoc! {"
			mod a {
				pub use package::b::*;
			}
			mod b {
				pub use package::c::*;
			}
			mod c {
				pub use package::a::*;
			}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicImport]);
		case.diagnostics().assert_error_with(
			DiagnosticCode::CyclicImport,
			|diagnostic| {
				assert_eq!(diagnostic.message, "cyclic glob import");

				let primary = diagnostic
					.labels
					.iter()
					.find(|label| {
						label.style
							== codespan_reporting::diagnostic::LabelStyle::Primary
					})
					.expect("expected a primary label");
				assert_eq!(
					primary.message,
					"this glob import depends on itself"
				);

				let secondary: Vec<_> = diagnostic
					.labels
					.iter()
					.filter(|label| {
						label.style
							== codespan_reporting::diagnostic::LabelStyle::Secondary
					})
					.map(|label| label.message.as_str())
					.collect();
				assert_eq!(secondary, vec!["through here", "through here"]);

				assert!(
					diagnostic.notes.iter().any(|note| {
						note == "cycle: `package::b::*` -> `package::c::*` -> \
						         `package::a::*` -> `package::b::*`"
					}),
					"expected the full chain in a note, got: {:?}",
					diagnostic.notes
				);
			},
		);
	}
}
