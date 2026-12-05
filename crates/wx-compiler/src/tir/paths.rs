//! Namespace-graph path resolution: walks a `::`-separated sequence of name
//! segments to the `ItemLoc` the last one names. The reverse query,
//! [`Declarations::import_path`], finds the path a `use` in a scope can name
//! an item by, checked with the same lookups.
//!
//! Matches rustc: an unqualified name is looked up only in the namespace it
//! was written in (its own direct declarations, its own `use`/glob
//! imports), then the core prelude as a fallback — **never** by climbing to an
//! enclosing module. Import blocks follow the same rule: sibling declarations
//! are local, and enclosing names need a qualified path or an explicit `use`.
//! A struct declared at the package root is not visible,
//! unqualified, from inside a child `mod inner { }` any more than it would
//! be in Rust; reaching it needs `super::Outer`, exactly as it would there.
//! (The pre-rewrite builder's `lookup_scope_chain`, in
//! `tir/builder/modules.rs`, did climb ancestors — that turned out to be a
//! real divergence from Rust, not something to carry forward, confirmed by
//! literally compiling the equivalent Rust and getting E0425.)
//!
//! Every segment after the first is looked up in exactly the one namespace
//! the previous segment named — no prelude fallback there either, since a
//! qualified path's later segments are never "unqualified."
//!
//! Deliberately stops at the namespace graph's edge. Once a segment
//! resolves to a `DeclKind` that doesn't own a namespace of its own
//! (`Declarations::entered_by` returns `None`) — a struct, an enum variant, a
//! trait, ... — there's nowhere left to look up the next segment using this
//! module's own machinery: namespace bindings are the only kind it knows
//! about. Resolving `Type::member` needs the inherent/trait impl dispatch
//! tables or a bound instead (`members.rs`'s job). [`Self::walk_path`] is
//! the raw primitive: it never decides whether stopping early is fine,
//! just hands back whichever segment it actually reached and where.
//! [`Self::resolve_path`] is built on top of it for the common case — a
//! caller that never continues (a bound's own trait path, a `use` path, ...)
//! and wants stopping early to be `CannotUseAsNamespace`; a caller that
//! *can* continue past this module's own edge calls `walk_path` directly
//! and decides for itself.
//!
//! The raw resolver does not emit diagnostics. Rustc splits privacy-checking off
//! into a wholly separate later pass over already-resolved paths — I
//! compiled a private-module test case (`mod a { mod b { pub struct C; } }
//! func f() -> a::b::C`) and rustc reports the error against `b` — "module
//! `b` is private" — even though the terminal `C` is `pub`, which only
//! makes sense if resolution finds every segment's identity regardless of
//! visibility and something else decides afterward which hop was illegal.
//! `try_resolve_path` doesn't need a *separate* pass to get the same result,
//! though: it already fetches each hop's `Visibility` from
//! `Namespaces::lookup` regardless, so checking accessibility right
//! there costs nothing extra — `PathResolution::first_inaccessible` just
//! reads off what the one walk already computed, still with no diagnostics
//! pushed and no decision made about whether/how to report it, only
//! whether-and-where. (I also confirmed the same private item referenced
//! from two call sites gets two independent privacy diagnostics, and that
//! a privacy violation doesn't stop type-checking from also reporting its
//! own unrelated errors on the same expression — both only make sense if
//! privacy-checking is genuinely
//! decoupled from, and doesn't gate, resolution or anything downstream of
//! it.)

use codespan_reporting::diagnostic::Diagnostic;
use smallvec::SmallVec;
use string_interner::symbol::SymbolU32;

use crate::{
	ast::{self, Keyword, PathSegment, StringInterner},
	diagnostics::{DiagnosticCode, SourceSpan, TextSpan},
	vfs::{FileId, PackageId},
};

use super::decls::{
	BindingKey, BindingLookup, BindingTarget, DeclKind, Declarations, ItemLoc,
	ItemPath, Namespace, NotFoundReason, PackageChainIdx, PackageInstanceIdx,
	Scope, Tier,
};
use super::imports::{
	report_ambiguous_identifier, report_cannot_use_as_namespace,
	report_private_identifier,
};
use super::resolutions::{NameResolutions, Reference, Site};
use super::satisfaction::{TypeArgsNotAllowedOn, report_type_args_not_allowed};

/// The result of walking a whole path. `stopped_with` is the answer for
/// `segments[stopped_at]`:
/// - `Found` with `stopped_at == segments.len() - 1` — the path fully
///   resolved; `stopped_with`'s `BindingTarget` is the answer.
/// - `Found` with segments still remaining — `stopped_at`'s def isn't a
///   namespace, so there's nowhere to look up the rest with this module's
///   own machinery ("not a module", though there's no dedicated variant
///   for it: it falls out of `stopped_at`/`stopped_with` together, same as
///   rustc's `PartialRes` never needs a distinct case for it either).
/// - `NotFound` / `Ambiguous` — resolution stopped at `stopped_at` for that
///   reason.
///
/// `Found(BindingTarget::Error, _)` is an already-diagnosed error-recovery
/// placeholder; no separate "errored" case is needed since `BindingTarget`
/// already says so.
///
/// Both fields are private — [`PathResolver::walk_path`] is the intended
/// way to consume a resolution, turning this raw shape into the smaller,
/// already-diagnosed [`PathWalk`]. `try_resolve_path` itself reports
/// nothing (same reasoning as `Namespaces::try_insert_binding`); it only
/// records the segments it resolves in `NameResolutions`.
///
/// `stopped_at` is `u32`, not `usize` — a path realistically never has more
/// than a handful of segments, so matching every other arena/segment index
/// in this codebase (`index_newtype!`'s `u32` backing) halves its footprint.
#[cfg_attr(test, derive(Debug))]
struct PathResolution {
	stopped_at: u32,
	stopped_with: BindingLookup,
	/// `(segment index, its ItemLoc)` for the earliest segment whose binding
	/// wasn't visible to `accessor` — `None` together, never one without
	/// the other. Always a real `ItemLoc` when `Some`: an already-errored
	/// placeholder (`BindingTarget::Error`) is never checked for
	/// accessibility at all (see `try_resolve_path`), since there's nothing
	/// real there to flag privacy on top of an already-reported problem —
	/// which is what makes "a hop, but no ItemLoc" unrepresentable here
	/// rather than a case this type has to account for.
	first_inaccessible: Option<(u32, ItemLoc)>,
	/// `(segment index, its ItemLoc)` for the earliest namespace the path
	/// passed through that was written with generic arguments (`m<u8>::S`).
	/// A namespace has no generic parameters; the last segment's arguments
	/// are the caller's, since only it knows what they apply to.
	first_namespace_with_type_args: Option<(u32, ItemLoc)>,
}

/// [`PathResolver::walk_path`]'s result: the target reached, and which
/// segment it was reached at. Whether the whole path was consumed is a
/// plain comparison ([`Self::is_complete`]) rather than its own variant
/// (`Full`/`Partial`) — every caller needs `stopped_at` regardless, either
/// to know where to continue from, or (a caller that never continues) to
/// point its own diagnostic at the right segment.
#[derive(Clone, Copy)]
pub(super) struct PathWalk {
	pub(super) target: BindingTarget,
	pub(super) stopped_at: u32,
}

impl PathWalk {
	pub(super) fn is_complete(&self, segments: &[PathSegment]) -> bool {
		self.stopped_at as usize + 1 == segments.len()
	}
}

/// Namespace-graph path resolution, holding everything a walk reads and
/// writes, so a call only describes the path — see the module docs for
/// what this does and doesn't cover. Built for one call, so its borrows end
/// with it.
pub(super) struct PathResolver<'r> {
	diagnostics: &'r mut Vec<Diagnostic<FileId>>,
	resolutions: &'r mut NameResolutions,
	strings: &'r StringInterner,
	decls: &'r Declarations,
	/// Each file's tree, by its id, where a segment's type arguments are
	/// read when reporting them. A path built outside a tree (an export's
	/// name, a test's) has none, so it is resolved with no trees.
	asts: &'r [ast::AST],
}

impl<'r> PathResolver<'r> {
	pub(super) fn new(
		diagnostics: &'r mut Vec<Diagnostic<FileId>>,
		resolutions: &'r mut NameResolutions,
		strings: &'r StringInterner,
		decls: &'r Declarations,
		asts: &'r [ast::AST],
	) -> Self {
		Self {
			diagnostics,
			resolutions,
			strings,
			decls,
			asts,
		}
	}

	/// Resolves `segments`, starting from `accessor` — both the namespace
	/// the path is written in and the identity privacy is checked against,
	/// since those are always the same thing. `tier` applies to the *last*
	/// segment only: every earlier one is always looked up in the `Type`
	/// tier, since a module — the only thing a non-final segment can ever
	/// name — always lives there.
	///
	/// Private: [`Self::resolve_path`] is the surface other modules
	/// use — see [`PathResolution`]'s own doc comment for why.
	fn try_resolve_path(
		&mut self,
		file_id: FileId,
		accessor: Scope,
		segments: &[PathSegment],
		tier: Tier,
	) -> PathResolution {
		debug_assert!(
			!segments.is_empty(),
			"a path always has at least one segment"
		);

		let mut base = Namespace::from(accessor);
		// The binding that entered `base`, for a walk that stops at an enum.
		let mut entered_by = None;
		let mut first_inaccessible = None;
		let mut first_namespace_with_type_args = None;
		for (index, segment) in segments.iter().enumerate() {
			let is_last = index + 1 == segments.len();
			let seg_tier = if is_last { tier } else { Tier::Type };
			let key = BindingKey::new(seg_tier, segment.ident.inner);

			// The first segment is unqualified: its scope, then the core
			// prelude. Every later one is looked up only in `base`.
			let outcome = if index == 0 {
				self.decls.namespaces.lookup_unqualified(
					&self.decls.use_items,
					accessor,
					key,
				)
			} else {
				self.decls.namespaces.lookup(
					&self.decls.use_items,
					accessor,
					base,
					key,
				)
			};

			match &outcome {
				BindingLookup::Found {
					target,
					visibility,
					reachable,
					import,
					..
				} => {
					// `target.loc()` computed once and reused below —
					// also what makes an already-errored placeholder
					// (`None` here) never get checked for accessibility at
					// all, so `first_inaccessible` can never end up with a
					// hop that has no real `ItemLoc` behind it.
					let loc = target.loc();
					if let Some(loc) = loc {
						self.resolutions.record(
							Site::new(
								seg_tier,
								SourceSpan::new(file_id, segment.ident.span),
							),
							Reference::from_lookup(loc, *import),
						);
					}
					if first_inaccessible.is_none()
						&& let Some(loc) = loc
						&& !reachable
					{
						first_inaccessible = Some((index as u32, loc));
					}
					if is_last {
						return PathResolution {
							stopped_at: index as u32,
							stopped_with: outcome,
							first_inaccessible,
							first_namespace_with_type_args,
						};
					}
					let Some(loc) = loc else {
						// `BindingTarget::Error` mid-path — nothing left to
						// continue into.
						return PathResolution {
							stopped_at: index as u32,
							stopped_with: outcome,
							first_inaccessible,
							first_namespace_with_type_args,
						};
					};
					let Some(namespace) = self.decls.entered_by(loc) else {
						return PathResolution {
							stopped_at: index as u32,
							stopped_with: outcome,
							first_inaccessible,
							first_namespace_with_type_args,
						};
					};
					if first_namespace_with_type_args.is_none()
						&& !segment.type_args.is_empty()
					{
						first_namespace_with_type_args =
							Some((index as u32, loc));
					}
					base = namespace;
					entered_by =
						Some((*target, *visibility, *reachable, *import));
				}
				// An enum's table holds only its variants; a name it does not
				// bind may be a member of its impls, which is the caller's to
				// look up past the enum, as past any other type.
				BindingLookup::NotFound { .. }
					if let super::decls::NamespaceOwner::Enum(_) =
						self.decls.namespaces.owner(base)
						&& let Some((
							target,
							visibility,
							reachable,
							import,
						)) = entered_by =>
				{
					return PathResolution {
						stopped_at: index as u32 - 1,
						stopped_with: BindingLookup::Found {
							target,
							visibility,
							reachable,
							import,
							chain: PackageChainIdx::EMPTY,
						},
						first_inaccessible,
						first_namespace_with_type_args,
					};
				}
				BindingLookup::NotFound { .. }
				| BindingLookup::Ambiguous(_) => {
					return PathResolution {
						stopped_at: index as u32,
						stopped_with: outcome,
						first_inaccessible,
						first_namespace_with_type_args,
					};
				}
			}
		}
		unreachable!(
			"the loop above returns for every segment, including the last"
		)
	}

	/// Walks `segments`, diagnosing only what's *always* an error
	/// regardless of caller:
	/// - `NotFound` / `Ambiguous` — nothing real to hand back.
	/// - A hop before the last that resolved to something real but isn't
	///   visible to `accessor` — reported, but *not* turned into `Error`:
	///   matching rustc (verified empirically — a privacy violation doesn't
	///   stop type-checking from also reporting its own, unrelated errors on
	///   the same resolved item), the real target is still returned, so a
	///   caller building on top of it doesn't get a spurious cascade on top
	///   of the privacy diagnostic.
	///
	/// The last segment's own visibility is not reported here: an item not
	/// visible to `accessor`, whether named directly or through an import
	/// that could not make it so, comes back `BindingTarget::Inaccessible`,
	/// and the caller reports it, as only the caller knows what the item is
	/// used for ([`Self::resolve_definition`] is the plain report).
	///
	/// Stopping before the last segment is deliberately left undiagnosed —
	/// whether that's fine depends entirely on what the caller does next,
	/// which this method has no way to know. [`Self::resolve_path`] is the
	/// convenience for a caller that doesn't; a caller that can continue
	/// past this module's own edge (`members.rs`'s territory) calls this
	/// directly and decides for itself, using [`PathWalk::stopped_at`] to
	/// know where to pick up from.
	///
	/// Every segment that resolves to a definition is recorded in
	/// `resolutions`, including the one the walk stopped at.
	pub(super) fn walk_path(
		&mut self,
		file_id: FileId,
		accessor: Scope,
		segments: &[PathSegment],
		tier: Tier,
	) -> PathWalk {
		let resolution =
			self.try_resolve_path(file_id, accessor, segments, tier);
		let stopped_at = resolution.stopped_at;
		let is_last = stopped_at as usize + 1 == segments.len();
		// Every segment but the last is always looked up in the `Type`
		// tier (see `try_resolve_path`) — `tier` only applies once we've
		// actually reached the last one.
		let seg_tier = if is_last { tier } else { Tier::Type };
		let span = segments[stopped_at as usize].ident.span;

		if let Some((index, loc)) = resolution.first_namespace_with_type_args {
			let segment = &segments[index as usize];
			self.diagnostics.push(report_type_args_not_allowed(
				self.strings,
				self.decls,
				&self.asts[file_id.as_usize()],
				file_id,
				segment,
				TypeArgsNotAllowedOn::Declaration(
					self.decls.namespaces.kind(loc),
				),
			));
		}
		let target = match resolution.stopped_with {
			BindingLookup::Found { target, .. } => {
				match resolution.first_inaccessible {
					// The named item itself is not visible here: the caller, which
					// knows what it is used for, reports it.
					Some((bad, loc)) if is_last && bad == stopped_at => {
						BindingTarget::Inaccessible(loc)
					}
					Some((bad, loc)) => {
						self.diagnostics.push(report_private_identifier(
							&self.decls.namespaces,
							self.strings,
							segments[bad as usize].ident.inner,
							SourceSpan::new(
								file_id,
								segments[bad as usize].ident.span,
							),
							Some(loc),
						));
						target
					}
					None => target,
				}
			}
			BindingLookup::NotFound { reason } => {
				// No name is written (`a::` unfinished): the parser
				// reported it.
				if !segments[stopped_at as usize].is_missing() {
					let name = segments[stopped_at as usize].ident.inner;
					let diagnostic = report_not_found(
						self.strings,
						file_id,
						span,
						seg_tier,
						name,
					);
					let diagnostic = explain_not_found(
						self.decls,
						self.strings,
						accessor,
						name,
						seg_tier,
						reason,
						diagnostic,
					);
					self.diagnostics.push(diagnostic);
				}
				BindingTarget::Error
			}
			BindingLookup::Ambiguous(mut candidates) => {
				self.diagnostics.push(report_ambiguous_identifier(
					&self.decls.namespaces,
					self.strings,
					segments[stopped_at as usize].ident.inner,
					SourceSpan::new(file_id, span),
					&mut candidates,
				));
				BindingTarget::Error
			}
		};

		PathWalk { target, stopped_at }
	}

	/// The surface most callers want: resolves `segments` and requires the
	/// whole path to have been consumed, reporting `CannotUseAsNamespace`
	/// if [`Self::walk_path`] stopped early — built entirely out of that
	/// plus the one thing every non-continuing caller does with its second
	/// outcome, not a special path through it.
	pub(super) fn resolve_path(
		&mut self,
		file_id: FileId,
		accessor: Scope,
		segments: &[PathSegment],
		tier: Tier,
	) -> BindingTarget {
		let walk = self.walk_path(file_id, accessor, segments, tier);
		if walk.is_complete(segments) {
			return walk.target;
		}
		// `None` here means an already-errored placeholder
		// (`BindingTarget::Error`) mid-path — already diagnosed by
		// whoever caused that, nothing new to report.
		if let Some(loc) = walk.target.loc() {
			self.diagnostics.push(report_cannot_use_as_namespace(
				&self.decls.namespaces,
				self.strings,
				segments[walk.stopped_at as usize].ident.inner,
				SourceSpan::new(
					file_id,
					segments[walk.stopped_at as usize].ident.span,
				),
				loc,
			));
		}
		BindingTarget::Error
	}

	/// [`Self::resolve_path`] for a caller that only needs the definition and
	/// has nothing more specific to say about its privacy: an item not
	/// visible here is reported plainly and still answered, so nothing built
	/// on it reports again. `Err` when the path names nothing, already
	/// reported.
	pub(super) fn resolve_definition(
		&mut self,
		file_id: FileId,
		accessor: Scope,
		segments: &[PathSegment],
		tier: Tier,
	) -> Result<ItemLoc, ()> {
		let target = self.resolve_path(file_id, accessor, segments, tier);
		if let BindingTarget::Inaccessible(loc) = target {
			let segment = segments.last().unwrap();
			self.diagnostics.push(report_private_identifier(
				&self.decls.namespaces,
				self.strings,
				segment.ident.inner,
				SourceSpan::new(file_id, segment.ident.span),
				Some(loc),
			));
		}
		target.loc().ok_or(())
	}
}

/// How code written in a scope can name an item.
#[derive(Clone, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum ItemReach {
	/// Its own name already names it there: nothing to import.
	InScope,
	/// A `use` of this path brings it in ([`Declarations::use_path_text`]).
	Importable(ItemPath),
	/// No path this query builds names it there.
	Unreachable,
}

impl Declarations {
	/// How code written in `accessor` can name `item`, used as `tier` says.
	///
	/// The path is `item`'s declared path ([`Self::declared_path`]): from
	/// `package` for an item of `accessor`'s own package, from the prelude
	/// for an item of core. Each step is looked up as a path written in
	/// `accessor` would be, and must be visible there and name the
	/// declaration it stands for. An item of another package is
	/// `Unreachable`, as is one only a re-export would make visible.
	pub fn import_path(
		&self,
		accessor: Scope,
		item: ItemLoc,
		tier: Tier,
	) -> ItemReach {
		let name = BindingKey::new(tier, self.item(item).name.inner);
		if self
			.is_usable_binding_of(self.lookup_unqualified(accessor, name), item)
		{
			return ItemReach::InScope;
		}

		let path = self.declared_path(item);

		let mut base = if path.package == self.accessor_package(accessor) {
			let root = BindingKey::ty(Keyword::Package.symbol());
			let BindingLookup::Found { target, .. } =
				self.lookup_unqualified(accessor, root)
			else {
				unreachable!("every scope binds `package`")
			};
			target.loc().and_then(|loc| self.entered_by(loc))
		} else if path.package == self.namespaces.core_package() {
			None
		} else {
			return ItemReach::Unreachable;
		};

		for (index, &step) in path.steps.iter().enumerate() {
			let tier = if index + 1 == path.steps.len() {
				tier
			} else {
				Tier::Type
			};
			let key = BindingKey::new(tier, self.item(step).name.inner);
			let found = match base {
				None => self.lookup_unqualified(accessor, key),
				Some(base) => {
					self.namespaces.lookup(&self.use_items, accessor, base, key)
				}
			};
			if !self.is_usable_binding_of(found, step) {
				return ItemReach::Unreachable;
			}
			base = self.entered_by(step);
		}
		ItemReach::Importable(path)
	}

	fn lookup_unqualified(
		&self,
		accessor: Scope,
		key: BindingKey,
	) -> BindingLookup {
		self.namespaces
			.lookup_unqualified(&self.use_items, accessor, key)
	}

	/// `path`, which [`Self::import_path`] found for `accessor`, as a `use`
	/// written there spells it. Its package is named as `accessor` names it:
	/// `package` for its own (`package::shapes::Circle`), and not at all for
	/// core, whose root is the prelude (`ptr::RawPtr`).
	pub fn use_path_text(
		&self,
		accessor: Scope,
		path: &ItemPath,
		strings: &StringInterner,
	) -> String {
		let steps = self.path_text(path, strings);
		if path.package == self.accessor_package(accessor) {
			let package = strings.resolve(Keyword::Package.symbol()).unwrap();
			format!("{package}::{steps}")
		} else {
			steps
		}
	}

	fn accessor_package(&self, accessor: Scope) -> PackageId {
		self.namespaces.scope(accessor).package_id
	}

	/// Whether `found` binds `item` in a way its accessor can use.
	fn is_usable_binding_of(
		&self,
		found: BindingLookup,
		item: ItemLoc,
	) -> bool {
		matches!(
			found,
			BindingLookup::Found {
				target: BindingTarget::Accessible(loc),
				reachable: true,
				..
			} if loc == item
		)
	}
}

/// `diagnostic`, which says nothing visible binds `name` in `accessor` as
/// `tier` looks it up, with what `reason` explains: the private binding a
/// glob passed over, or where an item core binds privately can be imported
/// from.
pub(super) fn explain_not_found(
	decls: &Declarations,
	strings: &StringInterner,
	accessor: Scope,
	name: SymbolU32,
	tier: Tier,
	reason: NotFoundReason,
	diagnostic: Diagnostic<FileId>,
) -> Diagnostic<FileId> {
	let name = strings.resolve(name).unwrap();
	match reason {
		NotFoundReason::Unbound => diagnostic,
		NotFoundReason::SkippedByGlob(skipped) => {
			let namespaces = &decls.namespaces;
			let glob = namespaces.glob_span(&decls.use_items, skipped.glob);
			let noun = namespaces.kind(skipped.loc).noun();
			diagnostic.with_label(glob.secondary_label().with_message(format!(
				"{noun} `{name}` is private to the module this glob names, so \
				 it is not brought in"
			)))
		}
		NotFoundReason::PrivateInCoreRoot(item) => {
			let ItemReach::Importable(path) =
				decls.import_path(accessor, item, tier)
			else {
				return diagnostic;
			};
			let path = decls.use_path_text(accessor, &path, strings);
			diagnostic.with_note(format!(
				"`{name}` is not in the prelude; import it with `use {path};`"
			))
		}
	}
}

/// Explicit package instance sites crossed by `segments` when resolved from
/// `accessor`, outermost first. Callers only invoke this after a path walk has
/// landed in another package that declares package parameters, keeping normal
/// path resolution zero-overhead.
pub(super) fn collect_package_instances(
	decls: &Declarations,
	accessor: Scope,
	segments: &[PathSegment],
	final_tier: Tier,
) -> SmallVec<[PackageInstanceIdx; 4]> {
	let mut instances = SmallVec::new();
	let mut base = Namespace::from(accessor);
	for (index, segment) in segments.iter().enumerate() {
		let is_last = index + 1 == segments.len();
		let seg_tier = if is_last { final_tier } else { Tier::Type };
		let key = BindingKey::new(seg_tier, segment.ident.inner);
		let outcome = if index == 0 {
			decls
				.namespaces
				.lookup_unqualified(&decls.use_items, accessor, key)
		} else {
			decls
				.namespaces
				.lookup(&decls.use_items, accessor, base, key)
		};
		let BindingLookup::Found { target, chain, .. } = outcome else {
			break;
		};
		if chain != PackageChainIdx::EMPTY {
			instances.extend_from_slice(decls.namespaces.package_chain(chain));
		}
		if is_last {
			break;
		}
		let Some(loc) = target.loc() else {
			break;
		};
		let Some(namespace) = decls.entered_by(loc) else {
			break;
		};
		if let DeclKind::PackageInstance(id) = decls.namespaces.kind(loc)
			&& !decls.namespaces.package_instances()[usize::from(id)]
				.is_self_package()
		{
			instances.push(id);
		}
		base = namespace;
	}
	instances
}

/// One code regardless of tier — matches rustc, which reports both
/// "cannot find type `X`" and "cannot find value `X`" as the same E0425,
/// only the noun in the message differing.
fn report_not_found(
	strings: &StringInterner,
	file_id: FileId,
	span: TextSpan,
	tier: Tier,
	name: SymbolU32,
) -> Diagnostic<FileId> {
	let name = strings.resolve(name).unwrap();
	Diagnostic::error()
		.with_code(DiagnosticCode::UndeclaredIdentifier.code())
		.with_message(format!(
			"cannot find {} `{name}` in this scope",
			tier.noun()
		))
		.with_label(SourceSpan::new(file_id, span).primary_label())
}

#[cfg(test)]
mod tests {
	use std::collections::HashMap;

	use indoc::indoc;

	use super::*;
	use crate::diagnostics::TextOffset;
	use crate::testing::DiagnosticView;
	use crate::tir::decls::{DeclKind, Declarations};
	use crate::vfs;

	/// Small, path-resolution-only duplicate of `decls::tests::TestCase` —
	/// kept separate rather than shared across files so each test module
	/// stays self-contained, same as `imports.rs`'s own copy.
	struct TestCase {
		graph: vfs::CompilationUnit,
		strings: StringInterner,
		decls: Declarations,
		diagnostics: Vec<Diagnostic<FileId>>,
	}

	#[must_use]
	struct ResolutionResult<'a> {
		case: &'a TestCase,
		target: BindingTarget,
		diagnostics: Vec<Diagnostic<FileId>>,
	}

	impl ResolutionResult<'_> {
		fn target(&self) -> BindingTarget {
			self.target
		}

		fn diagnostics(&self) -> DiagnosticView<'_> {
			DiagnosticView::new(
				"resolution",
				&self.diagnostics,
				&self.case.graph.files,
			)
		}

		#[track_caller]
		fn expect_success(&self) -> ItemLoc {
			self.diagnostics().assert_none();
			let BindingTarget::Accessible(key) = self.target else {
				panic!(
					"expected an accessible definition, got {:?}",
					self.target
				);
			};
			key
		}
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
			drop(ast_nodes);

			Self {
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

		fn diagnostics(&self) -> DiagnosticView<'_> {
			DiagnosticView::new("prescan", &self.diagnostics, &self.graph.files)
		}

		fn root_namespace(&self) -> Scope {
			self.decls.namespaces.package_scope(self.decls.root_package)
		}

		/// Supply a source offset for diagnostic tests; synthetic queries use empty spans.
		fn segments(
			&mut self,
			path: &str,
			mut offset: Option<usize>,
		) -> Vec<PathSegment> {
			path.split("::")
				.map(|name| {
					let span = if let Some(start) = offset {
						offset = Some(start + name.len() + 2);
						TextSpan::from(
							start as u32..(start + name.len()) as u32,
						)
					} else {
						TextSpan::empty_at(TextOffset::ZERO)
					};
					PathSegment::new(crate::ast::Spanned {
						inner: self.strings.get_or_intern(name),
						span,
					})
				})
				.collect()
		}

		/// Inspects the raw outcome, including partial paths and inaccessible hops.
		fn try_resolve(
			&mut self,
			from: Scope,
			tier: Tier,
			path: &str,
		) -> PathResolution {
			let segments = self.segments(path, None);
			let file_id = self.decls.namespaces.file_id(from.into());
			PathResolver::new(
				&mut Vec::new(),
				&mut NameResolutions::default(),
				&self.strings,
				&self.decls,
				&self.graph.asts,
			)
			.try_resolve_path(file_id, from, &segments, tier)
		}

		/// Uses the complete-path API: stopping early produces an error target.
		fn resolve(
			&mut self,
			from: Scope,
			tier: Tier,
			path: &str,
		) -> ResolutionResult<'_> {
			let file_id = self.decls.namespaces.file_id(from.into());
			let segments = self.segments(path, None);
			self.resolve_segments(file_id, from, tier, &segments)
		}

		fn resolve_segments(
			&self,
			file_id: FileId,
			from: Scope,
			tier: Tier,
			segments: &[PathSegment],
		) -> ResolutionResult<'_> {
			let mut diagnostics = Vec::new();
			let mut resolutions = NameResolutions::default();
			let target = PathResolver::new(
				&mut diagnostics,
				&mut resolutions,
				&self.strings,
				&self.decls,
				&self.graph.asts,
			)
			.resolve_path(file_id, from, segments, tier);
			ResolutionResult {
				case: self,
				target,
				diagnostics,
			}
		}
	}

	#[test]
	fn a_private_binding_of_core_is_not_in_the_prelude() {
		let mut case = TestCase::new("");
		case.diagnostics().assert_none();
		let root = case.root_namespace();

		// Core imports `RawPtr` privately: outside core the name is not
		// there, and the error says where the item is public.
		let result = case.resolve(root, Tier::Type, "RawPtr");
		assert!(matches!(result.target(), BindingTarget::Error));
		let diagnostics = result.diagnostics();
		diagnostics.assert_codes(&[DiagnosticCode::UndeclaredIdentifier]);
		diagnostics.assert_error_with(
			DiagnosticCode::UndeclaredIdentifier,
			|diagnostic| {
				assert_eq!(
					diagnostic.message,
					"cannot find type `RawPtr` in this scope"
				);
				assert_eq!(
					diagnostic.notes,
					["`RawPtr` is not in the prelude; import it with \
					  `use ptr::RawPtr;`"]
				);
			},
		);

		// A private declaration of core's root has no public path to suggest.
		let result = case.resolve(root, Tier::Value, "ASCII_CASE_MASK");
		let diagnostics = result.diagnostics();
		diagnostics.assert_codes(&[DiagnosticCode::UndeclaredIdentifier]);
		diagnostics.assert_error_with(
			DiagnosticCode::UndeclaredIdentifier,
			|diagnostic| assert!(diagnostic.notes.is_empty()),
		);

		// Naming core's root explicitly still finds the private binding.
		let result = case.resolve(root, Tier::Type, "core::RawPtr");
		assert!(matches!(result.target(), BindingTarget::Inaccessible(_)));

		// Inside core, its root's private names are still in reach.
		let core = case
			.decls
			.namespaces
			.package_scope(case.decls.namespaces.core_package());
		let string = case.resolve(core, Tier::Type, "string").expect_success();
		let string = case
			.decls
			.namespaces
			.as_scope(case.decls.entered_by(string).unwrap())
			.unwrap();
		case.resolve(string, Tier::Value, "ASCII_CASE_MASK")
			.expect_success();
		case.resolve(string, Tier::Type, "RawPtr").expect_success();
	}

	impl TestCase {
		fn core_namespace(&self) -> Scope {
			self.decls
				.namespaces
				.package_scope(self.decls.namespaces.core_package())
		}

		fn module_scope(&mut self, from: Scope, path: &str) -> Scope {
			let loc = self.resolve(from, Tier::Type, path).expect_success();
			let namespace = self.decls.entered_by(loc).unwrap();
			self.decls.namespaces.as_scope(namespace).unwrap()
		}

		/// How `accessor` can name `item`, as a test reads it.
		fn reach(&self, accessor: Scope, item: ItemLoc, tier: Tier) -> String {
			match self.decls.import_path(accessor, item, tier) {
				ItemReach::InScope => "in scope".to_string(),
				ItemReach::Importable(path) => {
					self.decls.use_path_text(accessor, &path, &self.strings)
				}
				ItemReach::Unreachable => "unreachable".to_string(),
			}
		}
	}

	#[test]
	fn a_core_item_is_imported_from_the_prelude_or_already_in_scope() {
		let mut case = TestCase::new("");
		let (root, core) = (case.root_namespace(), case.core_namespace());
		let raw_ptr = case
			.resolve(core, Tier::Type, "ptr::RawPtr")
			.expect_success();
		assert_eq!(case.reach(root, raw_ptr, Tier::Type), "ptr::RawPtr");

		let option = case.resolve(core, Tier::Type, "Option").expect_success();
		assert_eq!(case.reach(root, option, Tier::Type), "in scope");
	}

	#[test]
	fn an_item_of_the_own_package_is_imported_from_its_root() {
		let mut case = TestCase::new(
			"mod shapes { pub mod round { pub struct Circle(); } }
			 mod user {}
			 struct Local();",
		);
		let root = case.root_namespace();
		let circle = case
			.resolve(root, Tier::Type, "shapes::round::Circle")
			.expect_success();
		let user = case.module_scope(root, "user");
		for accessor in [root, user] {
			assert_eq!(
				case.reach(accessor, circle, Tier::Type),
				"package::shapes::round::Circle"
			);
		}

		let local = case.resolve(root, Tier::Type, "Local").expect_success();
		assert_eq!(case.reach(root, local, Tier::Type), "in scope");
		assert_eq!(case.reach(user, local, Tier::Type), "package::Local");
	}

	#[test]
	fn a_path_through_a_private_or_hidden_module_is_unreachable() {
		let mut case = TestCase::new(
			"mod shapes { mod hidden { pub struct Square(); } }
			 mod ptr {}",
		);
		let (root, core) = (case.root_namespace(), case.core_namespace());
		let shapes = case.module_scope(root, "shapes");
		let square = case
			.resolve(shapes, Tier::Type, "hidden::Square")
			.expect_success();
		assert_eq!(case.reach(root, square, Tier::Type), "unreachable");

		// The program's own `ptr` hides core's from the prelude.
		let raw_ptr = case
			.resolve(core, Tier::Type, "ptr::RawPtr")
			.expect_success();
		assert_eq!(case.reach(root, raw_ptr, Tier::Type), "unreachable");
	}

	#[test]
	fn resolves_through_a_child_module() {
		let mut case = TestCase::new(indoc! {"
			mod inner {
				pub struct Widget( a: i32 );
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let key = case
			.resolve(root, Tier::Type, "inner::Widget")
			.expect_success();
		assert!(matches!(key.symbol_kind(&case.decls), DeclKind::Struct(_)));
	}

	#[test]
	fn resolves_through_a_glob_import() {
		let mut case = TestCase::new(indoc! {"
			mod inner {
				pub struct Widget( a: i32 );
			}
			use inner::*;
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let key = case.resolve(root, Tier::Type, "Widget").expect_success();
		let original = case
			.resolve(root, Tier::Type, "inner::Widget")
			.expect_success();
		assert_eq!(key, original);
	}

	/// Matches rustc (verified against a literal Rust equivalent, which
	/// fails with E0425 "cannot find type `Outer` in this scope"): a child
	/// module does not implicitly see its parent's declarations. Reaching
	/// `Outer` from `inner` needs `super::Outer` instead.
	#[test]
	fn a_child_module_does_not_see_its_parents_declarations() {
		let mut case = TestCase::new(indoc! {"
			struct Outer( a: i32 );
			mod inner {
				func use_it() -> i32 { 1 }
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let inner_key =
			case.resolve(root, Tier::Type, "inner").expect_success();
		let DeclKind::Module(inner) = inner_key.symbol_kind(&case.decls) else {
			panic!("expected a module");
		};
		let inner_namespace = case.decls.modules[usize::from(inner)].scope;

		let resolution = case.try_resolve(inner_namespace, Tier::Type, "Outer");
		assert_eq!(resolution.stopped_at, 0);
		assert!(matches!(
			resolution.stopped_with,
			BindingLookup::NotFound { .. }
		));
	}

	#[test]
	fn later_segments_do_not_climb_either() {
		let mut case = TestCase::new(indoc! {"
			struct Outer( a: i32 );
			mod inner {
				mod deeper { }
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let resolution =
			case.try_resolve(root, Tier::Type, "inner::deeper::Outer");
		assert_eq!(resolution.stopped_at, 2);
		assert!(matches!(
			resolution.stopped_with,
			BindingLookup::NotFound { .. }
		));
	}

	#[test]
	fn falls_back_to_the_core_prelude_for_the_first_segment_only() {
		let mut case = TestCase::new(indoc! {"
			mod inner {}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let key = case.resolve(root, Tier::Type, "i32").expect_success();
		assert!(matches!(
			key.symbol_kind(&case.decls),
			DeclKind::TypeAlias(_)
		));

		let resolution = case.try_resolve(root, Tier::Type, "inner::i32");
		assert_eq!(resolution.stopped_at, 1);
		assert!(matches!(
			resolution.stopped_with,
			BindingLookup::NotFound { .. }
		));
	}

	#[test]
	fn local_definition_takes_precedence_over_the_core_prelude() {
		let mut case = TestCase::new("struct i32();");
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let key = case.resolve(root, Tier::Type, "i32").expect_success();
		assert_eq!(key.namespace, root.into());
		assert!(matches!(key.symbol_kind(&case.decls), DeclKind::Struct(_)));
	}

	#[test]
	fn core_names_the_core_package_through_the_prelude() {
		let mut case = TestCase::new(indoc! {"
			type Root = core::i32;
			mod inner { type Nested = core::i32; }
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let key = case.resolve(root, Tier::Type, "core::i32").expect_success();
		let core = case
			.decls
			.namespaces
			.package_scope(case.decls.namespaces.core_package())
			.into();
		assert_eq!(key.namespace, core);
	}

	#[test]
	fn local_core_shadows_the_core_package() {
		let mut case = TestCase::new(indoc! {"
			type core = i32;
			mod inner {
			    mod core { pub struct S(); }
			    type Local = core::S;
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let key = case.resolve(root, Tier::Type, "core").expect_success();
		assert_eq!(key.namespace, root.into());
		assert!(matches!(
			key.symbol_kind(&case.decls),
			DeclKind::TypeAlias(_)
		));
	}

	#[test]
	fn a_package_instance_reaches_a_shadowed_core() {
		let mut case = TestCase::new(indoc! {"
			type core = i32;
			package \"core\" as kernel;
			type Primitive = kernel::i32;
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let key = case
			.resolve(root, Tier::Type, "kernel::i32")
			.expect_success();
		let core = case
			.decls
			.namespaces
			.package_scope(case.decls.namespaces.core_package())
			.into();
		assert_eq!(key.namespace, core);
	}

	#[test]
	fn only_reexported_intrinsics_are_in_the_prelude() {
		let mut case = TestCase::new(indoc! {"
			func f() -> i32 { core::intrinsics::i32_add(1, intrinsics::i32_sub(3, 2)) }
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let module = case
			.resolve(root, Tier::Type, "core::intrinsics")
			.expect_success();
		let DeclKind::Module(module) = module.symbol_kind(&case.decls) else {
			panic!("`core::intrinsics` is a module")
		};
		let intrinsics =
			Namespace::from(case.decls.modules[usize::from(module)].scope);
		for path in ["intrinsics::i32_add", "core::intrinsics::i32_add"] {
			let key = case.resolve(root, Tier::Value, path).expect_success();
			assert_eq!(key.namespace, intrinsics, "{path}");
		}
		let unqualified = case.try_resolve(root, Tier::Value, "i32_add");
		assert!(matches!(
			unqualified.stopped_with,
			BindingLookup::NotFound { .. }
		));
		let trap = case.resolve(root, Tier::Value, "trap").expect_success();
		assert_eq!(trap.namespace, intrinsics);
	}

	#[test]
	fn walk_path_returns_a_partial_target_while_resolve_path_requires_completion()
	 {
		let source = indoc! {"
			mod inner { pub struct Point(); }
			type Alias = inner::Point::member;
		"};
		let mut case = TestCase::new(source);
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let original = case
			.resolve(root, Tier::Type, "inner::Point")
			.expect_success();
		let file_id = case.decls.namespaces.file_id(root.into());
		let path = "inner::Point::member";
		let segments = case.segments(path, Some(source.find(path).unwrap()));
		let mut diagnostics = Vec::new();
		let mut resolutions = NameResolutions::default();
		let walk = PathResolver::new(
			&mut diagnostics,
			&mut resolutions,
			&case.strings,
			&case.decls,
			&case.graph.asts,
		)
		.walk_path(file_id, root, &segments, Tier::Type);

		DiagnosticView::new("walk", &diagnostics, &case.graph.files)
			.assert_none();
		assert_eq!(walk.stopped_at, 1);
		let BindingTarget::Accessible(key) = walk.target else {
			panic!("expected Point, got {:?}", walk.target);
		};
		assert_eq!(key, original);

		let result =
			case.resolve_segments(file_id, root, Tier::Type, &segments);
		assert!(matches!(result.target(), BindingTarget::Error));
		result
			.diagnostics()
			.assert_codes(&[DiagnosticCode::CannotUseAsNamespace]);
	}

	#[test]
	fn a_use_of_a_private_core_binding_says_where_it_is_public() {
		// A leaf, the first segment of a longer path, and a leaf in a child
		// module: each names `RawPtr` as core's root binds it, privately.
		// Each is in a scope of its own, as an unresolved `use` binds its name
		// to an error that keeps a later one from reporting it again.
		let case = TestCase::new(indoc! {"
			use RawPtr;
			mod prefix { use RawPtr::from_addr; }
			mod inner { use RawPtr; }
		"});
		let diagnostics = case.diagnostics();
		diagnostics.assert_codes(&[
			DiagnosticCode::UnresolvedImport,
			DiagnosticCode::UnresolvedImport,
			DiagnosticCode::UnresolvedImport,
		]);
		for diagnostic in diagnostics.all() {
			assert_eq!(
				diagnostic.notes,
				["`RawPtr` is not in the prelude; import it with \
				  `use ptr::RawPtr;`"],
				"{}",
				diagnostic.message
			);
		}
	}

	#[test]
	fn a_use_a_glob_skipped_says_what_the_glob_passed_over() {
		let case = TestCase::new(indoc! {"
			mod shapes { struct Hidden(); }
			mod user { use super::shapes::*; use Hidden; }
		"});
		let diagnostics = case.diagnostics();
		diagnostics.assert_codes(&[DiagnosticCode::UnresolvedImport]);
		diagnostics.assert_error_with(
			DiagnosticCode::UnresolvedImport,
			|diagnostic| {
				assert_eq!(
					diagnostic.labels[1].message,
					"struct `Hidden` is private to the module this glob \
					 names, so it is not brought in"
				);
			},
		);
	}

	#[test]
	fn errored_imports_do_not_cascade_at_terminal_or_intermediate_segments() {
		// The alias also collides with the prelude: an error placeholder must
		// suppress fallback as well as additional diagnostics.
		let mut case = TestCase::new("use missing as i32;");
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnresolvedImport]);

		let root = case.root_namespace();
		for path in ["i32", "i32::member"] {
			let result = case.resolve(root, Tier::Type, path);
			assert!(matches!(result.target(), BindingTarget::Error), "{path}");
			result.diagnostics().assert_none();
		}
	}

	#[test]
	fn not_found_when_nothing_binds_the_name() {
		let mut case = TestCase::new("");
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let resolution = case.try_resolve(root, Tier::Type, "DoesNotExist");
		assert_eq!(resolution.stopped_at, 0);
		assert!(matches!(
			resolution.stopped_with,
			BindingLookup::NotFound { .. }
		));
	}

	#[test]
	fn resolves_across_a_file_boundary() {
		let mut case = TestCase::new_workspace(
			vfs::AbsolutePath::new("/main.wx"),
			HashMap::from([
				(vfs::AbsolutePath::new("/main.wx"), "mod math;".to_string()),
				(
					vfs::AbsolutePath::new("/math.wx"),
					"pub func add() -> i32 { 1 }".to_string(),
				),
			]),
		);
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let key = case
			.resolve(root, Tier::Value, "math::add")
			.expect_success();
		assert!(matches!(
			key.symbol_kind(&case.decls),
			DeclKind::Function(_)
		));
	}

	#[test]
	fn value_tier_is_only_applied_to_the_last_segment() {
		let mut case = TestCase::new(indoc! {"
			mod inner {
				pub func helper() -> i32 { 1 }
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let key = case
			.resolve(root, Tier::Value, "inner::helper")
			.expect_success();
		assert!(matches!(
			key.symbol_kind(&case.decls),
			DeclKind::Function(_)
		));
	}

	/// Mirrors a real rustc case I compiled: `mod a { mod b { pub struct C;
	/// } }`, referenced as `a::b::C` from the crate root, reports the
	/// private-module hop (`b`) — not the terminal `C`, which is `pub`.
	#[test]
	fn first_inaccessible_blames_the_private_intermediate_module() {
		let mut case = TestCase::new(indoc! {"
			mod a {
				mod b {
					pub struct C( x: i32 );
				}
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let resolution = case.try_resolve(root, Tier::Type, "a::b::C");
		assert_eq!(resolution.stopped_at, 2);
		let BindingLookup::Found {
			target: BindingTarget::Accessible(target),
			..
		} = resolution.stopped_with
		else {
			panic!(
				"expected the terminal definition, got {:?}",
				resolution.stopped_with
			);
		};
		let (index, private_key) = resolution
			.first_inaccessible
			.expect("expected an inaccessible hop");
		assert_eq!(index, 1);
		let DeclKind::Module(module) = private_key.symbol_kind(&case.decls)
		else {
			panic!("expected the private module");
		};
		let name = case
			.decls
			.item(case.decls.modules[usize::from(module)].loc)
			.name;
		assert_eq!(case.strings.resolve(name.inner), Some("b"));
		let namespace = case.decls.modules[usize::from(module)].scope;
		let original =
			case.resolve(namespace, Tier::Type, "C").expect_success();
		assert_eq!(target, original);
	}

	#[test]
	fn first_inaccessible_is_none_when_everything_along_the_way_is_public() {
		let mut case = TestCase::new(indoc! {"
			pub mod a {
				pub mod b {
					pub struct C( x: i32 );
				}
			}
		"});
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let resolution = case.try_resolve(root, Tier::Type, "a::b::C");
		assert_eq!(resolution.first_inaccessible, None);
		assert_eq!(resolution.stopped_at, 2);
		let BindingLookup::Found {
			target: BindingTarget::Accessible(key),
			..
		} = resolution.stopped_with
		else {
			panic!(
				"expected the terminal definition, got {:?}",
				resolution.stopped_with
			);
		};
		let DeclKind::Struct(index) = key.symbol_kind(&case.decls) else {
			panic!("expected struct C");
		};
		assert_eq!(
			case.strings.resolve(case.decls.name(index).inner),
			Some("C")
		);
	}

	#[test]
	fn resolve_path_reports_not_found_with_the_right_tier_and_name() {
		let source = "func main() { DoesNotExist; }";
		let mut case = TestCase::new(source);
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let file_id = case.decls.namespaces.file_id(root.into());
		let path_start = source.rfind("DoesNotExist").unwrap();
		let segments = case.segments("DoesNotExist", Some(path_start));
		let result =
			case.resolve_segments(file_id, root, Tier::Value, &segments);
		let target = result.target();
		let diagnostics = result.diagnostics();

		assert!(matches!(target, BindingTarget::Error));
		diagnostics.assert_codes(&[DiagnosticCode::UndeclaredIdentifier]);
		diagnostics.assert_error_with(
			DiagnosticCode::UndeclaredIdentifier,
			|diagnostic| {
				assert_eq!(diagnostic.labels[0].file_id, file_id);
				assert_eq!(
					diagnostic.labels[0].range,
					path_start..path_start + 12
				);
				assert_eq!(
					diagnostic.message,
					"cannot find value `DoesNotExist` in this scope"
				);
			},
		);
	}

	#[test]
	fn resolve_path_reports_ambiguity_without_falling_back_to_the_prelude() {
		// A prelude definition must not hide ambiguity in the local scope.
		let source = indoc! {"
			mod a {
				pub struct i32();
			}
			mod b {
				pub struct i32();
			}
			use a::*;
			use b::*;
			type Alias = i32;
		"};
		let mut case = TestCase::new(source);
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let file_id = case.decls.namespaces.file_id(root.into());
		let path_start = source.rfind("i32").unwrap();
		let segments = case.segments("i32", Some(path_start));
		let result =
			case.resolve_segments(file_id, root, Tier::Type, &segments);
		let target = result.target();
		let diagnostics = result.diagnostics();

		assert!(matches!(target, BindingTarget::Error));
		diagnostics.assert_codes(&[DiagnosticCode::AmbiguousIdentifier]);
		diagnostics.assert_error_with(
			DiagnosticCode::AmbiguousIdentifier,
			|diagnostic| {
				assert_eq!(diagnostic.labels[0].file_id, file_id);
				assert_eq!(
					diagnostic.labels[0].range,
					path_start..path_start + 3
				);
				assert_eq!(diagnostic.message, "`i32` is ambiguous");
			},
		);
	}

	/// Same source shape as `try_resolve_path`'s own
	/// `first_inaccessible_blames_the_private_intermediate_module` — but
	/// exercised through the diagnosing wrapper this time, confirming it
	/// reports the private hop *and* still hands back the real, fully
	/// resolved target rather than `Error`.
	#[test]
	fn a_private_last_segment_is_left_to_the_caller() {
		let source = indoc! {"
			mod a {
				struct C();
			}
			type Alias = a::C;
		"};
		let mut case = TestCase::new(source);
		let root = case.root_namespace();
		let file_id = case.decls.namespaces.file_id(root.into());
		let path_start = source.rfind("a::C").unwrap();
		let segments = case.segments("a::C", Some(path_start));

		// The walk answers the item inaccessible and reports nothing...
		let result =
			case.resolve_segments(file_id, root, Tier::Type, &segments);
		assert!(matches!(result.target(), BindingTarget::Inaccessible(_)));
		result.diagnostics().assert_none();

		// ...and the plain caller reports it once, still with its definition.
		let mut diagnostics = Vec::new();
		let definition = PathResolver::new(
			&mut diagnostics,
			&mut NameResolutions::default(),
			&case.strings,
			&case.decls,
			&case.graph.asts,
		)
		.resolve_definition(file_id, root, &segments, Tier::Type);
		assert!(definition.is_ok());
		let diagnostics =
			DiagnosticView::new("resolve", &diagnostics, &case.graph.files);
		diagnostics.assert_codes(&[DiagnosticCode::PrivateItem]);
	}

	#[test]
	fn resolve_path_reports_private_but_still_returns_the_real_target() {
		let source = indoc! {"
			mod a {
				mod b {
					pub struct C( x: i32 );
				}
			}
			type Alias = a::b::C;
		"};
		let mut case = TestCase::new(source);
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let file_id = case.decls.namespaces.file_id(root.into());
		let path_start = source.rfind("a::b::C").unwrap();
		let segments = case.segments("a::b::C", Some(path_start));
		let result =
			case.resolve_segments(file_id, root, Tier::Type, &segments);
		let target = result.target();
		let diagnostics = result.diagnostics();

		let BindingTarget::Accessible(key) = target else {
			panic!("expected Accessible, got {target:?}");
		};

		diagnostics.assert_codes(&[DiagnosticCode::PrivateItem]);
		diagnostics.assert_error_with(
			DiagnosticCode::PrivateItem,
			|diagnostic| {
				assert_eq!(diagnostic.labels[0].file_id, file_id);
				assert_eq!(
					diagnostic.labels[0].range,
					path_start + 3..path_start + 4
				);
				assert_eq!(diagnostic.message, "module `b` is private");
			},
		);
		let DeclKind::Struct(index) = key.symbol_kind(&case.decls) else {
			panic!("expected struct C");
		};
		assert_eq!(
			case.strings.resolve(case.decls.name(index).inner),
			Some("C")
		);
	}

	#[test]
	fn resolve_path_reports_not_a_namespace() {
		let source = indoc! {"
			struct Point( x: i32 );
			type Alias = Point::x;
		"};
		let mut case = TestCase::new(source);
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		let file_id = case.decls.namespaces.file_id(root.into());
		let path_start = source.rfind("Point::x").unwrap();
		let segments = case.segments("Point::x", Some(path_start));
		let result =
			case.resolve_segments(file_id, root, Tier::Type, &segments);
		let target = result.target();
		let diagnostics = result.diagnostics();

		assert!(matches!(target, BindingTarget::Error));
		diagnostics.assert_codes(&[DiagnosticCode::CannotUseAsNamespace]);
		diagnostics.assert_error_with(
			DiagnosticCode::CannotUseAsNamespace,
			|diagnostic| {
				assert_eq!(diagnostic.labels[0].file_id, file_id);
				assert_eq!(
					diagnostic.labels[0].range,
					path_start..path_start + 5
				);
				assert_eq!(
					diagnostic.message,
					"cannot use struct `Point` as a namespace"
				);
			},
		);
	}

	#[test]
	fn collect_package_instances_tracks_direct_reexported_and_partial_paths() {
		let mut strings = crate::symbols::Keyword::create_interner();
		let workspace = vfs::VirtualFileSource::new(
			[
				(
					"/app/wx.json",
					r#"{ "entry": "main.wx", "dependencies": { "mid": { "type": "local", "path": "../mid" } } }"#,
				),
				(
					"/app/main.wx",
					r#"
					package "mid" as mid;
					use mid::*;
					use mid::inn::E;
					use mid::leaf as reexported;
					"#,
				),
				(
					"/mid/wx.json",
					r#"{ "entry": "main.wx", "dependencies": { "leaf": { "type": "local", "path": "../leaf" } } }"#,
				),
				(
					"/mid/main.wx",
					r#"
					pub package "leaf" as inn;
					pub use inn::leaf;
					"#,
				),
				("/leaf/wx.json", r#"{ "entry": "main.wx" }"#),
				(
					"/leaf/main.wx",
					r#"
					pub func leaf() {}
					pub enum E(val: u32) { A = 0 }
					"#,
				),
			]
			.into_iter()
			.map(|(path, source)| {
				(vfs::AbsolutePath::new(path), source.to_string())
			})
			.collect(),
		);
		let graph = vfs::open_manifest(
			vfs::AbsolutePath::new("/app"),
			&workspace,
			&mut strings,
		)
		.unwrap();
		let mut case = TestCase::from_graph(graph, strings);
		case.diagnostics().assert_none();

		let root = case.root_namespace();
		fn instance_names(
			case: &TestCase,
			instances: &[PackageInstanceIdx],
		) -> Vec<String> {
			instances
				.iter()
				.map(|&idx| {
					let loc = case.decls.namespaces.package_instances()
						[usize::from(idx)]
					.loc;
					case.strings
						.resolve(case.decls.item(loc).name.inner)
						.unwrap()
						.to_owned()
				})
				.collect()
		}

		// Direct multi-package path, glob re-export, and named re-export all
		// collect `["mid", "inn"]`.
		for path in ["mid::inn::leaf", "mid::leaf", "reexported"] {
			let segments = case.segments(path, None);
			let walk = PathResolver::new(
				&mut Vec::new(),
				&mut NameResolutions::default(),
				&case.strings,
				&case.decls,
				&case.graph.asts,
			)
			.walk_path(
				case.decls.namespaces.file_id(root.into()),
				root,
				&segments,
				Tier::Value,
			);
			assert!(walk.is_complete(&segments), "{path}");
			let collected = collect_package_instances(
				&case.decls,
				root,
				&segments[..=walk.stopped_at as usize],
				Tier::Value,
			);
			assert_eq!(
				instance_names(&case, &collected),
				["mid", "inn"],
				"{path}"
			);
		}

		// Partial walk stopping at an enum for an associated member in `Tier::Value`
		// must look up the stopped enum segment in `Tier::Type`.
		let assoc_segments = case.segments("E::ASSOC", None);
		let walk = PathResolver::new(
			&mut Vec::new(),
			&mut NameResolutions::default(),
			&case.strings,
			&case.decls,
			&case.graph.asts,
		)
		.walk_path(
			case.decls.namespaces.file_id(root.into()),
			root,
			&assoc_segments,
			Tier::Value,
		);
		assert!(!walk.is_complete(&assoc_segments));
		let final_tier = if walk.is_complete(&assoc_segments) {
			Tier::Value
		} else {
			Tier::Type
		};
		let collected = collect_package_instances(
			&case.decls,
			root,
			&assoc_segments[..=walk.stopped_at as usize],
			final_tier,
		);
		assert_eq!(instance_names(&case, &collected), ["mid", "inn"]);
	}
}
