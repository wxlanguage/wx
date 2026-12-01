//! Incremental per-scope name resolution (`scope_local_decls` and
//! `resolve_in_scope`).
//!
//! Name lookup is keyed by `(scope: DefId, name: SymbolU32)` rather than
//! whole-package or whole-module symbol tables. When an unrelated item is
//! added to a dependency package `math`, `resolve_in_scope(math, "add")`
//! re-runs (a single slice lookup), produces the exact same `NameResolution`
//! fingerprint, and hits early cutoff—so downstream packages importing
//! `math::add` stay Green and skip recomputation.

use string_interner::symbol::SymbolU32;

use super::file_decls::{PackageInstanceDecl, UseDecl};
use super::fingerprint::{StableHash, StableHasher, StableHashingContext};
use super::ids::DefId;

/// A single direct named declaration inside a scope.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct LocalBinding {
	pub name: SymbolU32,
	pub id: DefId,
	pub is_pub: bool,
}

impl StableHash for LocalBinding {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.name.stable_hash(ctx, hasher);
		self.id.stable_hash(ctx, hasher);
		self.is_pub.stable_hash(ctx, hasher);
	}
}

/// Direct declarations, `use` items, and `package` instances belonging to one
/// scope (`DefId` — a module, enum, or import block).
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct ScopeLocalDecls {
	/// Direct named declarations in this scope, sorted canonically.
	pub named: Box<[LocalBinding]>,
	/// Direct `use` edges declared in this scope, sorted canonically.
	pub uses: Box<[UseDecl]>,
	/// Direct `package "key" as alias` sites declared in this scope.
	pub package_instances: Box<[PackageInstanceDecl]>,
}

impl ScopeLocalDecls {
	/// Returns the decoded manifest dependency key for a `package "key" as
	/// alias` instance declared in this scope, if present.
	pub fn package_instance_key(&self, def: DefId) -> Option<SymbolU32> {
		self.package_instances
			.iter()
			.find(|p| p.id == def)
			.and_then(|p| p.package_key)
	}
}

impl StableHash for ScopeLocalDecls {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.named.stable_hash(ctx, hasher);
		self.uses.stable_hash(ctx, hasher);
		self.package_instances.stable_hash(ctx, hasher);
	}
}

/// Outcome of resolving a single name in a scope.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum NameResolution {
	/// Resolved to a single declaration with its effective visibility.
	Found { def: DefId, is_pub: bool },
	/// No declaration or import provides this name in this scope.
	NotFound,
	/// Multiple local declarations or imports provide conflicting targets.
	Ambiguous,
	/// Resolution encountered a `use` import cycle.
	Cycle,
}

impl StableHash for NameResolution {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		match self {
			Self::Found { def, is_pub } => {
				hasher.write_discriminant(0);
				def.stable_hash(ctx, hasher);
				is_pub.stable_hash(ctx, hasher);
			}
			Self::NotFound => hasher.write_discriminant(1),
			Self::Ambiguous => hasher.write_discriminant(2),
			Self::Cycle => hasher.write_discriminant(3),
		}
	}
}
