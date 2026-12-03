//! Incremental per-bucket impl indexing (`package_impls`,
//! `package_impl_bucket`, `reachable_impl_bucket`).
//!
//! Replaces the monolithic whole-program `ImplDispatch` table with per-bucket
//! queries keyed by `(Trait, Target)` or `Inherent(Target)`. Adding or
//! removing `impl Hash for Bar` in a dependency package hits early cutoff in
//! `package_impl_bucket(dep, Trait { Display, Foo })`, so downstream code
//! touching `(Display, Foo)` stays Green and skips recomputation.

use super::fingerprint::{StableHash, StableHasher, StableHashingContext};
use super::ids::DefId;

/// Bucket key for indexing inherent and trait impl blocks.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ImplBucketKey {
	/// `impl Target { ... }`
	Inherent { target: DefId },
	/// `impl Trait for Target { ... }`
	Trait { trait_def: DefId, target: DefId },
}

impl StableHash for ImplBucketKey {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		match self {
			Self::Inherent { target } => {
				hasher.write_discriminant(0);
				target.stable_hash(ctx, hasher);
			}
			Self::Trait { trait_def, target } => {
				hasher.write_discriminant(1);
				trait_def.stable_hash(ctx, hasher);
				target.stable_hash(ctx, hasher);
			}
		}
	}
}

/// One resolved impl entry inside a [`PackageImplIndex`].
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct IndexedImpl {
	pub bucket: ImplBucketKey,
	pub impl_def: DefId,
}

impl StableHash for IndexedImpl {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.bucket.stable_hash(ctx, hasher);
		self.impl_def.stable_hash(ctx, hasher);
	}
}

/// All resolved impls declared within one package, sorted canonically by
/// `(bucket_fp, impl_def_fp)`.
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct PackageImplIndex {
	pub entries: Box<[IndexedImpl]>,
}

impl PackageImplIndex {
	/// Returns all impl `DefId`s in this package matching `bucket`.
	pub fn bucket(&self, bucket: ImplBucketKey) -> Box<[DefId]> {
		self.entries
			.iter()
			.filter(|entry| entry.bucket == bucket)
			.map(|entry| entry.impl_def)
			.collect()
	}
}

impl StableHash for PackageImplIndex {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.entries.stable_hash(ctx, hasher);
	}
}
