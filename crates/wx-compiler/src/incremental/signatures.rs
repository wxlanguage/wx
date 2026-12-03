//! Incremental resolved item signatures (`signature(DefId)`).
//!
//! Each item's signature query depends on `item_signature_fp(DefId)` (never on
//! raw `parse(FileId)`) plus the specific names it resolves via
//! `resolve_in_scope`. Editing a function body, reordering items, or
//! refactoring a type alias without changing its resolved `TypeId` hits early
//! cutoff and skips downstream signature recomputation.

use string_interner::symbol::SymbolU32;

use super::fingerprint::{StableHash, StableHasher, StableHashingContext};
use super::ids::DefId;
use super::types::TypeId;

/// Resolved parameter of a function signature.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct ParamSig {
	pub name: SymbolU32,
	pub is_mut: bool,
	pub ty: TypeId,
}

impl StableHash for ParamSig {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.name.stable_hash(ctx, hasher);
		self.is_mut.stable_hash(ctx, hasher);
		self.ty.stable_hash(ctx, hasher);
	}
}

/// Resolved field of a struct signature.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct FieldSig {
	pub name: Option<SymbolU32>,
	pub is_pub: bool,
	pub is_mut: bool,
	pub ty: TypeId,
}

impl StableHash for FieldSig {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.name.stable_hash(ctx, hasher);
		self.is_pub.stable_hash(ctx, hasher);
		self.is_mut.stable_hash(ctx, hasher);
		self.ty.stable_hash(ctx, hasher);
	}
}

/// Resolved, span-free semantic signature of a declaration.
#[derive(Clone, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum ItemSignature {
	Function {
		generic_params: Box<[SymbolU32]>,
		params: Box<[ParamSig]>,
		return_type: TypeId,
	},
	Struct {
		generic_params: Box<[SymbolU32]>,
		fields: Box<[FieldSig]>,
	},
	Enum {
		repr: TypeId,
	},
	TypeAlias {
		generic_params: Box<[SymbolU32]>,
		/// `None` for bodiless `core` primitive aliases (`pub type i32;`).
		target: Option<TypeId>,
	},
	Const {
		ty: TypeId,
	},
	Global {
		is_mut: bool,
		ty: TypeId,
	},
	Memory {
		size: TypeId,
	},
	Trait,
	Impl {
		generic_params: Box<[SymbolU32]>,
		trait_def: Option<DefId>,
		target: TypeId,
	},
	/// Items that do not carry a type signature of their own (modules, etc.).
	None,
}

impl StableHash for ItemSignature {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		match self {
			Self::Function {
				generic_params,
				params,
				return_type,
			} => {
				hasher.write_discriminant(0);
				generic_params.stable_hash(ctx, hasher);
				params.stable_hash(ctx, hasher);
				return_type.stable_hash(ctx, hasher);
			}
			Self::Struct {
				generic_params,
				fields,
			} => {
				hasher.write_discriminant(1);
				generic_params.stable_hash(ctx, hasher);
				fields.stable_hash(ctx, hasher);
			}
			Self::Enum { repr } => {
				hasher.write_discriminant(2);
				repr.stable_hash(ctx, hasher);
			}
			Self::TypeAlias {
				generic_params,
				target,
			} => {
				hasher.write_discriminant(3);
				generic_params.stable_hash(ctx, hasher);
				target.stable_hash(ctx, hasher);
			}
			Self::Const { ty } => {
				hasher.write_discriminant(4);
				ty.stable_hash(ctx, hasher);
			}
			Self::Global { is_mut, ty } => {
				hasher.write_discriminant(5);
				is_mut.stable_hash(ctx, hasher);
				ty.stable_hash(ctx, hasher);
			}
			Self::Memory { size } => {
				hasher.write_discriminant(6);
				size.stable_hash(ctx, hasher);
			}
			Self::Trait => hasher.write_discriminant(7),
			Self::Impl {
				generic_params,
				trait_def,
				target,
			} => {
				hasher.write_discriminant(8);
				generic_params.stable_hash(ctx, hasher);
				trait_def.stable_hash(ctx, hasher);
				target.stable_hash(ctx, hasher);
			}
			Self::None => hasher.write_discriminant(9),
		}
	}
}

/// Span-free diagnostic kind emitted while resolving a signature.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum SigError {
	UnresolvedTypeName(SymbolU32),
	AmbiguousTypeName(SymbolU32),
	CyclicTypeAlias(DefId),
	NotAType(DefId),
	MissingTypeAnnotation,
}

impl StableHash for SigError {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		match self {
			Self::UnresolvedTypeName(sym) => {
				hasher.write_discriminant(0);
				sym.stable_hash(ctx, hasher);
			}
			Self::AmbiguousTypeName(sym) => {
				hasher.write_discriminant(1);
				sym.stable_hash(ctx, hasher);
			}
			Self::CyclicTypeAlias(def) => {
				hasher.write_discriminant(2);
				def.stable_hash(ctx, hasher);
			}
			Self::NotAType(def) => {
				hasher.write_discriminant(3);
				def.stable_hash(ctx, hasher);
			}
			Self::MissingTypeAnnotation => hasher.write_discriminant(4),
		}
	}
}

/// Output of the `signature(DefId)` query.
#[derive(Clone, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct SignatureResult {
	pub signature: ItemSignature,
	pub errors: Box<[SigError]>,
}

impl StableHash for SignatureResult {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.signature.stable_hash(ctx, hasher);
		self.errors.stable_hash(ctx, hasher);
	}
}
