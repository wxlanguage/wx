//! Incremental per-item body checking (`check_body(DefId)`).
//!
//! Each `check_body(def)` query depends ONLY on:
//! - `item_body_fp(def)` (intra-file body firewall)
//! - `signature(def)` (own parameter and return types)
//! - `resolve_in_scope(scope, name)` and `signature(callee)` for the specific
//!   names and callees referenced inside this body.
//!
//! Consequently:
//! - Editing a callee's body never re-checks its callers.
//! - Editing a sibling function in the same file never re-checks this body.
//! - Diagnostics reference the offending [`ast::ExprId`] so exact `TextSpan`s
//!   are recovered from `parse(file)` only when rendering diagnostics.

use crate::ast::ExprId;
use string_interner::symbol::SymbolU32;

use super::fingerprint::{StableHash, StableHasher, StableHashingContext};
use super::ids::DefId;
use super::types::TypeId;

/// Span-free semantic diagnostic kind emitted while checking a body.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum BodyErrorKind {
	UnresolvedName(SymbolU32),
	AmbiguousName(SymbolU32),
	TypeMismatch { expected: TypeId, found: TypeId },
	NotCallable(TypeId),
	WrongArgCount { expected: u32, found: u32 },
	UnknownField { ty: TypeId, field: SymbolU32 },
	UnknownMethod { ty: TypeId, method: SymbolU32 },
	AmbiguousMethod { ty: TypeId, method: SymbolU32 },
	UnknownStructField { struct_def: DefId, field: SymbolU32 },
}

impl StableHash for BodyErrorKind {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		match self {
			Self::UnresolvedName(sym) => {
				hasher.write_discriminant(0);
				sym.stable_hash(ctx, hasher);
			}
			Self::AmbiguousName(sym) => {
				hasher.write_discriminant(1);
				sym.stable_hash(ctx, hasher);
			}
			Self::TypeMismatch { expected, found } => {
				hasher.write_discriminant(2);
				expected.stable_hash(ctx, hasher);
				found.stable_hash(ctx, hasher);
			}
			Self::NotCallable(ty) => {
				hasher.write_discriminant(3);
				ty.stable_hash(ctx, hasher);
			}
			Self::WrongArgCount { expected, found } => {
				hasher.write_discriminant(4);
				hasher.write_u32(*expected);
				hasher.write_u32(*found);
			}
			Self::UnknownField { ty, field } => {
				hasher.write_discriminant(5);
				ty.stable_hash(ctx, hasher);
				field.stable_hash(ctx, hasher);
			}
			Self::UnknownMethod { ty, method } => {
				hasher.write_discriminant(6);
				ty.stable_hash(ctx, hasher);
				method.stable_hash(ctx, hasher);
			}
			Self::AmbiguousMethod { ty, method } => {
				hasher.write_discriminant(7);
				ty.stable_hash(ctx, hasher);
				method.stable_hash(ctx, hasher);
			}
			Self::UnknownStructField { struct_def, field } => {
				hasher.write_discriminant(8);
				struct_def.stable_hash(ctx, hasher);
				field.stable_hash(ctx, hasher);
			}
		}
	}
}

/// One body diagnostic keyed by its offending [`ExprId`].
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct BodyDiag {
	/// Offending AST expression node; used to look up `ast.expr_span(expr)`
	/// when rendering diagnostics. Excluded from [`StableHash`] so shifting
	/// node positions in a file never busts fingerprints.
	pub expr: ExprId,
	pub kind: BodyErrorKind,
}

impl StableHash for BodyDiag {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.kind.stable_hash(ctx, hasher);
	}
}

/// Checked summary of one function/const/global body.
#[derive(Clone, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct CheckedBody {
	/// Final inferred type of the body expression/block.
	pub result_type: TypeId,
	/// Direct callees referenced by this body (sorted canonically), ready for
	/// reachability and downstream lowering/inlining queries.
	pub callees: Box<[DefId]>,
	/// Body type-checking diagnostics, keyed by [`ExprId`].
	pub diagnostics: Box<[BodyDiag]>,
}

impl StableHash for CheckedBody {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.result_type.stable_hash(ctx, hasher);
		self.callees.stable_hash(ctx, hasher);
		self.diagnostics.stable_hash(ctx, hasher);
	}
}
