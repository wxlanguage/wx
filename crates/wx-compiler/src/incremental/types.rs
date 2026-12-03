//! Incremental, `DefId`-backed, hash-consed type interner.
//!
//! Each interned [`TypeId`] is a 4-byte `Copy` index backed by an append-only
//! [`TypeInterner`] that precomputes a deterministic 128-bit [`Fingerprint`]
//! on insertion. Because child `TypeId`s are always interned before any
//! compound type referencing them, `TypeInterner::types()` is naturally
//! topologically ordered for disk serialization and remapping.

use rustc_hash::FxHashMap;

use crate::ast::Ownership;
use crate::index::index_newtype;

use super::fingerprint::{
	Fingerprint, StableHash, StableHasher, StableHashingContext,
};
use super::ids::{DefId, DefInterner};

index_newtype!(TypeId);

/// Structural representation of a resolved WX type.
#[derive(Clone, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum TypeData {
	Error,
	Infer,
	Never,
	Unit,
	U8,
	I8,
	U16,
	I16,
	U32,
	I32,
	U64,
	I64,
	F32,
	F64,
	Funcref,
	ConstInt,
	ConstFloat,
	ConstChar,
	/// Nominal item type (`struct`, `enum`, `memory`, `global`, `func`) with
	/// concrete or generic type arguments.
	Nominal {
		def: DefId,
		args: Box<[TypeId]>,
	},
	/// Tuple `(T0, T1, ...)`.
	Tuple(Box<[TypeId]>),
	/// Pointer `*T` or `&T` optionally tagged with a memory declaration.
	Pointer {
		ownership: Ownership,
		memory: Option<DefId>,
		inner: TypeId,
	},
	/// Slice `[T]`.
	Slice {
		inner: TypeId,
	},
	/// Fixed-length array `[T; len]`.
	Array {
		inner: TypeId,
		length: u64,
	},
	/// Function type `func(params...) -> result`.
	Function {
		params: Box<[TypeId]>,
		result: TypeId,
	},
	/// Generic type parameter `(owner_def, param_index)`.
	Param {
		owner: DefId,
		index: u32,
	},
}

impl TypeId {
	// Keep these constants aligned with `TypeInterner::PRE_INTERNED`.
	pub const ERROR: Self = Self(0);
	pub const INFER: Self = Self(1);
	pub const NEVER: Self = Self(2);
	pub const UNIT: Self = Self(3);
	pub const U8: Self = Self(4);
	pub const I8: Self = Self(5);
	pub const U16: Self = Self(6);
	pub const I16: Self = Self(7);
	pub const U32: Self = Self(8);
	pub const I32: Self = Self(9);
	pub const U64: Self = Self(10);
	pub const I64: Self = Self(11);
	pub const F32: Self = Self(12);
	pub const F64: Self = Self(13);
	pub const FUNCREF: Self = Self(14);
	pub const CONST_INT: Self = Self(15);
	pub const CONST_FLOAT: Self = Self(16);
	pub const CONST_CHAR: Self = Self(17);
}

/// Append-only structurally hash-consed type interner with precomputed
/// 128-bit fingerprints.
pub struct TypeInterner {
	types: Vec<TypeData>,
	fingerprints: Vec<Fingerprint>,
	map: FxHashMap<TypeData, TypeId>,
}

impl TypeInterner {
	const PRE_INTERNED: &[TypeData] = &[
		TypeData::Error,
		TypeData::Infer,
		TypeData::Never,
		TypeData::Unit,
		TypeData::U8,
		TypeData::I8,
		TypeData::U16,
		TypeData::I16,
		TypeData::U32,
		TypeData::I32,
		TypeData::U64,
		TypeData::I64,
		TypeData::F32,
		TypeData::F64,
		TypeData::Funcref,
		TypeData::ConstInt,
		TypeData::ConstFloat,
		TypeData::ConstChar,
	];

	pub fn new() -> Self {
		let mut interner = Self {
			types: Vec::with_capacity(Self::PRE_INTERNED.len()),
			fingerprints: Vec::with_capacity(Self::PRE_INTERNED.len()),
			map: FxHashMap::default(),
		};
		let empty_defs = DefInterner::new();
		for ty in Self::PRE_INTERNED {
			interner.intern(ty.clone(), &empty_defs);
		}
		interner
	}

	/// Interns `data` (or returns its existing [`TypeId`]), precomputing its
	/// deterministic [`Fingerprint`] on first insertion.
	pub fn intern(&mut self, data: TypeData, defs: &DefInterner) -> TypeId {
		if let Some(&id) = self.map.get(&data) {
			return id;
		}
		let fp = self.hash_type_data(&data, defs);
		let id = TypeId::new(
			u32::try_from(self.types.len()).expect("type count exceeds u32"),
		);
		self.types.push(data.clone());
		self.fingerprints.push(fp);
		self.map.insert(data, id);
		id
	}

	#[inline]
	pub fn get(&self, id: TypeId) -> &TypeData {
		&self.types[usize::from(id)]
	}

	#[inline]
	pub fn fingerprint(&self, id: TypeId) -> Fingerprint {
		self.fingerprints[usize::from(id)]
	}

	#[inline]
	pub fn len(&self) -> usize {
		self.types.len()
	}

	#[inline]
	pub fn is_empty(&self) -> bool {
		self.types.is_empty()
	}

	#[allow(dead_code)]
	pub(super) fn types(&self) -> &[TypeData] {
		&self.types
	}

	/// Structurally substitutes every `TypeData::Param { owner, index }`
	/// belonging to `owner` with `args[index]` (or [`TypeId::ERROR`] if
	/// `index` is out of range), interning any newly formed compound types.
	///
	/// Primitives and compound types that do not reference `owner`'s
	/// parameters are returned unchanged without allocating.
	pub fn substitute(
		&mut self,
		ty: TypeId,
		owner: DefId,
		args: &[TypeId],
		defs: &DefInterner,
	) -> TypeId {
		match self.types[usize::from(ty)].clone() {
			TypeData::Error
			| TypeData::Infer
			| TypeData::Never
			| TypeData::Unit
			| TypeData::U8
			| TypeData::I8
			| TypeData::U16
			| TypeData::I16
			| TypeData::U32
			| TypeData::I32
			| TypeData::U64
			| TypeData::I64
			| TypeData::F32
			| TypeData::F64
			| TypeData::Funcref
			| TypeData::ConstInt
			| TypeData::ConstFloat
			| TypeData::ConstChar => ty,
			TypeData::Param {
				owner: param_owner,
				index,
			} => {
				if param_owner == owner {
					args.get(index as usize).copied().unwrap_or(TypeId::ERROR)
				} else {
					ty
				}
			}
			TypeData::Nominal {
				def,
				args: nominal_args,
			} => {
				let mut changed = false;
				let mut new_args = Vec::with_capacity(nominal_args.len());
				for &a in &nominal_args {
					let sub = self.substitute(a, owner, args, defs);
					changed |= sub != a;
					new_args.push(sub);
				}
				if changed {
					self.intern(
						TypeData::Nominal {
							def,
							args: new_args.into_boxed_slice(),
						},
						defs,
					)
				} else {
					ty
				}
			}
			TypeData::Tuple(elems) => {
				let mut changed = false;
				let mut new_elems = Vec::with_capacity(elems.len());
				for &e in &elems {
					let sub = self.substitute(e, owner, args, defs);
					changed |= sub != e;
					new_elems.push(sub);
				}
				if changed {
					self.intern(
						TypeData::Tuple(new_elems.into_boxed_slice()),
						defs,
					)
				} else {
					ty
				}
			}
			TypeData::Pointer {
				ownership,
				memory,
				inner,
			} => {
				let new_inner = self.substitute(inner, owner, args, defs);
				if new_inner != inner {
					self.intern(
						TypeData::Pointer {
							ownership,
							memory,
							inner: new_inner,
						},
						defs,
					)
				} else {
					ty
				}
			}
			TypeData::Slice { inner } => {
				let new_inner = self.substitute(inner, owner, args, defs);
				if new_inner != inner {
					self.intern(TypeData::Slice { inner: new_inner }, defs)
				} else {
					ty
				}
			}
			TypeData::Array { inner, length } => {
				let new_inner = self.substitute(inner, owner, args, defs);
				if new_inner != inner {
					self.intern(
						TypeData::Array {
							inner: new_inner,
							length,
						},
						defs,
					)
				} else {
					ty
				}
			}
			TypeData::Function { params, result } => {
				let mut changed = false;
				let mut new_params = Vec::with_capacity(params.len());
				for &p in &params {
					let sub = self.substitute(p, owner, args, defs);
					changed |= sub != p;
					new_params.push(sub);
				}
				let new_result = self.substitute(result, owner, args, defs);
				changed |= new_result != result;
				if changed {
					self.intern(
						TypeData::Function {
							params: new_params.into_boxed_slice(),
							result: new_result,
						},
						defs,
					)
				} else {
					ty
				}
			}
		}
	}

	fn write_fp(hasher: &mut StableHasher, fp: Fingerprint) {
		hasher.write_u64(fp.0);
		hasher.write_u64(fp.1);
	}

	fn hash_type_data(
		&self,
		data: &TypeData,
		defs: &DefInterner,
	) -> Fingerprint {
		let mut h = StableHasher::new();
		match data {
			TypeData::Error => h.write_discriminant(0),
			TypeData::Infer => h.write_discriminant(1),
			TypeData::Never => h.write_discriminant(2),
			TypeData::Unit => h.write_discriminant(3),
			TypeData::U8 => h.write_discriminant(4),
			TypeData::I8 => h.write_discriminant(5),
			TypeData::U16 => h.write_discriminant(6),
			TypeData::I16 => h.write_discriminant(7),
			TypeData::U32 => h.write_discriminant(8),
			TypeData::I32 => h.write_discriminant(9),
			TypeData::U64 => h.write_discriminant(10),
			TypeData::I64 => h.write_discriminant(11),
			TypeData::F32 => h.write_discriminant(12),
			TypeData::F64 => h.write_discriminant(13),
			TypeData::Funcref => h.write_discriminant(14),
			TypeData::ConstInt => h.write_discriminant(15),
			TypeData::ConstFloat => h.write_discriminant(16),
			TypeData::ConstChar => h.write_discriminant(17),
			TypeData::Nominal { def, args } => {
				h.write_discriminant(18);
				Self::write_fp(&mut h, defs.fingerprint(*def));
				h.write_len(args.len());
				for &arg in args {
					Self::write_fp(&mut h, self.fingerprint(arg));
				}
			}
			TypeData::Tuple(elems) => {
				h.write_discriminant(19);
				h.write_len(elems.len());
				for &elem in elems {
					Self::write_fp(&mut h, self.fingerprint(elem));
				}
			}
			TypeData::Pointer {
				ownership,
				memory,
				inner,
			} => {
				h.write_discriminant(20);
				h.write_discriminant(match ownership {
					Ownership::Exclusive => 0,
					Ownership::Shared => 1,
				});
				match memory {
					None => h.write_discriminant(0),
					Some(mem) => {
						h.write_discriminant(1);
						Self::write_fp(&mut h, defs.fingerprint(*mem));
					}
				}
				Self::write_fp(&mut h, self.fingerprint(*inner));
			}
			TypeData::Slice { inner } => {
				h.write_discriminant(21);
				Self::write_fp(&mut h, self.fingerprint(*inner));
			}
			TypeData::Array { inner, length } => {
				h.write_discriminant(22);
				Self::write_fp(&mut h, self.fingerprint(*inner));
				h.write_u64(*length);
			}
			TypeData::Function { params, result } => {
				h.write_discriminant(23);
				h.write_len(params.len());
				for &param in params {
					Self::write_fp(&mut h, self.fingerprint(param));
				}
				Self::write_fp(&mut h, self.fingerprint(*result));
			}
			TypeData::Param { owner, index } => {
				h.write_discriminant(24);
				Self::write_fp(&mut h, defs.fingerprint(*owner));
				h.write_u32(*index);
			}
		}
		h.finish()
	}
}

impl StableHash for TypeId {
	#[inline]
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		ctx.types.fingerprint(*self).stable_hash(ctx, hasher);
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::incremental::{
		DefKey, DefKind, DefNameKey, DefParent, FileInterner, PackageInterner,
		PackageKey, fingerprint_of,
	};
	use crate::symbols::Keyword;
	use crate::vfs::AbsolutePath;

	#[test]
	fn pre_interned_constants_match_their_variants() {
		let types = TypeInterner::new();
		assert_eq!(types.get(TypeId::ERROR), &TypeData::Error);
		assert_eq!(types.get(TypeId::INFER), &TypeData::Infer);
		assert_eq!(types.get(TypeId::NEVER), &TypeData::Never);
		assert_eq!(types.get(TypeId::UNIT), &TypeData::Unit);
		assert_eq!(types.get(TypeId::U8), &TypeData::U8);
		assert_eq!(types.get(TypeId::I32), &TypeData::I32);
		assert_eq!(types.get(TypeId::F64), &TypeData::F64);
		assert_eq!(types.get(TypeId::FUNCREF), &TypeData::Funcref);
		assert_eq!(types.get(TypeId::CONST_CHAR), &TypeData::ConstChar);
	}

	#[test]
	fn compound_type_fingerprints_are_independent_of_interner_order() {
		// World A:
		let mut strings_a = Keyword::create_interner();
		let mut pkgs_a = PackageInterner::new();
		let files_a = FileInterner::new();
		let mut defs_a = DefInterner::new();
		let mut types_a = TypeInterner::new();

		let pkg_a =
			pkgs_a.intern(PackageKey::Local(AbsolutePath::new("/work/app")));
		let root_a = defs_a.intern_package_root(pkg_a, &pkgs_a, &strings_a);
		let point_sym_a = strings_a.get_or_intern("Point");
		let point_def_a = defs_a.intern(
			DefKey {
				parent: DefParent::Def(root_a),
				kind: DefKind::Struct,
				name: DefNameKey::Named(point_sym_a),
				disambiguator: 0,
			},
			&pkgs_a,
			&strings_a,
		);
		let point_i32_a = types_a.intern(
			TypeData::Nominal {
				def: point_def_a,
				args: Box::new([TypeId::I32]),
			},
			&defs_a,
		);
		let arr_a = types_a.intern(
			TypeData::Array {
				inner: TypeId::F64,
				length: 4,
			},
			&defs_a,
		);
		let fn_ty_a = types_a.intern(
			TypeData::Function {
				params: Box::new([point_i32_a]),
				result: arr_a,
			},
			&defs_a,
		);
		// Deduplication check:
		assert_eq!(
			types_a.intern(
				TypeData::Function {
					params: Box::new([point_i32_a]),
					result: arr_a,
				},
				&defs_a,
			),
			fn_ty_a
		);

		// World B: insert noise types and defs first so every raw u32 differs.
		let mut strings_b = Keyword::create_interner();
		let _ = strings_b.get_or_intern("noise");
		let point_sym_b = strings_b.get_or_intern("Point");
		let mut pkgs_b = PackageInterner::new();
		let _ = pkgs_b.intern(PackageKey::Core);
		let pkg_b =
			pkgs_b.intern(PackageKey::Local(AbsolutePath::new("/work/app")));
		let files_b = FileInterner::new();
		let mut defs_b = DefInterner::new();
		let mut types_b = TypeInterner::new();

		let root_b = defs_b.intern_package_root(pkg_b, &pkgs_b, &strings_b);
		let noise_sym = strings_b.get_or_intern("Other");
		let _ = defs_b.intern(
			DefKey {
				parent: DefParent::Def(root_b),
				kind: DefKind::Struct,
				name: DefNameKey::Named(noise_sym),
				disambiguator: 0,
			},
			&pkgs_b,
			&strings_b,
		);
		let point_def_b = defs_b.intern(
			DefKey {
				parent: DefParent::Def(root_b),
				kind: DefKind::Struct,
				name: DefNameKey::Named(point_sym_b),
				disambiguator: 0,
			},
			&pkgs_b,
			&strings_b,
		);
		// Insert an unrelated slice type first to shift TypeId slots:
		let _ = types_b.intern(TypeData::Slice { inner: TypeId::U8 }, &defs_b);
		let arr_b = types_b.intern(
			TypeData::Array {
				inner: TypeId::F64,
				length: 4,
			},
			&defs_b,
		);
		let point_i32_b = types_b.intern(
			TypeData::Nominal {
				def: point_def_b,
				args: Box::new([TypeId::I32]),
			},
			&defs_b,
		);
		let fn_ty_b = types_b.intern(
			TypeData::Function {
				params: Box::new([point_i32_b]),
				result: arr_b,
			},
			&defs_b,
		);

		assert_ne!(fn_ty_a, fn_ty_b);

		let ctx_a = StableHashingContext::new(
			&strings_a, &pkgs_a, &files_a, &defs_a, &types_a,
		);
		let ctx_b = StableHashingContext::new(
			&strings_b, &pkgs_b, &files_b, &defs_b, &types_b,
		);
		assert_eq!(
			fingerprint_of(&fn_ty_a, &ctx_a),
			fingerprint_of(&fn_ty_b, &ctx_b)
		);
	}

	#[test]
	fn substitute_replaces_only_matching_owner_params() {
		let mut strings = Keyword::create_interner();
		let mut pkgs = PackageInterner::new();
		let mut defs = DefInterner::new();
		let mut types = TypeInterner::new();

		let pkg =
			pkgs.intern(PackageKey::Local(AbsolutePath::new("/work/app")));
		let root = defs.intern_package_root(pkg, &pkgs, &strings);
		let foo_sym = strings.get_or_intern("Foo");
		let bar_sym = strings.get_or_intern("Bar");
		let foo_def = defs.intern(
			DefKey {
				parent: DefParent::Def(root),
				kind: DefKind::Struct,
				name: DefNameKey::Named(foo_sym),
				disambiguator: 0,
			},
			&pkgs,
			&strings,
		);
		let bar_def = defs.intern(
			DefKey {
				parent: DefParent::Def(root),
				kind: DefKind::Struct,
				name: DefNameKey::Named(bar_sym),
				disambiguator: 0,
			},
			&pkgs,
			&strings,
		);

		let foo_t = types.intern(
			TypeData::Param {
				owner: foo_def,
				index: 0,
			},
			&defs,
		);
		let bar_u = types.intern(
			TypeData::Param {
				owner: bar_def,
				index: 0,
			},
			&defs,
		);
		let tuple_ty =
			types.intern(TypeData::Tuple(Box::new([foo_t, bar_u])), &defs);
		let fn_ty = types.intern(
			TypeData::Function {
				params: Box::new([tuple_ty]),
				result: foo_t,
			},
			&defs,
		);

		let sub_foo = types.substitute(fn_ty, foo_def, &[TypeId::I32], &defs);
		let expected_tuple = types
			.intern(TypeData::Tuple(Box::new([TypeId::I32, bar_u])), &defs);
		let expected_fn = types.intern(
			TypeData::Function {
				params: Box::new([expected_tuple]),
				result: TypeId::I32,
			},
			&defs,
		);
		assert_eq!(sub_foo, expected_fn);

		// Substituting an unrelated owner leaves the type untouched.
		let unchanged =
			types.substitute(TypeId::I64, foo_def, &[TypeId::F32], &defs);
		assert_eq!(unchanged, TypeId::I64);
	}
}
