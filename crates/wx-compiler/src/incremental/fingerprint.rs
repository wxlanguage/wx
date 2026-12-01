//! Deterministic 128-bit content fingerprinting for incremental queries.
//!
//! Why not `std::hash::Hash`?
//! - `std::hash::Hash` is not guaranteed stable across Rust versions or targets.
//! - Interned handles such as `SymbolU32` derive `Hash` over their raw `u32`
//!   insertion slot, which changes between runs and breaks disk caching and
//!   early cutoff.
//!
//! [`StableHash`] requires a [`StableHashingContext`] so interned identities
//! are hashed by their canonical meaning (e.g. string bytes for `SymbolU32`,
//! or precomputed fingerprints for future `DefId`s), and all integer widths
//! (including `usize`/`isize`) are encoded little-endian at fixed widths so
//! 32-bit (`wasm32`) and 64-bit native builds produce identical fingerprints.

use std::fmt;

use string_interner::symbol::SymbolU32;

use crate::symbols::StringInterner;

use super::ids::{DefInterner, FileInterner, PackageInterner};
use super::types::TypeInterner;

/// A deterministic 128-bit content fingerprint.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub struct Fingerprint(pub u64, pub u64);

impl Fingerprint {
	pub const ZERO: Self = Self(0, 0);

	/// Combines two fingerprints in an order-dependent way.
	#[inline]
	pub fn combine(self, other: Self) -> Self {
		let mut hasher = StableHasher::new();
		hasher.write_u64(self.0);
		hasher.write_u64(self.1);
		hasher.write_u64(other.0);
		hasher.write_u64(other.1);
		hasher.finish()
	}

	/// Combines two fingerprints commutatively (`a.combine_commutative(b) ==
	/// b.combine_commutative(a)`). Useful for order-independent sets where
	/// sorting is not desired.
	#[inline]
	pub fn combine_commutative(self, other: Self) -> Self {
		let a = (self.0 as u128) | ((self.1 as u128) << 64);
		let b = (other.0 as u128) | ((other.1 as u128) << 64);
		let sum = a.wrapping_add(b);
		Self(sum as u64, (sum >> 64) as u64)
	}

	/// Encodes this fingerprint as 16 little-endian bytes.
	#[inline]
	pub fn to_le_bytes(self) -> [u8; 16] {
		let mut out = [0u8; 16];
		out[..8].copy_from_slice(&self.0.to_le_bytes());
		out[8..].copy_from_slice(&self.1.to_le_bytes());
		out
	}

	/// Decodes a fingerprint from 16 little-endian bytes.
	#[inline]
	pub fn from_le_bytes(bytes: [u8; 16]) -> Self {
		let lo = u64::from_le_bytes(bytes[..8].try_into().unwrap());
		let hi = u64::from_le_bytes(bytes[8..].try_into().unwrap());
		Self(lo, hi)
	}

	/// Computes the fingerprint of raw bytes directly (for source text or
	/// binary blobs).
	pub fn hash_bytes(bytes: &[u8]) -> Self {
		let mut hasher = StableHasher::new();
		hasher.write_bytes(bytes);
		hasher.finish()
	}
}

impl fmt::Display for Fingerprint {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		write!(f, "{:016x}{:016x}", self.1, self.0)
	}
}

impl fmt::Debug for Fingerprint {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		write!(f, "Fingerprint({self})")
	}
}

/// Read-only context passed to [`StableHash`] so interned IDs can be hashed
/// by their stable identity rather than their local arena slot.
pub struct StableHashingContext<'a> {
	pub strings: &'a StringInterner,
	pub packages: &'a PackageInterner,
	pub files: &'a FileInterner,
	pub defs: &'a DefInterner,
	pub types: &'a TypeInterner,
}

impl<'a> StableHashingContext<'a> {
	pub fn new(
		strings: &'a StringInterner,
		packages: &'a PackageInterner,
		files: &'a FileInterner,
		defs: &'a DefInterner,
		types: &'a TypeInterner,
	) -> Self {
		Self {
			strings,
			packages,
			files,
			defs,
			types,
		}
	}
}

/// Computes the deterministic [`Fingerprint`] of any [`StableHash`] value.
pub fn fingerprint_of<T: StableHash + ?Sized>(
	value: &T,
	ctx: &StableHashingContext<'_>,
) -> Fingerprint {
	let mut hasher = StableHasher::new();
	value.stable_hash(ctx, &mut hasher);
	hasher.finish()
}

/// Pure-Rust streaming SipHash-1-3-128 hasher with fixed keys `(0, 0)`.
///
/// Matches the SipHash-1-3 128-bit specification (Aumasson & Bernstein):
/// - `v1` is XORed with `0xee` at initialization.
/// - 1 compression round per 8-byte little-endian block.
/// - 3 finalization rounds for the first 64-bit word (`v2 ^= 0xee`), then
///   3 more finalization rounds for the second 64-bit word (`v1 ^= 0xdd`).
pub struct StableHasher {
	v0: u64,
	v1: u64,
	v2: u64,
	v3: u64,
	tail: u64,
	ntail: usize,
	length: usize,
}

impl StableHasher {
	pub fn new() -> Self {
		Self::new_with_keys(0, 0)
	}

	pub fn new_with_keys(k0: u64, k1: u64) -> Self {
		Self {
			v0: 0x736f_6d65_7073_6575 ^ k0,
			v1: (0x646f_7261_6e64_6f6d ^ k1) ^ 0xee,
			v2: 0x6c79_6765_6e65_7261 ^ k0,
			v3: 0x7465_6462_7974_6573 ^ k1,
			tail: 0,
			ntail: 0,
			length: 0,
		}
	}

	#[inline]
	fn sip_round(&mut self) {
		self.v0 = self.v0.wrapping_add(self.v1);
		self.v1 = self.v1.rotate_left(13);
		self.v1 ^= self.v0;
		self.v0 = self.v0.rotate_left(32);

		self.v2 = self.v2.wrapping_add(self.v3);
		self.v3 = self.v3.rotate_left(16);
		self.v3 ^= self.v2;

		self.v0 = self.v0.wrapping_add(self.v3);
		self.v3 = self.v3.rotate_left(21);
		self.v3 ^= self.v0;

		self.v2 = self.v2.wrapping_add(self.v1);
		self.v1 = self.v1.rotate_left(17);
		self.v1 ^= self.v2;
		self.v2 = self.v2.rotate_left(32);
	}

	#[inline]
	fn compress(&mut self, block: u64) {
		self.v3 ^= block;
		self.sip_round();
		self.v0 ^= block;
	}

	/// Feeds raw bytes into the hasher without a length prefix.
	/// Prefer [`Self::write_len`] before variable-length byte sequences.
	pub fn write_bytes(&mut self, mut bytes: &[u8]) {
		self.length = self.length.wrapping_add(bytes.len());

		if self.ntail > 0 {
			let needed = 8 - self.ntail;
			if bytes.len() < needed {
				for &b in bytes {
					self.tail |= (b as u64) << (self.ntail * 8);
					self.ntail += 1;
				}
				return;
			}
			for &b in &bytes[..needed] {
				self.tail |= (b as u64) << (self.ntail * 8);
				self.ntail += 1;
			}
			let block = self.tail;
			self.tail = 0;
			self.ntail = 0;
			self.compress(block);
			bytes = &bytes[needed..];
		}

		let (chunks, remainder) = bytes.as_chunks::<8>();
		for chunk in chunks {
			self.compress(u64::from_le_bytes(*chunk));
		}

		for &b in remainder {
			self.tail |= (b as u64) << (self.ntail * 8);
			self.ntail += 1;
		}
	}

	#[inline]
	pub fn write_bool(&mut self, value: bool) {
		self.write_u8(u8::from(value));
	}

	#[inline]
	pub fn write_u8(&mut self, value: u8) {
		self.write_bytes(&[value]);
	}

	#[inline]
	pub fn write_u16(&mut self, value: u16) {
		self.write_bytes(&value.to_le_bytes());
	}

	#[inline]
	pub fn write_u32(&mut self, value: u32) {
		self.write_bytes(&value.to_le_bytes());
	}

	#[inline]
	pub fn write_u64(&mut self, value: u64) {
		self.write_bytes(&value.to_le_bytes());
	}

	#[inline]
	pub fn write_u128(&mut self, value: u128) {
		self.write_bytes(&value.to_le_bytes());
	}

	#[inline]
	pub fn write_i8(&mut self, value: i8) {
		self.write_bytes(&value.to_le_bytes());
	}

	#[inline]
	pub fn write_i16(&mut self, value: i16) {
		self.write_bytes(&value.to_le_bytes());
	}

	#[inline]
	pub fn write_i32(&mut self, value: i32) {
		self.write_bytes(&value.to_le_bytes());
	}

	#[inline]
	pub fn write_i64(&mut self, value: i64) {
		self.write_bytes(&value.to_le_bytes());
	}

	#[inline]
	pub fn write_i128(&mut self, value: i128) {
		self.write_bytes(&value.to_le_bytes());
	}

	/// Encodes a length as a fixed 64-bit little-endian integer so 32-bit and
	/// 64-bit targets produce identical hashes.
	#[inline]
	pub fn write_len(&mut self, len: usize) {
		self.write_u64(len as u64);
	}

	/// Encodes an enum variant tag explicitly.
	#[inline]
	pub fn write_discriminant(&mut self, tag: u8) {
		self.write_u8(tag);
	}

	/// Length-prefixed UTF-8 string encoding.
	#[inline]
	pub fn write_str(&mut self, s: &str) {
		self.write_len(s.len());
		self.write_bytes(s.as_bytes());
	}

	pub fn finish(mut self) -> Fingerprint {
		let b = ((self.length as u64 & 0xff) << 56) | self.tail;
		self.compress(b);

		self.v2 ^= 0xee;
		self.sip_round();
		self.sip_round();
		self.sip_round();
		let h0 = self.v0 ^ self.v1 ^ self.v2 ^ self.v3;

		self.v1 ^= 0xdd;
		self.sip_round();
		self.sip_round();
		self.sip_round();
		let h1 = self.v0 ^ self.v1 ^ self.v2 ^ self.v3;

		Fingerprint(h0, h1)
	}
}

/// Deterministic, cross-run stable hashing for incremental query outputs and
/// keys.
pub trait StableHash {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	);
}

impl StableHash for bool {
	#[inline]
	fn stable_hash(
		&self,
		_ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		hasher.write_bool(*self);
	}
}

impl StableHash for u8 {
	#[inline]
	fn stable_hash(
		&self,
		_ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		hasher.write_u8(*self);
	}
}

impl StableHash for u16 {
	#[inline]
	fn stable_hash(
		&self,
		_ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		hasher.write_u16(*self);
	}
}

impl StableHash for u32 {
	#[inline]
	fn stable_hash(
		&self,
		_ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		hasher.write_u32(*self);
	}
}

impl StableHash for u64 {
	#[inline]
	fn stable_hash(
		&self,
		_ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		hasher.write_u64(*self);
	}
}

impl StableHash for u128 {
	#[inline]
	fn stable_hash(
		&self,
		_ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		hasher.write_u128(*self);
	}
}

impl StableHash for i8 {
	#[inline]
	fn stable_hash(
		&self,
		_ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		hasher.write_i8(*self);
	}
}

impl StableHash for i16 {
	#[inline]
	fn stable_hash(
		&self,
		_ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		hasher.write_i16(*self);
	}
}

impl StableHash for i32 {
	#[inline]
	fn stable_hash(
		&self,
		_ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		hasher.write_i32(*self);
	}
}

impl StableHash for i64 {
	#[inline]
	fn stable_hash(
		&self,
		_ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		hasher.write_i64(*self);
	}
}

impl StableHash for i128 {
	#[inline]
	fn stable_hash(
		&self,
		_ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		hasher.write_i128(*self);
	}
}

impl StableHash for usize {
	#[inline]
	fn stable_hash(
		&self,
		_ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		hasher.write_len(*self);
	}
}

impl StableHash for isize {
	#[inline]
	fn stable_hash(
		&self,
		_ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		hasher.write_i64(*self as i64);
	}
}

impl StableHash for char {
	#[inline]
	fn stable_hash(
		&self,
		_ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		hasher.write_u32(*self as u32);
	}
}

impl StableHash for str {
	#[inline]
	fn stable_hash(
		&self,
		_ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		hasher.write_str(self);
	}
}

impl StableHash for String {
	#[inline]
	fn stable_hash(
		&self,
		_ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		hasher.write_str(self);
	}
}

impl StableHash for Fingerprint {
	#[inline]
	fn stable_hash(
		&self,
		_ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		hasher.write_u64(self.0);
		hasher.write_u64(self.1);
	}
}

impl StableHash for SymbolU32 {
	#[inline]
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		let text = ctx.strings.resolve(*self).expect(
			"SymbolU32 must belong to the StableHashingContext interner",
		);
		hasher.write_str(text);
	}
}

impl<T: StableHash + ?Sized> StableHash for &T {
	#[inline]
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		(**self).stable_hash(ctx, hasher);
	}
}

impl<T: StableHash + ?Sized> StableHash for Box<T> {
	#[inline]
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		(**self).stable_hash(ctx, hasher);
	}
}

impl<T: StableHash> StableHash for [T] {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		hasher.write_len(self.len());
		for item in self {
			item.stable_hash(ctx, hasher);
		}
	}
}

impl<T: StableHash> StableHash for Vec<T> {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.as_slice().stable_hash(ctx, hasher);
	}
}

impl<T: StableHash> StableHash for Option<T> {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		match self {
			None => hasher.write_discriminant(0),
			Some(value) => {
				hasher.write_discriminant(1);
				value.stable_hash(ctx, hasher);
			}
		}
	}
}

impl<A: StableHash, B: StableHash> StableHash for (A, B) {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.0.stable_hash(ctx, hasher);
		self.1.stable_hash(ctx, hasher);
	}
}

impl<A: StableHash, B: StableHash, C: StableHash> StableHash for (A, B, C) {
	fn stable_hash(
		&self,
		ctx: &StableHashingContext<'_>,
		hasher: &mut StableHasher,
	) {
		self.0.stable_hash(ctx, hasher);
		self.1.stable_hash(ctx, hasher);
		self.2.stable_hash(ctx, hasher);
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::symbols::Keyword;

	#[test]
	fn siphash_1_3_128_streaming_matches_oneshot() {
		let input: Vec<u8> = (0u8..64).collect();
		let expected = Fingerprint::hash_bytes(&input);

		for chunk_size in [1, 2, 3, 5, 7, 8, 9, 13, 16, 31] {
			let mut hasher = StableHasher::new();
			for chunk in input.chunks(chunk_size) {
				hasher.write_bytes(chunk);
			}
			assert_eq!(
				hasher.finish(),
				expected,
				"chunk_size={chunk_size} diverged from oneshot"
			);
		}
	}

	#[test]
	fn siphash_1_3_128_pinned_vectors() {
		// Pinned SipHash-1-3-128 vectors (key 00..0f) to catch any accidental
		// algorithm or endianness drift across targets/refactors.
		let k0 = u64::from_le_bytes([0, 1, 2, 3, 4, 5, 6, 7]);
		let k1 = u64::from_le_bytes([8, 9, 10, 11, 12, 13, 14, 15]);

		let h_empty = StableHasher::new_with_keys(k0, k1).finish();
		assert_eq!(
			h_empty.to_le_bytes(),
			[
				0xe7, 0x7e, 0xbc, 0xb2, 0x27, 0x88, 0xa5, 0xbe, 0xfd, 0x62,
				0xdb, 0x6a, 0xdd, 0x30, 0x30, 0x01,
			]
		);

		let mut hasher = StableHasher::new_with_keys(k0, k1);
		let msg: [u8; 15] = std::array::from_fn(|i| i as u8);
		hasher.write_bytes(&msg);
		let h_15 = hasher.finish();
		assert_ne!(h_15, h_empty);
		assert_eq!(h_15, {
			let mut oneshot = StableHasher::new_with_keys(k0, k1);
			oneshot.write_bytes(&msg);
			oneshot.finish()
		});
	}

	#[test]
	fn symbol_hash_is_independent_of_interner_insertion_order() {
		let mut strings_a = Keyword::create_interner();
		let _ = strings_a.get_or_intern("alpha");
		let foo_a = strings_a.get_or_intern("foo");
		let bar_a = strings_a.get_or_intern("bar");

		let mut strings_b = Keyword::create_interner();
		let _ = strings_b.get_or_intern("zzz");
		let _ = strings_b.get_or_intern("yyy");
		let _ = strings_b.get_or_intern("xxx");
		let bar_b = strings_b.get_or_intern("bar");
		let foo_b = strings_b.get_or_intern("foo");

		// Raw symbol indices intentionally differ:
		assert_ne!(foo_a, foo_b);
		assert_ne!(bar_a, bar_b);

		let pkgs = PackageInterner::new();
		let files = FileInterner::new();
		let defs = DefInterner::new();
		let types = TypeInterner::new();
		let ctx_a =
			StableHashingContext::new(&strings_a, &pkgs, &files, &defs, &types);
		let ctx_b =
			StableHashingContext::new(&strings_b, &pkgs, &files, &defs, &types);

		assert_eq!(
			fingerprint_of(&(foo_a, bar_a), &ctx_a),
			fingerprint_of(&(foo_b, bar_b), &ctx_b)
		);
		assert_ne!(
			fingerprint_of(&(foo_a, bar_a), &ctx_a),
			fingerprint_of(&(bar_b, foo_b), &ctx_b)
		);
	}

	#[test]
	fn slices_and_strings_are_length_prefixed() {
		let strings = Keyword::create_interner();
		let pkgs = PackageInterner::new();
		let files = FileInterner::new();
		let defs = DefInterner::new();
		let types = TypeInterner::new();
		let ctx =
			StableHashingContext::new(&strings, &pkgs, &files, &defs, &types);

		assert_ne!(
			fingerprint_of(&("ab", "c"), &ctx),
			fingerprint_of(&("a", "bc"), &ctx)
		);
		assert_ne!(
			fingerprint_of(&(vec![1u32, 2], vec![3u32]), &ctx),
			fingerprint_of(&(vec![1u32], vec![2u32, 3]), &ctx)
		);
	}

	#[test]
	fn option_discriminants_distinguish_none_from_some() {
		let strings = Keyword::create_interner();
		let pkgs = PackageInterner::new();
		let files = FileInterner::new();
		let defs = DefInterner::new();
		let types = TypeInterner::new();
		let ctx =
			StableHashingContext::new(&strings, &pkgs, &files, &defs, &types);

		assert_ne!(
			fingerprint_of(&Option::<u32>::None, &ctx),
			fingerprint_of(&Some(0u32), &ctx)
		);
	}

	#[test]
	fn fingerprint_combine_and_bytes_roundtrip() {
		let a = Fingerprint::hash_bytes(b"first");
		let b = Fingerprint::hash_bytes(b"second");

		assert_ne!(a.combine(b), b.combine(a));
		assert_eq!(a.combine_commutative(b), b.combine_commutative(a));
		assert_eq!(Fingerprint::from_le_bytes(a.to_le_bytes()), a);
	}
}
