//! Index newtypes for the compiler's side tables.

/// Declares a `u32` newtype used as an index into one of the compiler's side
/// tables, with the conversions every such index needs.
///
/// Wrapping these instead of passing bare `u32`s is what stops one table's
/// index being used against another, such as a function ID indexing a local
/// table instead of the function table.
///
/// The index is stored as `index ^ u32::MAX` in a `NonZeroU32`, so `u32::MAX`
/// is the one index that cannot exist and `Option<Index>` is as small as the
/// index itself. Index 0 stays valid, and the encoding costs one XOR.
macro_rules! index_newtype {
	($(#[$meta:meta])* $name:ident) => {
		$(#[$meta])*
		#[derive(Clone, Copy, PartialEq, Eq, Hash)]
		pub struct $name(::std::num::NonZeroU32);

		impl $name {
			#[inline]
			pub const fn new(index: u32) -> Self {
				match ::std::num::NonZeroU32::new(index ^ u32::MAX) {
					Some(bits) => Self(bits),
					None => panic!("`u32::MAX` is not an index"),
				}
			}

			#[inline]
			const fn index(self) -> u32 {
				self.0.get() ^ u32::MAX
			}
		}

		impl ::std::fmt::Debug for $name {
			fn fmt(&self, f: &mut ::std::fmt::Formatter<'_>) -> ::std::fmt::Result {
				f.debug_tuple(stringify!($name)).field(&self.index()).finish()
			}
		}

		#[cfg(any(debug_assertions, test))]
		impl serde::Serialize for $name {
			fn serialize<S: serde::Serializer>(
				&self,
				serializer: S,
			) -> Result<S::Ok, S::Error> {
				serializer.serialize_newtype_struct(stringify!($name), &self.index())
			}
		}

		#[cfg(test)]
		impl PartialOrd for $name {
			fn partial_cmp(&self, other: &Self) -> Option<::std::cmp::Ordering> {
				Some(self.cmp(other))
			}
		}

		#[cfg(test)]
		impl Ord for $name {
			fn cmp(&self, other: &Self) -> ::std::cmp::Ordering {
				self.index().cmp(&other.index())
			}
		}

		impl From<$name> for u32 {
			#[inline]
			fn from(index: $name) -> Self {
				index.index()
			}
		}

		impl From<$name> for usize {
			#[inline]
			fn from(index: $name) -> Self {
				index.index() as usize
			}
		}
	};
}

pub(crate) use index_newtype;

#[cfg(test)]
mod tests {
	index_newtype!(TestIdx);

	#[test]
	fn an_absent_index_costs_nothing() {
		assert_eq!(size_of::<Option<TestIdx>>(), size_of::<TestIdx>());
		assert_eq!(size_of::<TestIdx>(), size_of::<u32>());
	}

	#[test]
	fn an_index_round_trips_and_keeps_its_order() {
		for index in [0, 1, 7, u32::MAX - 1] {
			assert_eq!(u32::from(TestIdx::new(index)), index);
		}
		assert!(TestIdx::new(0) < TestIdx::new(1));
		assert_eq!(format!("{:?}", TestIdx::new(3)), "TestIdx(3)");
	}
}
