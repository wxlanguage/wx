# Places, access, and ownership

How a use of a place affects the names it is written through, and where
write permission comes from today and under a future ownership model. The
first part describes the compiler's behavior; the second is a design
direction, not yet implemented.

## Two kinds of storage

- **A name's own storage.** A local, a parameter, or a field of a value
  lives in Wasm locals (one or more, once flattened). Writing it is a
  `local.set`.
- **Memory reached through a pointer.** Bytes in a linear memory, at an
  address that a pointer value holds. Writing them is a store
  (`i32.store` …) into that memory; no local changes.

## What each step of a place does

A place such as `s.pointer.value` is a sequence of steps from a name:

| Step | Wasm | Where it leads |
|---|---|---|
| field `.inner`, of a struct or an enum | a sub-range of the same locals, or a constant offset in the same memory | stays in the same storage |
| element `[i]` of an array place | an offset in the same storage | stays in the same storage |
| pointer step: `p.*`, or implicitly `p.field`, `s[i]` on a pointer | `local.get` of the pointer, then the address it holds, in its memory | leaves the name's storage; the pointer is only read |

## The access rule

The use (read, write, read-modify-write, address) acts on the location the
place ends at. A name in the place is accessed that way only if that
location is still inside its storage: no step between the name and the end
leaves it. A name the place leaves is only read: its value was used to go
further, and it did not change.

```wx
s.inner.value = n;    // s, inner, value: Write   (local.set on s's locals)
p.inner.value = n;    // p: Read                  (local.get $p; i32.store offset=…)
                      // inner, value: Write      (that memory changed)
s.pointer.value += n; // s, pointer: Read; value: ReadWrite
p.data[i][j] = 1;     // p, data: Read            (data[i] is a pointer read from memory)
e.repr = x;           // e, repr: Write; rejected: a repr is never `mut`
```

This rule decides what needs `mut`: every name a write changes. A local
changes exactly when an assignment to a value (`=`, `op=`) has a target
whose field chain starts at it; a write through a pointer is a `Store` into
memory and only reads the local. `p.x = 1` needs no `local mut p`. A field
changes when it is on the write's way up to the pointer it goes through,
or up to its root local:

```wx
struct Inner(mut value: u32, id: u32);
struct Outer(mut inner: Inner, ptr: heap::*Inner);

o.inner.value = n;  // o: local mut; inner, value: mut
o.inner.id = n;     // rejected: `id` is not `mut`
o.ptr.value = n;    // o, ptr: only read; value: mut
o.inner = Inner(1, 2); // inner: mut; Inner's fields: replaced, not changed
p.* = Inner(1, 2);  // p: exclusive; no field changes
```

A field without `mut` is set when its value is built and never changed in
place; replacing the whole value builds a new one. That makes a struct
immutable by its declaration alone, without getters. Whether a field may be
written follows its visibility: anyone who can name it can write it if it
is `mut`.

The checker requires `mut` by this rule (`check_assignable` for a value,
`check_place_writable` for a place). The `unnecessary_mutability` and
`unused_variable` lints read the same rule from the checked bodies
(`wx-lint`): `mut` on a local never assigned, and on a private field no
body of the package writes in place. A public field may be written by
another package, so it is not reported.

The name resolution table records what each name means, not how it is
used. The language server marks a local or field declared `mut` wherever
it is named, as rust-analyzer does, rather than each write.

## Permission is separate

The access rule says which names a write changes, and so which need `mut`;
the pointer a place is reached through is a separate permission. Today it
must be exclusive (the ownership of `PlaceKind::Deref`, checked by
`check_place_writable`), whatever the pointer was read from:

```wx
struct Inner(mut value: u32);
struct Outer(inner: heap::*Inner);               // * exclusive
func f(p: heap::&Outer) { p.inner.value = 1; }   // & shared: accepted today
```

That is consistent while nothing enforces that an exclusive pointer is
unique: "exclusive" is a permission tag, not a guarantee.

## Direction: exclusive pointers that are unique

Ownership and linear types need an exclusive pointer to be the only way to
reach its memory. Then, as in Rust, everything reached through a shared
pointer is read-only, including what an exclusive pointer stored behind it
points at. This follows from uniqueness: if a shared, copyable path could
write through an exclusive pointer, every copy of that path could.

Three rules, which only work together:

1. **Writing.** A pointer step gives a writable place only if the pointer is
   exclusive and the place it is read from is writable.
2. **Loading.** Reading an exclusive pointer out of a read-only place gives
   at most a shared pointer (or is an error). Otherwise `local q = p.inner;`
   copies it into a local and writes through it, bypassing rule 1.
3. **Copying.** Exclusive pointers are not freely copied: affine (used at
   most once) or linear (exactly once), with reborrowing for temporary use.
   Otherwise two copies of one exclusive pointer exist and rules 1–2 protect
   nothing.

Rust has all three: `&mut` is not `Copy`, a `&mut` read through `&` gives a
`&`, and writing needs a unique path. Rust's ownership is affine; linear
types are stricter about consuming values, but the borrowing side is the
same.

The three are introduced together, as the start of ownership work, not rule
1 alone: on its own it is bypassed by 2 and 3, and it rejects code accepted
today (the example above), so examples are revisited then.

A borrow checker classifies uses (shared, exclusive, move) from the checked
body: deref places and their `mutable`, stores, loads, moves. It does not
read the resolution table: an exclusive use of `s.pointer` is not a write of
`s`, and recording it as one would mislead `unnecessary_mutability`.

## Interior mutability: globals

A `global mut` is already written through a shared handle: its name is a
handle value (`g.set(value)` through `GlobalMut`, never `g = …`), and anyone
who can name it can write it. That is interior mutability, and it is
compatible with uniqueness for the reason Rust's `Cell` is: no pointer can
reach its storage. A Wasm global is not in linear memory and has no address;
`global.get` and `global.set` move whole values, and there is no `g.&`. So a
write through the handle cannot invalidate anyone's pointer.

An interior-mutable type for memory would follow the same principle: values
in and out, never a pointer into it.

### `Cell` in memory (proposed 2026-12-16)

Not implemented. Motivated by allocators under borrow bindings
(`notes/borrow-bindings.md`):

| Allocator | Its results name | Interior mutability |
|---|---|---|
| static, state in a `global mut` (`examples/bump_allocator`) | nothing, or the memory item | the global already is a cell |
| passed by `&mut`, results owned (`alloc_slots(&mut alloc, n)` in `examples/aoc2026_day01`) | nothing | none, but nothing ties the results to the allocator |
| an arena value whose results borrow it (`&{a} M::*T`), allocated from again | the arena | needed: `alloc(&self)` changes state behind a shared borrow |

The third is what keeps borrows into an arena checked, including a struct
that owns its arena and borrows into it (self-relative origins). Rust's
`typed_arena` and `bumpalo` take the same route.

`Cell<T>` is the memory counterpart of `global mut`:

- **Values in and out only**: `get` for `Copy` values, `set`, `replace`,
  `take`. No borrow into the cell is ever created, which is what makes it
  sound.
- **Memory only.** A shared borrow of a stack value is lowered as a copy,
  which is sound because the origin is frozen. A cell on the stack would
  break that: the callee's `set` changes its copy and the caller never sees
  the write, and with no shadow stack there is no address to pass instead.
  So `Cell<T>` is not a `StackValue`; it lives behind an `M::*` (or is a
  global). Rust has no such rule because `&T` is always an address.
- **One compiler hook**, the role of Rust's `UnsafeCell`: the cell's interior
  may be written through a shared borrow. Today a write through a deref with a
  shared root is rejected (`is_place_writable` in `tir/ownership.rs`); the
  loan check skips the cell's interior, and a shared loan still freezes
  everything else.
- **One thread.** Under shared memory and Wasm threads a cell needs to be kept
  to one thread (Rust's `!Sync`); WX has no `Send`/`Sync` yet. Same issue as
  shared globals below.

With it, an arena is a library type:

```wx
func alloc<T>(&self: M::*Arena) -> &{self} M::*T;   // bump state in a Cell
```

The static global allocator stays as it is.

Rejected: an origin that only blocks destroying the allocator, not `&mut`
access to it, so that `alloc(&mut self)` results can name it without a cell.
It is a new mode, and every `&mut self` method of the allocator must then
promise not to reclaim memory already handed out: the same trust as a
`Cell`-based arena, with more language.

**Known hole:** `reset()` in `examples/bump_allocator` rewinds the bump pointer
while `heap::*T` values may be live; nothing ties them to the allocator, so
no check can object. The global allocator should have no reset (Rust's
global allocator has none). Resettable allocators are arena values: their
results name the arena, and `reset` consumes it or takes `&mut`, which
conflicts with live results.

## Open questions

- What loading an exclusive pointer from a read-only place gives: a shared
  copy (Rust's reborrow) or an error.
- A global holding a non-copyable value (an exclusive pointer under rule 3):
  `get` would duplicate it. Restrict globals to copyable types, or make
  reading take the value and replace it (`Cell::take`/`Cell::replace`).
- Shared globals under the threads proposal need atomics, as Rust's
  thread-shared statics need `Atomic*` or a lock.
- Reinterpreting memory across memories stays possible behind the planned
  unsafe effect, outside these rules.
