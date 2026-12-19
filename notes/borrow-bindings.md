# Borrow bindings: borrowing as a binding mode

Status: partly implemented, updated 2026-12-16. "Implemented" describes the
rules the compiler enforces today (`tir/ownership.rs`, lowering in
`tir/lower.rs`) and the alternatives rejected on the way. "Design" is the
2026-12-04 design this started from: where the two differ, "Implemented"
wins, and the difference is marked in place. "Open" lists what is not decided
or not built.

Related: `notes/places-access-and-ownership.md` (the access rule, `mut`, and
the three rules exclusive pointers need), `notes/constant-data.md` (literals
are deduplicated static data), `notes/variants.md` (variant items, needed for
grouping borrows), `notes/wit-components.md` (`own<R>` / `borrow<R>`).
Earlier ownership discussions: `devlog/2026-08-11-ownership-*` and
`devlog/2026-08-16-pointer-reference-split-design.md`.

## Goal

The guarantees Rust's borrow checker gives within one thread (no dangling
borrows, aliasing XOR mutation, no iterator invalidation), with rules that are
simpler to reason about and to implement, a compile-time-only borrow concept,
and a lowering to Wasm that can be read off the source.

## Implemented

Everything here is checked at compile time; nothing about a borrow exists at
run time.

### Syntax

| Written | Meaning |
|---|---|
| `&x`, `&mut x` | borrow the place `x` as a value: a field, a local, `p.*` |
| `x.&`, `x.&mut` | address borrow: the address of a place in memory, an `M::*T` |
| `func f(&x: T)`, `func f(&mut x: T)` | a parameter that borrows |
| `local x`, `local mut x` | an owned binding; `mut` allows assignment |
| `local &x`, `local &mut x` | a binding whose value is a borrow (required for one) |

The prefix form replaced the postfix `.&` of the design for value borrows;
postfix stays for address borrows, where the result is a pointer.

### The mode describes the value; its type describes what it depends on

> Changed and implemented 2026-12-16: a local's mode was optional
> and came from its value, like a type annotation, so `local a = "abc"` looked
> owned but could not be used as owned. See "Undeclared holders" under
> "Rejected alternatives" below.

A binding's mode is written on it (`&mut x` on a parameter, `local &mut r`),
and it says what the **value itself** is:

- **A value that is a borrow needs a borrowed binding.** `local &a = "abc"`,
  `local &rest = s.subslice(1, 2)`, `local &mut r = &mut a`. Writing
  `local a = "abc"` is the ownership mismatch it would be at an owned
  parameter (E2131: "expected `mem::*[u8]`, found `&{static} mem::*[u8]`",
  "declare it `&a`"): an undeclared local is an owned slot.
- **A value that contains borrows is owned.** `local args = (&a, &mut b)`
  is an owned tuple; what it depends on belongs to its type,
  `(&{a} i32, &mut{b} i32)`, as `Encoder{ buf = &mut buf }` is an owned
  `Encoder<&mut{buf}>` (5.2). It moves, and `call(args)` consumes it; it
  cannot outlive `a` or `b`.
- **A borrow inside a value is reached by destructuring**, since there is no
  positional access, and that is where its mode is written again:
  `local (&x, &mut y) = args`. A borrow is marked wherever a name gives
  access to it.

The same applies to every binding: `local`s, destructured elements, loop
states, and (5.3 on) pattern bindings. A mode written on a binding is checked
against its value as a parameter's is against its argument (E2131). A binding
whose mode does not match holds nothing, so it is reported once.

Why this, and not a mode inferred from the value:

- **The declaration decides what a name may do.** With an inferred mode, the
  value decided it for shared borrows: `local a = "abc"` was declared like an
  owned local but could not be passed to an owned parameter, stored or
  returned.
- **A name passes bare the mode it is declared with,** so `reads(a)` with
  `local &a`, where the inferred holder had to be passed as `reads(&a)`, which
  reads as a borrow of a borrow.
- **A function changing its result from owned to `&{p}` shows at every
  `local x = f(..)`,** as a parameter changing its mode shows at every call.
- **The mark sits where `mut` does:** `mut` is not inferred from later
  assignments either.
- **Tuples need no exception:** the dependencies of a compound value belong
  to its type (until 5.2 puts them there, the checker keeps them in its
  compound slot).

Decided:

- **Pattern bindings (5.3): explicit** (decided 2026-12-16). `match opt {
  Some(&x) => … }` over a value holding a borrow; `Some(x)` is the mismatch.
  Rust infers these ("default binding modes", RFC 2005) and the inference is
  a known source of confusion.
- **No moves between bindings** (decided 2026-12-16). `local q = r` with
  `r` declared `&mut` is a mismatch, as at an owned parameter: the value is
  a `&mut` borrow and `q` is declared owned. `local &mut q = r` reborrows,
  and it allows every use a move did: `r` is blocked while `q` is live and
  usable again after, which a move only forbids. "`r` is never used again"
  is a lint's concern. A `&mut` borrow moves only where it is handed over:
  into a tuple or struct, a call, a loop state, or the function's result.

The declaration decides what may be done **through the name**, whatever the
binding holds:

| Binding | Assign (`=`, `+=`) | Pass to `&mut` | Pass to `&` |
|---|---|---|---|
| `local x` (owned) | no | no | `f(&x)` |
| `local mut x` | yes | `f(&mut x)` | `f(&x)` |
| `local &x` | no | no | `f(x)` |
| `local &mut x`, param `&mut x` | yes | `f(x)` | `f(&x)` |

- **A name passes bare only the mode it is declared with.** `inc(r)` with
  `r` declared `&mut` lends its borrow and keeps it (the type checker writes
  it `&mut r`); `look(r)` to a `&` parameter is a mismatch, written
  `look(&r)`. So a callee that changes its parameter's mode shows at every
  call. A written mode at a call must match the parameter exactly:
  `look(&mut a)` is a mismatch too, with no weakening from `&mut` to `&`.
- A temporary or a literal given where `&` is expected is borrowed
  implicitly: `look(1 + 2)`.
- **A shared borrow of a `Copy` stack value is the value itself** (decided
  and implemented 2026-12-17). It lowers to a copy, and neither side can
  observe the difference, so the `&` would say nothing. The model for a
  copy is `Clone::clone(&self) -> Self`, which takes a shared read and
  gives an owned value: wherever an owned slot (a result, an owned binding
  or parameter, a field, a memory store) gets a shared read of a `Copy`
  value, it gets a copy, as if `clone` were applied. That is the meaning,
  not the lowering: no call is made, a `Copy` value's bits are used again
  (a second `local.get`), as "`Clone` and `Copy`" says. The read may be a
  name passed bare (`local b: u32 = r` with `local &r = &a`,
  `take(r)`), an owned name, or `&x` written (`-> u32 { &x }`,
  `take(&p)`, `local y: u32 = &x`): `&x` there is the read the copy takes
  anyway, redundant, which the redundant-borrow lint reports. The copy owns
  its value, so `x` is not borrowed by `y`; a binding declared `&` keeps
  the loan, and `x` stays frozen while it is live. In the other direction
  `look(a)` lends an owned `a: u32` to a `&` parameter with no marker: a
  shared read of a `Copy` value needs none. Not for `&mut`, which stays
  marked both ways (`look(x)` with `&mut x` is a mismatch, written
  `look(&x)`), and not for an address: a `&{s} M::*T` copied into an owned
  slot would launder the borrow. A tuple's elements are no owned slots: a
  tuple holding `&x` holds the borrow. A callee changing a `Copy` parameter
  between owned and `&` no longer shows at its calls, which is harmless for
  the same reason. Method receivers are borrowed by the method's
  declared mode: `c.add(2)`.
- A borrowed binding cannot also be `mut` ("write `&mut` in place of
  `mut`").

Rejected alternatives:

- **`&mut x += 1`**, marking each write instead of the declaration: one more
  way to say the same thing, a special form only borrow bindings need, and an
  invitation to write to temporaries (`&mut make() += 1`). One mark at the
  declaration covers every write in the body; a mark at the call covers what
  crosses a function boundary.
- **Weakening `&mut` to `&` implicitly**, as Rust does: `look(r)` would keep
  compiling when `look` starts to take `&mut`, and the call would silently
  start to mutate.
- **Undeclared holders** (superseded 2026-12-16): `local r = &mut a` held the
  borrow as an immutable local that could be read (`look(&r)`) or moved but
  not assign or lend ("declare it `&mut r`"). Replaced by the rule above, for
  the reasons given there.
- **Undeclared holders lending** (`inc(r)` with `local r = &mut a`): a binding
  that looks owned and immutable would mutate.

### One holder per `&mut` borrow

A `&mut` borrow moves when it is handed over: put in a tuple or struct,
passed as part of one, given to a loop state, or returned. Given to another
name declared `&mut` (a `local`, a `match` arm) it is reborrowed instead. Reading
the holder (`r + 1`) does not move it. One call cannot get two names for one
place: `swap(r, r)` and `add(r, &r)` give E2130.

This rule belongs to stack borrows, where a local `&mut` binding is another
name for its place. Address borrows with origins in their types will relax
it: several values may name one `&mut{x}` origin when a trusted splitter made
them (see "Containers of borrows" in the design).

A declared `&mut` name given to a binding declared `&mut` is a reborrow, as
at a call: `local &mut q = r` leaves `r` usable once `q` is done (and E2130
while `q` is live). `local q = r` was a move of the borrow while modes were
inferred; under the rule above it is a mismatch (see "No moves between
bindings").

### Joins: branches must give the same borrow

A borrow is checked like a second type. Where control flow joins (the arms of
`if` and `match`, the `break` values of one target, a loop state's entry and
every `continue`), every path must give the same borrow: the same mode of the
same static place, compared as paths (same root binding, same fields), or
all owned. Otherwise E2131 ("`if` branches borrow different places"), with
each path labelled, like a type mismatch. A path that does not finish
(`return`, `break`, a trap) does not count.

`if (c) { &mut s.a } else { &mut s.b }` is rejected: one root, two places,
and a write-back needs one target. A runtime index is never equal to another
place.

A borrow cannot leave the `block`, loop or `match` arm that declares its
origin (E2132); a function cannot return a borrow at all.

### Moves and loops

A non-`Copy` value is used once (E2129). A loop body is checked once: every
iteration starts from the state the loop was entered with, and each path that
starts the next iteration (a `continue`, the end of the body) must give that
state back: an outer local initialized on entry and moved on such a path is
reported at the move, with the loop head labelled. Moving it and assigning it
again in the same iteration is fine, as is moving it on a path that `break`s.
This rejects one case flow analysis would accept, a live value overwritten
before it is moved again (`loop { t = new(); consume(t); }`), which linearity
rejects anyway.

A `match` moves its subject only if some arm binds a name; patterns that
bind nothing (`_`, constants) read it.

### Liveness

A loan lasts while a live local holds it (last use, not end of scope), or
while it is an argument of the call being evaluated. A place lent shared
cannot be written or lent exclusively; a place lent exclusively cannot be
used at all (E2130).

### Lowering

| Borrow | Lowering |
|---|---|
| `&` of any value | the value |
| `&mut` argument of a stack place | copy in; the callee returns it as an extra result, written back after the call |
| `&mut` argument of a memory place | load, call, store |
| `local &mut r = &mut a` (stack place) | `r` is another name for `a`: every read and write goes to `a` |
| `x.&` / `x.&mut` of a memory place | its address |

Because a local `&mut` binding is a name for its place, it cannot borrow a
place in memory, whose address is computed (E2131: pass `&mut p.*` to the call
directly, or take `.&mut`), and a loop state cannot hold a `&mut` borrow
(E2132: borrow before the loop).

### Copy-out in the type system (decided 2026-12-16)

Implemented, including function types' `Result`. Not yet: converting an
item to a typed `funcref` (no `ref.func` conversion exists); when added, it
takes the item's `Call::Args` and `Call::Result`.

A `&mut` parameter's copy-out is part of the function's real signature, and
the type system says so instead of hiding it. Borrow modes stay a
compile-time convenience at calls whose callee is known; a function used as a
value has its Wasm signature.

**`StackValue::CopyOut`** is what a `&mut` parameter of a type gives back to
the caller. The compiler answers it; it is never written, and it is one of
two types:

| Type | `CopyOut` | The place a `&mut` binding of it borrows |
|---|---|---|
| a pointer `M::*T` | `()` | the memory it points to (`p.*`) |
| any other type | `Self` | the caller's value |
| a type parameter `T` | `T::CopyOut`, known at instantiation | |

For a pointer the binding *is* the reference: writes go through it to
memory, and nothing of the pointer goes back. For any other type the binding
is the borrowed value, and the caller takes it back.

**Assignment.** A `&mut` binding of type `T` may be assigned to (`x = v`,
`x += 1`, `x.a = 3`) only if `T::CopyOut == T` holds in its environment:
assigning writes the borrowed place only when the binding is that place.

- A value: always. This is what `&mut` is for: `mut x` changes the callee's
  copy, `&mut x` the caller's variable.
- A pointer: never; `p = q` would redirect the borrow, not write it.
- A type parameter: not by default, since it may be either; the bound
  `T: StackValue::{ CopyOut == T }` says it is a value. Passing `&mut x` on
  to a call needs no bound: the callee's copy-out is `T::CopyOut` either way.

This one projection decides assignment, the write-back at calls, the lowered
signature and the function's type, so they cannot disagree. (Before, the body
was checked on the generic type and lowering decided per instance:
`set<T>(&mut x: T, v: T) { x = v; }` at a pointer `T` lost the assignment.)

**Function types.** A function with `&mut` parameters has
`Result == (R, C1, …, Cn)::Flat`: the declared result followed by each `&mut`
parameter's `CopyOut`, in order, flattened as the Wasm results are. A
function without `&mut` parameters keeps `Result == R`.

| Function | `Result` |
|---|---|
| `func inc(&mut x: u32) -> u32` | `(u32, u32)` |
| `func push(&mut self: M::*Vec<T>, v: T)` | `()`, as before |
| `func set<T>(&mut x: T, v: T)` | `T::CopyOut` |

The same holds for `funcref` and table types: they are the real
`call_indirect` signatures.

**Calls.** Modes belong to declarations. Where a function is called by its
name (a function item, a method, a trait method through a bound, a generic
function's own declaration), the call uses its modes: `inc(&mut a)` passes `a` and writes
the copy-out back. Where it is called as a value (a local holding its item, `F:
Function::{…}`, a `funcref`, a table), the call is plain: values in, the full
result out. An item held in a local keeps its parameters' names and
positions (`f{ b = 2, a = 1 }`), not their modes.

```wx
func call_mut<F: Function::{ Args == u32, Result == (u32, u32) }>(
    f: F, v: u32,
) -> (u32, u32) {
    f(v)
}

local (r, next) = call_mut(inc, a);
a = next;                              // the write-back, written out
```

`call(inc, a)` with `Result == u32` is a type error, not a lost write. An item
is called one way: `inc(a)` is a mode mismatch, not a raw call; passing it as
a value gives the raw form. Traits keep modes, because they describe
declarations; `Function` describes values.

Rejected: a marker type in the result (`Reborrow<inc>`) that would let calls
through values write back too. It is modes in function types under another
name, a type with meaning the runtime does not have; the plain tuple is the
signature.

### Known gaps

Safe code that is wrongly accepted:

- ~~Function types ignore modes: `inc(&mut x: u32)` satisfies
  `F: Function::{ Args == u32 }`, and a generic caller passes an owned value;
  the write is lost.~~ Fixed by "Copy-out in the type system".
- ~~A generic `&mut x: T` is assigned when the body is checked but not
  copied out when `T` is a pointer.~~ Fixed: assignment, the write-back and
  lowering all read `CopyOut`.
- Overwriting a live non-`Copy` value is silent (linearity). A `&mut` call
  on a temporary (`make().bump()`) drops its write-back the same way; for a
  `Copy` value that is fine and intended (`Digits(n).next()`, the first item
  of a temporary iterator, as in Rust), for a non-`Copy` one it waits for
  `Drop` with linearity.
- Core functions return `.&` addresses as `M::*T`, which can be written
  through (`first()`, `subslice()`, `as_slice()`).

Correct programs that are rejected:

- Disjoint places: `swap(&mut s.a, &mut s.b)` (whole-root origins).
- Modes in field patterns: `local Pair{ &mut a, b } = &mut s` does not parse.

Rough edges: a move inside nested loops is reported once per loop; E2001 for
assignments is reported by the ownership pass, which runs only on bodies
without type errors; hover shows a written mode only.

## Design (2026-12-04)

### A borrow is a binding mode, not a type

```wx
local x = v;          // owns: v is moved (or copied, if Copy)
local mut x = v;      // owns; x's own storage may be reassigned
local x = v.&;        // shared borrow of v: read-only; v is frozen
local x = v.&mut;     // exclusive borrow of v: writes go to v; v is unusable
```

There is no `&T` / `&mut T` pair of reference types. `mut` and the borrow
modes are separate axes: `mut` says which storage a write changes (the access
rule), the mode says whether the binding owns its value or borrows it.

- `v.&mut` is an error unless `v` is writable by the access rule:
  `local mut v`, every field on the way `mut`. Through a pointer, it needs an
  exclusive path to the pointer, not a `mut` pointer binding.
- A borrow binding is not reassignable: `local mut x = v.&` is an error. The
  mutability lives on the source.
- A `&mut` borrow of a place counts as a write to every name on its path at
  the borrow site, so `unnecessary_mutability` sees it.

The modes appear in four positions: bindings, parameters, results and fields.

```wx
func len(&v: Vec<T>) -> u32;                 // borrow, don't consume
func push(&mut self: Vec<T>, x: T);          // exclusive borrow
```

### Syntax: postfix in expressions, before the name in declarations

> Superseded: value borrows are written prefix (`&x`, `&mut x`); postfix
> `.&` / `.&mut` is the address borrow. Locals may declare a mode. See
> "Implemented".

`&` and `&mut` appear in two positions, with one meaning each.

**Expressions borrow with postfix `.&` / `.&mut`**, like `.*`. It is the only
borrow syntax, it chains, and it applies to any place: a local, a field, a
place in memory, a computed value (a temporary).

```wx
f(self.items[i].&mut)
slice_from_parts(chunk[0].&, 64)
write_all(fd, text.&)
local s = make_vec().&.as_slice();
```

A borrow appears only where a binding is initialized: an argument, a
constructor's field, a `local`, a result. Method receivers are borrowed
implicitly by the method's declared mode (`v.len()`, `v.push(x)`). Arguments
are always marked: `f(v)` moves (or copies) `v`, `f(v.&)` leaves it with the
caller. With linear types a reader must see whether a value is consumed.

**Declarations put the mode before the name**, where `mut` goes: parameters
(`&mut self: Vec<T>`). They have no expression to borrow; they say what they
accept. A borrowed field carries its mode in its type (`count: &mut{c}`).

**Locals take the mode from the initializer**: `local b = a.&;`.
Destructuring a borrowed value gives borrowed parts, so patterns never write
`&`; the language server shows the mode on hover:

```wx
local Pair(a, b) = p.&mut;    // a and b are &mut borrows of p's fields
```

**What a borrow gives depends on the binding it initializes.** A borrow of a
place of type `T` initializes a binding of type `T` (a value view), or, if
the place is in memory `M`, a binding of type `M::*T`, which holds its
address. `T` and `M::*T` are different types, so this is never ambiguous;
borrowing a pointer binding itself (`p.&` into an `M::*T` parameter) is the
plain case.

```wx
func set(&mut h: Header);              // wants a value
func set_at(&mut h: M::*Header);       // wants a pointer

set(local_h.&mut);        // a local: copy-in/copy-out
set(p.header.&mut);       // a memory place: load, call, store
set_at(p.header.&mut);    // a memory place into a pointer binding: its address
set_at(local_h.&mut);     // error: a local is in no memory, so it has no address
local hp: M::*Header = p.header.&mut;   // annotate a local to get the pointer
```

Every place can be borrowed; only a place in memory can become an `M::*T`.
That follows from having no shadow stack. `.&mut` returns: it was removed
because an exclusive pointer taken from a place was an untracked second
owner, and now its origin is in its type.

Types write the origin before the content (`&{arr} M::*T`, below); a type is
not chained, so the prefix form stays there.

### Ownership and Copy

- `M::&T` is removed; `M::*T` is the only pointer type. Shared access to
  memory is the `&` mode on an `M::*T`.
- Types are linear by default: a value cannot be duplicated. `Copy` lifts
  that; see "`Clone` and `Copy`" below.
- **Owned vs borrowed** (who destroys the value) is independent of **origin**
  (how long it may live). An owned `M::*[Token<&{src}>]` must be freed, and
  freeing it does not touch the borrows inside; it still cannot outlive
  `src`. `func free(p: M::*T)` knows `p` is owned from its mode alone.

Linearity itself (exactly-once vs at-most-once, `Drop`) is separate work; see
"Open".

### `Clone` and `Copy`

> `Copy` is implemented (`pub trait Copy: StackValue {}` in core). `Clone`
> is designed, not implemented (revised 2026-12-17): a `clone(&self) -> Self`
> taking no allocator, as Rust's, cannot be written for the types that need
> it, since WX has no global allocator. It waits for how containers hold
> their allocator (5.2, `Cell` and arenas); nothing needs it before then.

```wx
pub trait Copy: StackValue {}

// Designed, not in core:
pub trait Clone: StackValue {
    func clone_in<A: Allocator>(&self: Self, &mut alloc: A::Mem::*A) -> Self;
}
```

This is the shape `notes/structural-eq.md` decided for equality, and the
rules carry over from there:

| | Equality | Duplication |
|---|---|---|
| structural, compiler-implemented | `Eq` | `Copy` |
| guarantees | equal exactly when the fields are | the duplicated bits are a valid second value |
| written by users, guarantees nothing | `PartialEq` (`eq`) | `Clone` (`clone_in`) |
| the compiler supplies, for a structural type | `PartialEq`, field by field | `Clone`, bitwise |
| writing the user trait for a structural type | an error | an error |

- **`Copy` has no method.** The compiler duplicates a `Copy` value implicitly
  at every reuse, by using its bits again (a second `local.get`). That is
  acceptable only because it costs nothing and is always valid. A method
  would run user code invisibly at every second use of a variable, and a
  user-written body could not guarantee that duplicating bits is valid.
  `Clone::clone` is still the model for what a copy means (see "A shared
  borrow of a `Copy` stack value is the value itself"), never a call.
- **`Clone` is explicit duplication** with any logic: a `Vec` cannot be
  `Copy`, since its bits hold an owning pointer, but its `clone_in` can
  allocate and copy the elements. The cost shows at the call.
  `clone_in(&self, …) -> Self` is the borrowing form of linear logic's
  `(self) -> (Self, Self)`.
- **The allocator is the call's, and the method is generic over it**, as
  Rust's `Hash::hash<H: Hasher>` is over its hasher: the caller lends an
  allocator for the call, one `&mut` loan, and generic code bounds `T:
  Clone`, not a trait parameter. Allocation stays visible at the call, as
  in `new_in(&mut allocator)` (`lib/wasi`).
- **Open: the memory.** What a value owns lives in a memory its type names,
  so a `Vec<M, T>` can only be cloned by an allocator for `M`. A method
  generic in the trait accepts every allocator, and an impl cannot narrow
  its bounds (trait impl conformance, the E0276-style rule), so either:
  - the trait states the relation: `A: Allocator::{ Mem == Self::Mem }`,
    with `type Mem: Memory` on `Clone`. One memory per clonable type,
    awkward for plain data owning nothing and wrong for a type owning
    parts in two memories; or
  - the trait takes the allocator as a parameter, `CloneIn<A>`, and the
    impl picks the allocators that fit: `impl<M, T, A: Allocator::{ Mem ==
    M }> Vec<M, T>: CloneIn<A>`. Still one impl per trait per type
    constructor.
  Decide with the first generic container, which is the case that tests it.
- **`Copy` is not a subtrait of `Clone`**: a `Copy` type (a primitive, an
  enum, an item) has no allocator to take. The relation runs the other
  way: a `Copy` value is duplicable in every context, so **the compiler
  supplies `clone_in` for every `Copy` type**, ignoring the allocator and
  using the bits again. A written `impl Clone` for a type with `impl Copy`
  is an error: one duplication, never two that disagree. Generic code
  bounded by `T: Clone` accepts every `Copy` type.
- **A container's own `clone()`**, forwarding an allocator it stores, is
  convenience over `clone_in`. It needs a stored allocator handle that
  several values can share: a stored `&mut{arena}` has one holder (5.2),
  and a clone would be a second. So it waits for shareable allocator
  handles (`Cell` and arenas); `examples/vec` stores a raw
  `RawPtr<heap, BumpAllocator>` meanwhile, which the checker does not see.
- **`Clone` needs `StackValue`**, as `PartialEq` does: it returns `Self` by
  value, and a slice cannot be one.

Who is `Copy`:

| Type | `Copy`? |
|---|---|
| integers, floats | by compiler rule |
| an enum | by compiler rule: its values are its constants, which anyone can name, so a non-`Copy` enum would restrict nothing |
| a tuple | by compiler rule, when every element is `Copy` |
| items, `funcref`, a function's item type | by compiler rule |
| a struct or a variant | when it has an empty `impl Copy` |
| a shared borrow `&{x} M::*T` | by compiler rule (decided 2026-12-16) |
| an owned pointer `M::*T`, an exclusive borrow `&mut{x} M::*T` | never |
| a slice, an array | never |

**Shared borrows are `Copy`; owned pointers and exclusive borrows are not.**
An owned `M::*T` must be freed exactly once, so a second copy would be a
second owner. A `&mut{x}` borrow is moved or reborrowed, never duplicated: two
copies would be two writers. A `&{x}` borrow only grants read access to `x`,
which is frozen while any value names it, so a second copy changes nothing:
it is Rust's `&T: Copy`. Without it a container of shared borrows could not
be read without moving its elements out (`words[i]`, see "Containers of
borrows").

Items are `Copy` for the same reason as enums. A memory item has a unique type
(one memory per type): a uniqueness of identity, not of access, since anyone
can name it. Its operations (`grow`, `size_pages`, `size_bytes`) return
numbers, never pointers.

A struct declares `Copy` with an empty impl, as it declares `Eq`:

```wx
struct Errno(pub code: u16);
impl Copy for Errno {}

struct Pair<T>(a: T, b: T);
impl<T: Copy> Copy for Pair<T> {}
```

- A member in the impl is an error.
- Every field must be `Copy` under the impl's bounds. The bounds are written,
  never implied from the fields.
- The condition belongs to the impl, not to the type: `Pair<M::*u8>` is a
  valid type that is not `Copy`.
- `Copy` is a promise, not a fact (structural-eq's "facts are derived,
  promises are declared"): two authors of the same struct may choose
  differently (a capability token with integer fields can be deliberately
  non-`Copy`), and removing `impl Copy` is a breaking change.
- A struct holding an owned pointer or an exclusive borrow is never `Copy`.
  Its author may write `Clone` and decide there what duplication means, as
  they decide whether `PartialEq` means identity or contents. A struct whose
  borrowed fields are all shared can be `Copy` by the ordinary rule: those
  fields are `Copy`.

The one difference from `Eq`: equality runs only where it is asked for (`==`,
a constant pattern), duplication runs implicitly at every reuse. That is why
`Copy` must be a compiler-checked promise and not a method.

Both traits need the same compiler machinery: answering a trait by rule for
integers, enums and tuples (`TraitImplLookup::Builtin`); conformance checks for
an empty impl (no members, every field satisfies the trait under the impl's
bounds); and the compiler supplying the user-level supertrait and rejecting a
written one. Implementing `structural-eq.md` first builds it.

`Clone` is the first item in core that needs a borrow mode. `Copy` comes
before borrow modes (step 3 of "Implementation order"), so it is introduced as
`pub trait Copy {}` and gains `: Clone` when borrow modes land. That is not a
breaking change: every `Copy` type gets its compiler-supplied `Clone` then.

### Origins are static places

A borrow's origin is a place: a root binding followed by static steps
(fields, derefs, globals).

- A runtime index collapses to its container: `arr[i].&` borrows `arr`.
  For memory places this is required, not only simpler: the address carries
  the precision at run time, and borrows of different elements must share a
  type to share a container (see "Containers of borrows").
- Conditional origins are rejected: `if c { a.& } else { b.& }` is not a
  place. There are no origin unions, so no origin subtyping and no variance.
  (Implemented as the join rule: every path must give the same place.)
- A fresh value has no origin: binding it owns it.
- Origins refer to bindings, not names: after `local b = a.&; local a = other;`
  the origin of `b` is still the first `a`.
- The initial implementation borrows whole root bindings: no disjoint
  places. Disjoint fields (static paths, including behind a pointer) and
  disjoint constant indices only accept more programs, so they can be added
  later without breaking code. Disjointness behind a pointer depends on
  exclusive pointers being unique (the three rules in
  `places-access-and-ownership.md`).

### Origins in types

> Syntax decided 2026-12-16: the origin is written in braces after the mode.

`&{place}` in a type is a shared borrow of that place and `&mut{place}` an
exclusive one, with the content type implied; `&{place} Content` names the
content when it differs.

```wx
func first(&arr: M::*[T]) -> &{arr} M::*T;
// sugar for
func first<&arr: M::*[T]>(arr: &{arr}) -> &{arr} M::*T;
// with a body: borrowing the element into an M::*T result gives its address
func first(&arr: M::*[T]) -> &{arr} M::*T { arr[0].& }

func get(&m: Map<K, V>, &k: K) -> &{m} V;   // the key is only read: not an origin
func as_slice(&v: Vec<T>) -> &{v} M::*[T];
func first_mut(&mut arr: M::*[T]) -> &mut{arr} M::*T;
func a_mut(&mut p: Pair) -> &mut{p.a} u32 { &mut p.a }
func a(&mut p: Pair) -> &{p.a} u32 { &p.a }  // weaker than its source
```

The syntax:

- The braces are required for every origin, a single name included:
  `&{arr} M::*T`, never `&arr M::*T`.
- Exactly one place goes inside. `&{a, b}` would be an origin union, which
  does not exist; its diagnostic points to grouping (see "Several sources").
- The place is names only: a root binding, then fields (`&{self.items}`,
  `&{p.next}`), reaching through pointers as field access does in
  expressions. No `.*`, indices or calls; `::` paths belong to the content
  type. (Parsed since 2026-12-16; see "Step 5 in milestones".)
- `&{static}` names static data: literals and `static::<M>` values, in a
  memory's data segment. Shared only (`&mut{static}` is rejected: every use
  reaches the same bytes), and its content is written (no parameter gives
  the short form a type). It is Rust's `&'static T`; see "Static data" under
  5.1 for the rules.
- **An origin stands for the whole value at the place, and for a pointer, the
  memory reached through it as well.** No borrow depends on a pointer's value
  alone: a borrow is a copy of an address, and what it needs is that the
  memory stays valid. So `&{p}` locks `p` and everything reached through it;
  it never locks too little, only, in rare cases, more than needed (a cursor
  re-pointing a borrowed pointer while another borrow of the same bytes is
  live). A step that names only the pointer's storage could be added later
  without breaking code, since `&{p.*}` is rejected today. It is also the
  same for every `T` in a generic body, where whether `T` is a pointer is
  not known.
- `_` is the unnamed origin: `&{_}`, `&mut{_}` (see "Temporaries").
- The braces close the origin before the content type starts, so the form
  with the content implied needs no lookahead (`-> &{p} { … }`). `{` after `&`
  or `&mut` means nothing else, in a type or in an expression (a block is
  written `block { … }`).

Rejected:

- `&arr M::*T`, without delimiters: where the place ends would depend on
  which token can start a type.
- `&[arr] M::*T`: collides with the slice types `[T]` and `[T; N]`.
- `&(arr) M::*T`: reads as a tuple type or a call.

Rules:

- The caller substitutes its argument's place: `first(&v)` has type
  `&{v} M::*T`.
- A result may be weaker than its source (`&mut` parameter, `&` result),
  never stronger.
- A borrow of something created inside the callee is an escape error;
  anything created there is returned owned.
- Generic `T` needs no rule: an origin travels inside `T`
  (`Vec<&{src} Token>`), so `push` needs no annotation.

### Structs with borrowed fields take place parameters

A place parameter is declared like a borrowing parameter, with its mode
before its name (`&s: M::*[T]`), and given in braces like any origin
(`Iter<M, T, &{v}>`).

```wx
struct Iter<M: Memory, T, &s: M::*[T]>(items: &{s}, mut index: M::Size);

impl<M: Memory, T, &s> Iter<M, T, &{s}> {
    func next(&mut self: Self) -> &{s} T;      // borrows the slice: outlives the call
    func peek(&self: Self) -> &{self} T;       // borrows the iterator
}
```

- Several borrowed fields from different places take several parameters.
- Borrowing through a **shared** borrowed field may take that field's
  origin (`next` above). Through an **exclusive** one it can only borrow the
  container: otherwise two exclusive accesses would be live.
- A borrow obtained through a field of `x` can always be presented as a
  borrow of `x`.
- The iterator / lending iterator distinction is just which origin the
  result names.

### Containers of borrows

> Decided 2026-12-16; not implemented. Needs origins in results (step 5).

A borrow type is an ordinary type, so it goes inside a generic `T` like any
other: `Vec<&{src} M::*[u8]>` is Rust's `Vec<&'a [u8]>`.

```wx
func tokenize(&src: M::*[u8], &mut alloc: M::*Bump) -> Vec<&{src} M::*[u8]> {
    local mut out = Vec::new_in(&mut alloc);
    ...
    out.push(src.subslice(start, end));     // : &{src} M::*[u8]
    out
}

local words = tokenize(&text, &mut arena);  // : Vec<&{text} M::*[u8]>
// text is frozen while words is live; arena is free again after the call
```

- Each element is an address; the origin is compile-time only, so the layout
  is that of `Vec<M::*[u8]>`, and origins stay out of monomorphization keys.
- The checking rule needs nothing new: `words`' type names `text`, so `text`
  is lent while `words` is live. `push(&mut self: M::*Vec<T>, v: T)` needs no
  annotation; a value with another origin is a type mismatch.
- Owned and borrowed stay apart: `words` is owned and must be freed; freeing
  it does not touch `text`, and it cannot outlive `text`.
- Memory origins are coarse: elements point at different addresses inside
  `src` but share the type `&{src} M::*[u8]`.
- Reading an element copies it out of its slot, which needs shared borrows to
  be `Copy` (see "`Clone` and `Copy`").

**One holder applies to stack borrows, not to address borrows.** For a stack
borrow, a local `&mut` binding is another name for its place, so a borrow has
one holder (implemented). For an address borrow, several live values naming
`&mut{buf}` do not harm `buf`: it is locked either way. The danger is the
holders aliasing each other, which a coarse origin cannot rule out. So:

- A `&mut{buf}` value is not `Copy`: one cannot be duplicated into two.
- Exclusive borrows cannot be made side by side from the origin:
  `v.push(buf[0].&mut); v.push(buf[1].&mut);` is rejected, since the second
  borrow conflicts with the loan `v` holds.
- Several distinct exclusive borrows of one origin come only from a trusted
  splitter (`split_at_mut`, `iter_mut`, `chunks_mut`), which promises that the
  addresses do not overlap, as `split_at_mut` does in Rust. They are parts of
  the one loan the splitter took.

**Stack origins.** `Vec<&{s} T>` is sound, but each element is a copy of `T`
with `s` frozen. Exclusive borrows of stack data cannot go in a container:
each element would need its own exact write-back path, so its own type, and
nothing at run time tells the elements apart. Put the data in memory, or use
indices.

**Mixed origins** follow "Several sources": one arena as the origin, a
variant element (`Vec<OneOf<&{a}, &{b}, X>>`), or one container per origin.
There is no variance: a `Vec<&{text} …>` accepts exactly `&{text}`; a
parameter typed with `&{_}` accepts any origin.

### Self-relative origins

> Proposed 2026-12-16; not implemented. Needs origins in results and struct
> place parameters (step 5). Prior art: place-based origins proposed for
> Polonius (`&{self.arena}` in a field type), Scala's `this.f.type`.

A field's type may name another field of the same value through `self`. A
struct then owns both an origin and the borrows into it, and needs no place
parameter: its type is closed.

```wx
struct TreeNode<&a: Bump>(children: Vec<&{a} M::*TreeNode<&{a}>>);

struct Graph(
    arena: M::*Bump,
    root: &{self.arena} M::*TreeNode<&{self.arena}>,
);
```

The rules are path substitution:

- **Access** replaces `self` with the path the value was reached through: for
  `g: Graph`, `g.root` has type `&{g.arena} …`. Across calls the same:
  `func walk(&g: Graph)` sees `&{g.arena}` with its own parameter name.
- **Construction moves an origin together with the borrows that name it.**
  Moving a lent place is otherwise an error; moving it into a field of the
  value that also receives the borrows rebases the origin:

  ```wx
  local a = Bump::new_in(...);
  local r = build(&a);                    // r: &{a} M::*TreeNode<&{a}>
  local g = Graph{ arena = a, root = r }; // a becomes self.arena
  ```

  This is the one new rule.
- **Destructuring rebases back**: `local Graph{ arena = a, root = r } = g;`
  gives `r: &{a} …`, an ordinary borrow and its origin.
- **Mutating the origin** is rejected by the checking rule: `g.root`'s type
  names `g.arena`, so that place is lent while `g` is live. It cannot be
  written, and `g.arena` cannot be reassigned or freed through `g`.

**A relative origin has pointer type**: `self.f` where `f` is a pointer (or
deeper), so the borrow is of memory the struct holds a pointer to, never of
the struct's own bytes. Moving a struct (Wasm locals, or a copy within
memory) moves the pointer, never the memory it points to, so the borrows stay
valid. A relative origin on an inline field is rejected: for a stack value it
would only be a frozen copy, and for an inline field in memory it would
dangle after a move. Rust needs `Pin` for this; WX has no addressable stack,
and every address borrow points into linear memory, so the pointer-type
condition is enough.

**The arena cannot grow** while a relative borrow lives: `self.arena` is
lent shared, and `alloc` takes `&mut`. Ways out, most aligned with the model
first:

1. **Build, then freeze.** Build the structure with ordinary borrows, then
   package it; it is read-only afterwards. Covers syntax trees, parsed
   documents and lookup structures.
2. **Branded indices** for growing structures: an index whose type names the
   arena, `Idx<&{self.arena}>`, a `u32` that holds no loan, so the arena
   stays mutable. That is a third kind of mention beside `&` and `&mut`: it
   names a place for identity only. The bounds check stays unless the arena
   is known never to shrink. Useful on its own, without self-relative
   origins.
3. **An arena whose `alloc` takes `&self`**, with its state in a `Cell`
   (`notes/places-access-and-ownership.md`, "`Cell` in memory").

`&mut{self.arena}` in a field is consistent (the struct holds an exclusive
loan on its own memory, locking access through `arena`), but has no known use.

Lowering and monomorphization are unchanged: origins stay compile-time only.

### The checking rule

> A place is lent exactly while some live value's type names it, shared or
> exclusive by the mode in that type.

Loans are read off the types of live values; there is no region inference
and no outlives constraint solving. A lent place cannot be moved, destroyed
or (for an exclusive loan, at all) used. A shared-lent place cannot be
written.

### Lowering

Borrows exist only at compile time. No shadow stack, no hidden allocation.

| Borrow of | Lowering |
|---|---|
| a memory place | its address |
| stack storage, `&` | a copy: never consumed, never written back |
| stack storage, `&mut` | a copy, written back to the origin when the loan ends |

A shared copy is indistinguishable from an alias: the original is frozen and
the copy is never consumed. An exclusive copy is indistinguishable because
nothing can observe the origin until the write-back. Inside a body, a borrow
binding may stay a pure place alias; an index in its place is evaluated once
at the binding.

**Parameters.** `&x: T` passes by value. `&mut x: T` changes the signature:
the value is returned as an extra result. Declared result first, then one per
`&mut` parameter in parameter order:

```
func f(&mut a: A, b: B, &mut c: C) -> R        ;; (A, B, C) -> (R, A, C)
func push(&mut self: Vec<T>, x: T)             ;; (i32, i32, i32, T) -> (i32, i32, i32)
```

Whether a parameter is copied out depends on its declared type only: a
`Pointer` type is not (writes go through it to memory; reassigning the
pointer itself is rejected), any other type is, whole. Internal functions get
unused results pruned by the optimizer; exports keep the full shape. The
copy-in happens at the call, after the arguments are evaluated, so
`v.push(v.len())` is accepted without a two-phase rule (see "The call
rule").

**The call rule** (decided and implemented 2026-12-17). A call evaluates
its arguments left to right, each to a value, then passes them all at once:
the receiver is argument 0, and the order is the written one. A call's
arguments are a tuple, so the rule is the tuple's: `(&mut x, x.len())`
follows it as `f(&mut x, x.len())` does. Two terms:

- A **reserved loan** is one made by an element of a tuple being
  evaluated: it forbids what a shared loan forbids.
- A tuple is **formed** when its last element is evaluated; for a call,
  that is where the call begins. Its elements' loans are held together
  from then on, in their own modes. This is what
lowering already does (`lower_element_list` evaluates named arguments in
written order into locals) and what Wasm does: the operands are pushed,
and `call` takes them together.

```wat
;; buf.subslice_mut(at, buf.len() - at)
local.get $buf.addr  local.get $buf.len   ;; argument 0: buf's bits
local.get $at                             ;; argument 1
local.get $buf.len  local.get $at  i32.sub ;; argument 2 reads buf again
call $subslice_mut                        ;; the exclusive loan begins here
```

Before `call` a borrowed argument is a snapshot of its place's bits, which
nothing can use, so its loan is reserved, not in use. Two parts:

1. **While the tuple is evaluated, a borrowed element freezes its place:
   later elements may only read it.** A loan is reserved when its element
   is evaluated, whatever its mode. A later read, or a shared borrow ended
   before the call (`buf.len()`), is accepted; a write or a `&mut` borrow
   of the place is rejected, even one that ends before the call
   (`buf.push(make(&mut buf))`, `buf.absorb(&mut buf)`).
2. **When the tuple is formed, its loans must be compatible**, as two live
   bindings' must: at most one exclusive loan of a place, never beside a
   shared one. What part 1 leaves is a later shared loan beside an earlier
   exclusive one: `f(&mut x, &x)` is rejected, `buf.compare(&buf)` accepted.
   Where two loans meet (one loan, or loans of a place of one local), a
   chain holds the place exclusively only if every loan down to there is
   exclusive: `s.subslice(1, 4).copy_from(&s.subslice(0, 4))` holds `s`
   shared twice, and is accepted.

So `buf.subslice_mut(at, buf.len() - at)` and `f(&mut v, v.len())` are
accepted, receivers and explicit arguments alike (Rust's two-phase borrows
cover only autoref receivers and compound assignment). Rejected:
`inc(&mut x, set(&mut x, 5))` (the copy-out would overwrite the 5),
`f(&x, set(&mut x, 5))` (a stale value), `f(&mut x, &x)` (aliasing at the
call). Both parts report under E2130: "cannot mutably borrow `x` while an
earlier element lends it", and "`x` is held twice by one tuple, once as
`&mut`", each labelling both elements. In `tir/ownership.rs` the reserved
loans are `reserved_loans`, part 1 is the reserved access check and
`check_reserved_borrow`, part 2 `check_formed_tuple`.

Part 1 is conservative. What is actually wrong is a later argument changing
the bits an earlier one captured: with a pointer local, `buf.push(make(&mut
buf))` writes through `buf`, not its bits, and is sound; `x.add(bump(&mut
x))` with a copied-out value loses `bump`'s write; `buf.items.fill_from(
regrow(&mut buf))` captured a pointer read from `buf`'s memory, which
`regrow` replaces. A later relaxation could reject only writes to what was
captured (`PlaceAccess` already tells a local's write from a write through
it): it accepts more and breaks nothing. Kept conservative because
mutating the receiver inside its own call's arguments is rare and reads
badly even when sound (`local b = make(&mut buf); buf.push(b);`).

**Fields and results.** A `&mut` borrow of stack data held in a field or
returned is stored inline and written back to the place its type names when
the loan ends. A struct with a `&mut` field is linear, so the end of the loan
is its consumption: exactly one write-back point. A callee that consumes it
names the origin as a parameter, writes back to the parameter, and the
parameter is copied out.

```wx
struct Ctx<&mut c: u32>(count: &mut{c}, mut steps: u32);   // layout: (u32, u32)

func run(&mut counter: u32) {
    local ctx = Ctx(counter.&mut, 0);   // counter's value copied into ctx
    tick(ctx.&mut);
    local Ctx(count, _) = ctx;          // loan ends: counter = count
}
```

The layout never depends on the origin; only the write-back instruction does
(`local.set` for a local, a store for a memory place). A generic body cannot
destroy such a value: destroying it needs the origin, so it has no plain
`Drop`, and a linear `T` without `Drop` can only be moved along.

Under linearity, an exclusive borrow is a move with an obligation to move
back, and the origin in the type is where it moves back to.

### Temporaries

Borrowing a computed value creates an unnamed owned temporary (Wasm locals).

- A temporary borrowed only within its statement lives for the statement:
  `print(make_string())`, `make_vec().len()`.
- A temporary borrowed by a value that outlives its statement lives until
  the end of the enclosing block: `local s = make_vec().as_slice();`.
  Lexical, so the drop point does not move when a later use is added.
- A linear temporary without `Drop` is an error: nothing can consume it. Bind
  it.
- The unnamed origin is written `&{_}` / `&mut{_}`. In a parameter type it is
  a fresh origin the callee does not care about (`it: Iter<M, T, &{_}>`); in a
  local annotation it is inferred; in a result type it is an error.
  Diagnostics and hover attach the span: `&{_} (temporary at 12:9)`.

### Several sources: move when you own, group when you borrow

Rust's `longest<'a>(x: &'a str, y: &'a str) -> &'a str` returns a borrow of
one of several places. Without origin unions:

**Move.** Owned sources are reordered, which only renames locals:

```wx
func by_length(a: Str, b: Str) -> (Str, Str);   // (longer, shorter)

local mut prev = alloc_frame();                 // double buffering
local mut next = alloc_frame();
loop {
    step(prev.&, next.&mut);
    local (p, n) = (next, prev);
    prev = p; next = n;
}
```

**Group.** Borrowed sources go into one value whose type names all of them,
and the borrow is taken from that value:

```wx
variant OneOf<&a: X, &b: X, X> { A(&{a}), B(&{b}) }

impl<&a, &b, X> OneOf<&{a}, &{b}, X> {
    func get(&self: Self) -> &{self} X;
}

local src = if use_cache { OneOf::A(cache.&) } else { OneOf::B(fresh.&) };
process(src.get());
```

Both branches have the same type, a product of origins, not a union. The
same applies to collections: an array has one element type, so `[&{a} X, &{b} X]`
does not type-check; heterogeneous origins are grouped with a struct or
variant, or the sources are put into one container that is the origin (the
arena pattern).

## Comparison with Rust

| Rust guarantee | Here |
|---|---|
| no dangling borrows | an origin cannot be moved or destroyed while named |
| aliasing XOR mutation | `&mut` locks, `&` freezes |
| no iterator invalidation | follows from the above |
| no use after move | from linearity |
| no data races (`Send`/`Sync`) | not covered; needed with shared-memory threads |

Not needed: region inference, outlives constraints, variance, elision rules,
reference types and reborrowing coercions, two-phase borrows, higher-ranked
lifetimes (a function type `func(&x: T) -> &{x} U` binds `x` itself).

Expected to be accepted where rustc rejects it (to verify by writing it out):

- NLL problem case #3, conditionally returning a borrow:
  `match m.get_mut(k) { Some(v) => v, None => { m.insert(k, d); … } }`.
  In the `None` arm no live value names `m`.
- Lending iterators: `-> &{self} T` vs `-> &{s} T`, no GATs.
- Partial borrows across calls, once path origins are allowed:
  `-> &{self.items} T` leaves `self.other` usable.

Expressed differently:

| Pattern | Rust | Here |
|---|---|---|
| result from one of several sources | `'a` union | move/permute, or a `OneOf` |
| fallback to a default | `unwrap_or(&default)` | `OneOf`, or a static-origin coercion (open) |
| mixed-origin collections | `Vec<&'a T>` | one container as origin, variants, separate loops |
| several `&mut` into one container | `iter_mut().collect()` | linear `split_at` / `join`, indices, container methods |
| longer origin used as a shorter one | automatic | exact match |
| `&mut` to large stack data in a struct | an address | inline copy and write-back; use a pointer |
| disjoint fields | yes | later |

Same in both: self-referential structs and doubly linked lists need indices
or unsafe code.

Single-origin collections (tokens into one buffer, filtered or sorted views,
nodes in an arena) are the common case and work as in Rust. The losses
concentrate on mixed origins, and every workaround is the same: a borrow's
origin is a place; when you need many origins, make one place.

## Type-theoretic reading

Borrows are values whose types are indexed by stable places, combined with a
flow-sensitive permission check.

- `func first(&arr: M::*[T]) -> &{arr} M::*T` is a restricted dependent
  function type: the result type names a parameter. The only terms allowed in
  types are static places, with no computation; origin equality is path
  equality after substitution.
- The dependency is on a place's identity, not its value: `first(a.&)` and
  `first(b.&)` have different types even if `a` and `b` hold equal bytes. The
  closest formal match is Scala's path-dependent types (DOT), whose stability
  requirement is the rule that conditional origins are rejected.
- The type records the origin; the checking rule enforces it. That second
  part is the permissions side (Rust's borrow checker, fractional
  permissions), not dependent typing.
- Value-indexed types (refinements) would be a separate, later layer.

Prior art: Hylo (mutable value semantics, second-class references), Swift
(`borrowing` / `consuming` / `inout`, nonescapable types and lifetime
dependencies), Mojo (argument conventions and origins), Scala (path-dependent
types, capture checking), the Component Model (`own` / `borrow` handles).

## Proposal: borrows as qualified types (2026-12-17)

> Proposed 2026-12-17, not implemented. Decided within it: the invariant, a
> borrow type is `T` with fewer permissions, and the write-back rule for
> stack `&mut`. The rest is open for review. It answers the question 5.2
> raises (how origins enter types) and changes what a binding mode is.

### Why

5.1 put origins in result types, and 5.2 puts them in field types
(`struct Chars<&s>(mut rest: &{s} M::*[u8])`). Then a borrow is written two
ways: as a mode on a binding (`local &x`) and as a type where there is no
name. A `mut` field of type `&{s}` reads as a contradiction under the mode
reading, since a borrowed binding is never re-pointed. And for a value taken
out of a generic container (`local &w = words.pop()` with
`words: Vec<&{text} M::*[u8]>`) the mode only repeats the type.

Three ways to resolve it:

- **A (current):** modes on every binding, types only where there is no
  name (results, fields, generic arguments).
- **B (this proposal):** borrow values have types everywhere; `&mut` of a
  stack value stays a passing convention.
- **C:** Rust-style reference types for everything, stack `&mut` included.
  Rejected: a stack `&mut` value would need an address or a write-back at
  run time, and Wasm locals have no address.

### The invariant

Borrows, origins and modes are compile-time only. They are erased in
lowering and left out of monomorphization keys (`Reader<&{a}>` and
`Reader<&{b}>` share one instance). Code a borrow generates runs only at a
site the program marks as a borrow (a `&mut` argument), and writes only to
places known statically. A program that would need a borrow to exist at run
time is rejected, or written out explicitly.

### Rules

1. **Types carry dependencies on places.** `&{s} T`, `&mut{p} M::*T`,
   `Chars<&{s}>`. Functions and structs declare place parameters
   (`<&b: M::*[u8]>`) as they declare type parameters: Rust's lifetime
   parameters, except that each names a concrete place of the caller.
   Written at interfaces, inferred in bodies.
2. **A borrow is a value of a borrow type**, with `T`'s runtime form (an
   address, or a copy of a stack value). It goes wherever a `T` goes: locals,
   fields, tuples, generic arguments, results. A shared borrow is `Copy`; an
   exclusive one moves. Exception: rule 4.
3. **`local &x` is a type annotation with the origin elided**, `x: &{_} T`,
   kept so that a borrow shows where it is declared. A parameter `&x: T` is
   the existing sugar `func f<&x: T>(x: &{x})`, so a function's place
   parameter and a struct's are one mechanism.
4. **`&mut` of a stack value is a convention, not a value** (see "Stack
   `&mut`" below).
5. **`mut` means "may be replaced"**, on a local or a field. For an address
   borrow the stored value is the address, so `=` re-points it; memory is
   written through `.*`, `[i]` and fields, as E2001 already says.

### A borrow type is `T` with fewer permissions

`&{s} T` has `T`'s layout and `T`'s operations, minus what the permission
forbids. It is a qualifier, like C's `const`, not a type constructor. It
still belongs to type identity: `Vec<&{s} X>` keeps `s` lent and `Vec<X>`
is owned.

| Operation | owned `T` | `&{s} T` |
|---|---|---|
| reads, field access, indexing | yes | yes; a projection keeps the qualifier: `&{s} Struct` gives `&{s} Field` |
| methods taking `&self` | `x.m()` borrows | yes, passed as is |
| methods taking `&mut self`, assignment through it | with `mut` | no |
| used as an owned `T` (owned parameter, `self` method, owned field, result, memory) | yes | no, unless `T` is a `Copy` stack value |

The last row is why the qualifier matters for addresses: owning an address
is responsibility for its memory, so a `&{static} M::*[u8]` cannot be passed
where an owned `M::*[u8]` is expected, though the bits are the same.

`&mut{p} M::*T` is an address with write permission through it. It is not
owned (it cannot be freed or stored as owned), and it is re-pointed only
through a `mut` holder.

Consequences:

- **No nesting.** A qualifier holds one origin: borrowing through a value of
  type `&{b} T` gives `&{b} T`. This is the flattening `Chars` needs
  (`self.rest.subslice(…)` is `&{s}`, so it fits the field) and that a loop
  state needs (today `loop (&rest = s.subslice(..)) { continue
  (rest.subslice(1, ..)) }` is rejected as "a different place"). Through
  `&mut{p}` a reborrow names the holder, since it is exclusive.
- **`&{p} T` normalizes to `T` where `T` is known to be a `Copy` stack
  value:** the qualifier takes nothing away from a copy, and nothing needs
  to stay lent. This is today's "a shared borrow of a `Copy` stack value is
  the value itself". In a generic body `&{p} T` stays qualified.
- `&{static}` is one more place argument (`Question<&{static}>`), and can be
  written directly where a struct needs no parameter.
- Results need no rule of their own: `-> &{p} T`, `-> Option<&{p} T>`,
  `-> (&{s} X, &{s} X)` are types.

### Stack `&mut`

A `&mut` of a stack value is lowered as copy in and copy out: Wasm locals
have no address. A value holding one is possible only if the compiler knows
statically where to write it back. **A stack `&mut` is allowed only where the
write target is known statically** (decided 2026-12-17):

| Holder | Where to write is decided by | |
|---|---|---|
| a binding (parameter, local alias, loop state) | the type | allowed |
| struct field, tuple element, at any depth | the type | allowed |
| variant payload (`Option`, `OneOf`) | the tag, at run time | rejected |
| array or slice element | the index, at run time | rejected |
| memory, a global, passed by value, returned | nothing: no point where it ends | rejected until linearity |

The rule: *a stack `&mut` stays in the body that owns its place, only in
struct fields and tuple elements, and its holder crosses a call only as a
`&` or `&mut` argument.*

- **Inside the body** each borrow is lowered as the place it names
  (`acc.count` is `n`), as `local &mut r = &mut a` is `a` today: nothing is
  copied and nothing is written back.
- **At a call** the holder is copied in and out like a flat list of `&mut`
  parameters, and the copy-out writes the places its type names. A call's
  argument tuple is such a holder; `inc(&mut a)` is the one-element case.

```wx
struct Totals<&mut c: u32, &mut s: u32>(count: &mut{c}, sum: &mut{s});

local mut n: u32 = 0;
local mut t: u32 = 0;
local mut acc = Totals{ count = &mut n, sum = &mut t };  // acc.count is n
add(&mut acc, 5);                                        // copy in n, t; out n, t
print(n);
```

- **By value is rejected** because the callee could drop the holder and lose
  the writes. It also keeps holders out of generic containers without a new
  trait: a container gets a `T` by value (`push(v: T)`, `some(v: T)`).
  Array literals, memory stores and variant cases are checked directly.
- **A struct or tuple holder cannot lose a borrow:** the only `&mut{c}` value
  is the one already in the field, so replacing the field or the holder puts
  the same borrows back. A variant could switch to a case without the borrow
  and discard the writes (`o = Option::none()` in a callee), one more reason
  it is rejected.
- **For everything rejected, move and assign back:**

  ```wx
  local mut o = Some(a);              // a is moved (or copied, if Copy)
  bump_if_some(&mut o);
  match o { Some(x) => { a = x; }, None => {} }
  ```

  `Some(&mut a)` is rejected with that suggestion, or "put it in memory".
  For a `Copy` value, `Some(a)` copies and `a` keeps its old value: copying,
  visible as such.

This withdraws 5.4's stack `&mut{p.a}` results (`func a_mut(&mut p: Pair) ->
&mut{p.a} u32`): their write-back would happen where the loan ends, a point
the program does not mark. The field is accessed directly (`p.a += 1`),
passed to a `&mut` parameter (`inc(&mut p.a)`), or kept in memory.

### `mut` and re-pointing

| Declaration | Content | `x = v` |
|---|---|---|
| `local &x` | any | rejected (not `mut`) |
| `local mut &x` | address | re-points `x`; `v` has `x`'s origin |
| `local mut &x` | stack | as `local mut x` after normalization, or replaces a frozen copy |
| `local &mut x` | stack | writes the place (the alias) |
| `local &mut x` | address | rejected (E2001) |
| `local mut &mut x` | address | re-points `x`, by the assignment rule below |
| `local mut &mut x` | stack | rejected: an alias has one place |

A `mut` field of a borrow type behaves as the `mut` local with the same
content.

- **The origin is fixed when `x` is declared**: it is part of its type.
  `rest = rest.subslice(1, …)` is `&{s}` again; `rest = t.subslice(…)` is a
  type mismatch. Rust accepts `let mut best = &a; if c { best = &b }`; here
  it is rejected, as `if c { &a } else { &b }` is.
- It covers conditional narrowing, which shadowing cannot:

  ```wx
  local mut &rest = s.subslice(0, s.len());
  if (rest.len() > 0 && rest[0] == '-') { rest = rest.subslice(1, rest.len() - 1); }
  ```

- **The assignment rule (needs a soundness argument):** assigning to `x`
  ends what was derived from its old value, so an exclusive reborrow of `x`
  stored back into `x` takes `x`'s origin: `rest = rest.subslice_mut(1, …)`
  is `&mut{s}`. An address borrow depends on the memory, not on the bits of
  the pointer holding it, and a second derived exclusive borrow would have
  conflicted when it was made. Rust's NLL accepts this for locals
  (`r = &mut r[1..]`) but not through `&mut self` (`self.buf = &mut
  self.buf[n..]`), where the reborrow cannot outlive `self`'s lifetime. In
  WX a `&mut self` of a stack struct is the caller's storage, so the rule
  would also cover `self.buffer = self.buffer.subslice_mut(…)`.
- `local mut &x` and `local &mut x` differ only in order, as Rust's
  `let mut r: &T` and `let r: &mut T` do. The syntax can come after fields,
  which need the same rules.

### Compared with Rust

The guarantees and the checking mechanism (loans, liveness, conflicts,
reborrow chains, escapes) are Rust's. What differs:

- **Places instead of regions.** An origin names a place and matches
  exactly; there is no region inference, outlives constraint, variance or
  elision. Errors name what was written. The cost is everything that relies
  on subtyping (`longest`, `unwrap_or(&default)`, mixed-origin `Vec`s).
- **A stack borrow is not an address.** Stack `&mut` is copy in, copy out
  (Swift's `inout`, Hylo's second-class references), so it is restricted as
  above; a shared borrow of a `Copy` stack value is the value.
- **Accepted where rustc rejects:** lending iterators by origin
  (`&{self}` vs `&{s}`, no GATs), NLL problem case #3, the call rule for
  every tuple, and possibly field narrowing through `&mut self` (the
  assignment rule).

Closest relatives: Mojo (argument conventions, origins in types), Swift
(lifetime dependencies naming a parameter), Polonius (origins as sets of
loans).

### Open

- The `Type` form: one qualifier on any type (`mode`, `origin`, `inner`),
  with `origin` a place parameter, `static`, or a body place (function-scoped,
  as `Type::InferVar` is, never in a signature).
- Normalizing `&{p} T` needs `T: Copy`, a trait question, not an interning
  one: where it happens.
- What a generic `&mut x: T` means when `T` is a borrow type: re-pointing
  the slot (`T::CopyOut == T`).
- The soundness argument for the assignment rule.
- Migration: with `local &x` kept as the annotation, examples keep their
  spelling; what changes is its meaning.

## Implementation order (proposed)

Moves and borrows depend on each other: a borrow means nothing without move
checking (nothing to stop moving a lent place), and move checking without
borrows makes code that passes an exclusive pointer to several calls
unwritable. Removing `M::&T` first would make deduplicated literals writable
(today `check_place_writable` rejects writes through their shared pointers)
and migrate its 328 uses twice, once to `M::*T` and again to `&p: M::*T`. So
each step below is either invisible to users or enforceable on its own:

0. **Structural `Eq`** (`notes/structural-eq.md`, already decided): builds
   the machinery `Copy` reuses.
1. **One place model for stack and memory.** Today a TIR `Place` is only in
   linear memory (`tir/body.rs`: "Every place is reached through a
   pointer"); stack targets are `Local`/`FieldAccess` expressions, with
   separate `Assign`/`Store` node families. Origins and write-back targets
   are paths across both: a root (local, global, temporary) and steps
   (field, deref, element). The `Assign`/`Store` split stays a lowering
   distinction; the access rule and the `mut` lints become one query.
2. **Liveness and dataflow over TIR's structured control flow**, by
   recursion with a fixed point at loops. Shared by move checking and the
   checking rule.
3. **`Copy` and a `use_after_move` lint** in `wx-lint`, warning by default:
   use after a move (including on one branch), partial moves out of a local
   (rejected; destructure instead), and moving a non-`Copy` value out of
   memory (rule 2 of `places-access-and-ownership.md`). Running it over the
   examples measures what borrow modes must cover.
4. **Borrow modes**: `.&` / `.&mut` on any place, `&` / `&mut` parameters,
   marked arguments, the checking rule with whole-root origins, `&mut`
   copy-out lowering, `Copy: Clone` (superseded: `Copy` stands alone, see
   "`Clone` and `Copy`"). Moves become errors here.
5. **Origins in results and types**, in milestones (below): borrowed
   results, struct place parameters, shared borrows `Copy` and containers,
   path origins, self-relative origins.
6. **Remove `M::&T`**: literals become static borrows, `DATA_END` an address,
   stored shared pointers move to place parameters. Each site migrates once.
7. **`Drop` and exactly-once**, write-back fields, `OneOf` with variants,
   disjoint places, trusted splitters for exclusive borrows in containers.

### Step 5 in milestones (proposed 2026-12-16)

Each milestone is enforceable on its own and accepts or rejects a stated set
of programs.

**5.1 Borrowed results (the MVP).** A result may borrow one parameter.
Implemented 2026-12-16; examples not migrated (see "State" below):

```wx
func first(&self: M::*[T]) -> &{self} M::*T { self[0].& }
func subslice(&self: M::*[T], from: u32, to: u32) -> &{self} M::*[T];
func first_mut(&mut self: M::*[T]) -> &mut{self} M::*T;
```

- Scope: the origin is one borrowing parameter, a bare name: no field paths,
  no `&{_}`, no struct place parameters. `&{p}` for any content (a stack
  origin gives a frozen copy); `&mut{p}` only where every part of the
  result's `StackValue::Flat` has `CopyOut == ()`, so only addresses and
  tuples of them: a stack `&mut` result needs a write-back at the end of its
  loan (5.4). The tuple is no place of `p`, so its parts are asked, unlike a
  `&mut` parameter of a tuple, whose `CopyOut` is the tuple. The solver
  decides it as `TypeObligation::ExclusiveResult`, with the bounds in scope.
- Data model: a result mode and origin parameter on the function signature,
  beside the parameter modes; nothing in `TypeInterner`, as borrow metadata
  is kept today (`tir/ownership.rs`). Designed so that 5.2 makes it sugar for
  a place term in the type (`first<&arr: M::*[T]>(arr: &{arr})`).
- Callee: the return check (today E2132 for every borrow) accepts a slot that
  is a loan rooted at `p` through the reborrow chain, in a mode no stronger
  than declared; anything else stays E2132 with a specific message.
- Caller: the call's slot is a new loan on the place given for `p`, or a
  reborrow when that argument is a borrow. Liveness and conflicts are the
  existing ones.
- An item with a borrowed result cannot be used as a function value yet: its
  `Function::Result` would launder the borrow. Trait conformance compares
  result origins exactly.
- Lowering and monomorphization are unchanged.
- Core: functions returning `.&` (`first`, `last`, `subslice`, `as_slice`, …)
  move to `-> &{self} …`. Examples that store such results in a field
  (`examples/myrmic/postcard.wx`'s `Encoder`) are then rejected; within 5.1
  they move the pointer in and give it back (`new(buffer: M::*[u8])`,
  `finish`). How many examples break measures the need for 5.2.
- Tests: returning a borrow of the named parameter; a reborrow through a
  `&mut` binding; the argument usable after the result's last use; E2132 for
  a borrow of another parameter or a local; E2130 for writing or moving the
  argument while the result is live; rejecting `&mut{p}` with a value
  content, a conformance mismatch, and an item with a borrowed result used as
  a value; an execution test that `first` and `subslice` still run.
- State as implemented:
  - A loan borrows a place of the body or a parameter's caller
    (`LoanOrigin::Place`/`Parameter`). Each borrowing non-`Copy` parameter
    holds its caller's loan from entry, so whatever the body derives from it
    reborrows it; `check_return` accepts owned values and loans whose chain
    reaches the named parameter. The v1 rule that let shared `.&` escape is
    gone.
  - A borrow of a temporary or a computed pointer reborrows what that value
    holds (`a.subslice(..).first()` still borrows `a`).
  - Core's slice and string accessors return `&{self}`, and their writable
    twins `&mut{self}` (2026-12-17): `first_mut`, `last_mut`,
    `subslice_mut`, `as_chunks_mut`, `as_vectors_mut`, `as_flattened_mut`,
    `Array::as_slice_mut`. The splitters return a tuple of parts.
  - Each tuple part of a borrowed result is its own reborrow of the
    argument's loans (`result_part_loans`), so the `&mut` parts of a
    splitter are used side by side, and each locks the argument while live.
    Safe code cannot build overlapping parts: the second borrow conflicts
    with the first. Overlap needs raw parts, the trust of `from_raw_parts`.
  - `Builder` owns its buffer, so it writes through `subslice_mut` and
    `finish` narrows it with `ptr::into_raw_parts` / `from_flat_parts`.
    Only `Chars`, which holds a borrow of its string, keeps the TEMPORARY
    `unborrowed` helper (`core/string.wx`) until 5.2.
  - `String::from_utf8` and `from_utf8_unchecked` borrow their bytes
    (`-> &{bytes} M::*Self`), as Rust's `str::from_utf8`.
- Static data (decided and implemented 2026-12-16). Removing `M::&T` in
  202aaa39 left literals as owned `M::*T`: writable, though deduplicated, so
  a write through one literal changed every equal one. Now:
  - String, array and repeat literals placed in memory, constants of
    pointer type, and `static::<M>` hold a shared address loan with
    `LoanOrigin::Static`. It conflicts with nothing in a body. A result
    declared `&{static}` (`ResultOrigin::Static`) returns it, and so does
    any shared result: static data outlives every origin.
  - It is not owned: an owned result, argument, struct field, memory store
    or global rejects it until those can say `&{static}` (5.2, 5.3). Static
    data may hold static data (array elements, `static::<M>` values).
  - Writing through it is E2001, through a name or a temporary
    (`("abc": M::*[u8])[0] = 1`); the temporary case was a hole for every
    shared borrow.
  - Joins (`if`, `match`, `break`): the same borrows give themselves; an
    owned value joins with any loan but an exclusive stack borrow, which
    names one place on every path; static data joins with shared loans,
    giving the other loan, and never with an exclusive one, whose holder
    could write it. A loop's next state must fit its first state's borrows,
    since the body was checked with them.
- Binding modes (decided and implemented 2026-12-16/17; see "The mode
  describes the value"): a binding whose value is a borrow is declared
  `&x`/`&mut x`, an undeclared one is owned, and a value holding borrows (a
  tuple) is owned. The checker reads a binding's mode from its declaration
  (the borrow graph's per-local mode table is gone). Borrows do not move
  between bindings; `local &mut q = r` reborrows. Pattern bindings will be
  explicit too (`Some(&x)`). A shared borrow of a `Copy` stack value is the
  value itself, in both directions; `&mut` and addresses stay marked.
- Diagnostics: E2131 is `OwnershipMismatch`, "mismatched ownership", with a
  label naming both modes and the origin ("expected an owned value, found
  `&{static}`", "expected `&`, found an owned value") and a note on what to
  declare. Taking `&mut` of an unwritable place names why (`WriteDenial`):
  a binding not `mut`, a shared borrow, a field not `mut` (with its
  declaration), static data.
- 24 of 41 example packages are rejected (2026-12-17): bindings and
  arguments that need `&` or an owned parameter taking a borrow (328
  E2131), borrows stored in struct fields (140) or memory (6), returned
  without a declared origin (44). Many E2131 are a missing `&` on a local or
  a parameter that should borrow; the rest need 5.2 and 5.3; writes through
  subslices need `&mut` results of core accessors.
- Known rough edges:
  - The TEMPORARY `unborrowed` helper in `core/string.wx`, for `Chars`.

**5.2 Struct place parameters.** `Encoder<&mut{buf}>`, iterators over
slices, parsers over a buffer. Origins become part of `Type`: place
arguments, substitution at field access and construction, place parameters
inferred at construction and excluded from monomorphization keys. This is
the architectural decision of step 5: whether origins enter `TypeInterner`
(needed for `Vec<&{src} T>`) or stay in side tables.
See "Proposal: borrows as qualified types" for an answer under review.

**5.3 Shared borrows `Copy`, containers of borrows.** `Vec<&{src} M::*T>`,
the tokenizer; small once 5.2 exists.

**5.4 Path origins.** `&{self.items}`, disjoint fields across calls, stack
`&mut{p.a}` results with their write-back at the end of the loan (withdrawn
by "Proposal: borrows as qualified types" if it is adopted).

**5.5 Self-relative origins.** `self` paths in field types, rebasing at
construction and destructuring, the pointer-type condition.

Independent of the milestones: branded indices (after 5.2), `Cell` and
arenas (one compiler hook), linearity and `Drop` (step 7; required for `&mut`
fields over stack data). Removing `M::&T` (step 6) comes after 5.2, so each
use migrates once.

## Open

### Linearity and destruction

- Exactly-once (linear) or at-most-once (affine) for non-`Copy` types without
  `Drop`. Proposed: linear; `Copy` implies discardable; `Drop` makes a
  non-`Copy` type discardable.
- Destruction is destructuring, gated by field visibility: a type with
  private fields is destroyed only by its own module. Pointers are destroyed
  by `into_raw_parts`, paired with `from_raw_parts` (unsafe, the only way to
  create an `M::*T` without an owner). `Drop::drop(self: Self)` destructures
  `self`.
- Whether `Drop` inserts calls at scope exits (implicit, predictable: one
  per exit edge if moves happen on all paths or none) or only names the
  destructor (explicit). If implicit, the language server and `wx_inspect`
  should show inserted drops.
- Assigning to a non-`Copy` place (`x = v`, `p.* = v`) drops the old value or
  is rejected in favour of `replace`. Moving out through a pointer needs
  `take` / `replace` / `swap`.
- `Copy` and `Drop` are mutually exclusive.

### Pointers and static data

- `Memory::DATA_END: Self::*u8` creates a duplicable exclusive pointer from
  nothing; it becomes an address (`Self::Size`).
- Literals are borrows of static data, never owned values (implemented in
  5.1, `&{static}`); the deduplication in `constant-data.md` makes two equal
  literals one address. A static borrow stands for any shared origin.
- Globals holding non-`Copy` values: a `Copy` value type only, or `take` /
  `replace`.
- 12 `::&` uses in core and 316 in 43 example files migrate when `M::&T` is
  removed. Pointers stored in fields need place parameters first.
- Allocators: an arena whose results borrow it (`alloc(&self) -> &{self}
  M::*T`) needs a `Cell` for its state; a static allocator must not reset
  while its results are live. See "`Cell` in memory" in
  `notes/places-access-and-ownership.md`.

### Function types, traits, the host

- Modes and origins are part of function types, `funcref` types and
  `call_indirect` signatures. With one parameter type (a tuple), origins in a
  function type refer to tuple elements; that needs syntax. (Superseded for
  modes: function types carry the copy-outs as results instead; see
  "Copy-out in the type system". Origins are still open.)
- Trait conformance compares modes and origins exactly, so a lending and a
  non-lending iterator are different traits.
- Exports and imports with `&mut` parameters expose the copy-out ABI
  `(…) -> (R, A)`. Proposed: allowed.
- Whether `&mut x: T` copies out depends on whether `T` is a `Pointer`, so
  the lowered signature differs per instance; imports and exports are never
  generic. (Decided: `T::CopyOut`, see "Copy-out in the type system".)

### Exceptions

A thrown exception skips both parameter copy-outs and field write-backs: the
caller keeps the old value of a stack `&mut` argument, while memory reached
through a pointer keeps what was written before the throw. Unwinding also
skips the consumption of linear locals. Needs a stated rule: "a throw
discards copy-outs and write-backs", an effect that disallows linear locals
live across a throwing call, or both.

### Smaller points

- Place parameters of structs: inferred at call sites; check they are also
  inferred from construction in local code.
- Variants need place parameters (`OneOf`); settle with `notes/variants.md`.
- Nested write-backs: a callee with `&mut c` that also returns
  `&mut c.count` produces the parameter's copy-out, then the result's
  write-back into `c.count`. State the order.
- `&mut` of a temporary (`fill(&mut Vec::new())`) is legal but its write-back
  is lost: a lint or an error.
- A lint for a `&mut` borrow never used to mutate (`local &mut r = &mut a`
  only read), like `unnecessary_mutability`. It is not always redundant: `r`
  can be given to a binding declared `&mut`.
- A lint for a redundant borrow (planned 2026-12-16): `look(&x)` with `x`
  declared `&` borrows a borrow; `look(x)` passes it as declared. Likewise
  `&x` of a `Copy` value given to an owned slot, which copies it: remove the
  `&`. Not
  redundant when it changes the mode: `look(&r)` with `r` declared `&mut`
  lends a shared borrow, which is the only way to write that. Possible now
  that a binding's declared mode is what it holds (see "The mode describes
  the value"): the lint reads the declaration, not the initializer.
- Where the analysis runs: a TIR pass over checked bodies, after
  construction, like the other checks. It classifies uses from the checked
  body, not from the resolution table.
- Validation: write the canonical Rust examples (`longest`, `split_at_mut`,
  iterator invalidation, entry-or-insert, a lending iterator, a parser over a
  buffer, a struct holding `&mut`) in this model and record where each lands.
