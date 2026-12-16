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
| `local &x`, `local &mut x` | a binding declared to hold a borrow (optional) |

The prefix form replaced the postfix `.&` of the design for value borrows;
postfix stays for address borrows, where the result is a pointer.

### The mode is declared, or comes from the value

A binding's mode is written on it (`&mut x` on a parameter, `local &mut r`),
or, for a `local`, comes from its value: `local r = &mut a` holds an exclusive
borrow without saying so. A written mode on a local is like a type
annotation: the value is where the borrow comes from, and the annotation only
states what is expected, checked as a parameter's mode is against its
argument (E2131). A binding whose mode does not match holds nothing, so it is
reported once.

The declaration decides what may be done **through the name**, whatever the
binding holds:

| Binding | Assign (`=`, `+=`) | Pass to `&mut` | Pass to `&` |
|---|---|---|---|
| `local x` (owned) | no | no | `f(&x)` |
| `local mut x` | yes | `f(&mut x)` | `f(&x)` |
| `local &x` | no | no | `f(x)` |
| `local &mut x`, param `&mut x` | yes | `f(x)` | `f(&x)` |
| `local r = &mut a` (undeclared) | no | no | `f(&r)` |

- **A name passes bare only the mode it is declared with.** `inc(r)` with
  `r` declared `&mut` lends its borrow and keeps it (the type checker writes
  it `&mut r`); `look(r)` to a `&` parameter is a mismatch, written
  `look(&r)`. So a callee that changes its parameter's mode shows at every
  call. A written mode at a call must match the parameter exactly:
  `look(&mut a)` is a mismatch too, with no weakening from `&mut` to `&`.
- **An undeclared holder is an immutable local** whose value is read
  (`r + 1`, `look(&r)`) or moved (`local &mut q = r`). Assigning through it or
  passing it to `&mut` gives E2001 / E2131 with the hint "declare it
  `&mut r`". An owned local needs `mut` for the same reason.
- A temporary or a literal given where `&` is expected is borrowed
  implicitly: `look(1 + 2)`. Method receivers are borrowed by the method's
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
- **Undeclared holders lending** (`inc(r)` with `local r = &mut a`): a binding
  that looks owned and immutable would mutate.

### One holder per `&mut` borrow

A `&mut` borrow moves when it goes somewhere: bound to another name (a
`local`, a `match` arm, a loop state) or passed as part of a tuple. Reading
the holder (`r + 1`) does not move it. One call cannot get two names for one
place: `swap(r, r)` and `add(r, &r)` give E2130.

A declared `&mut` name given to a binding declared `&mut` is a reborrow, as
at a call: `local &mut q = r` leaves `r` usable once `q` is done (and E2130
while `q` is live). Without the annotation, `local q = r` moves the borrow.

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
- Two-phase receivers: `c.add(c.val())`; the receiver is borrowed before the
  arguments are evaluated (the design below expected this to be accepted).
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
(`&mut self: Vec<T>`) and fields (`&mut count: &c`). They have no expression to
borrow; they say what they accept.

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

Types write the origin before the content (`&arr M::*T`, below); a type is
not chained, so the prefix form stays there.

### Ownership and Copy

- `M::&T` is removed; `M::*T` is the only pointer type. Shared access to
  memory is the `&` mode on an `M::*T`.
- Types are linear by default: a value cannot be duplicated. `Copy` lifts
  that; see "`Clone` and `Copy`" below.
- **Owned vs borrowed** (who destroys the value) is independent of **origin**
  (how long it may live). An owned `M::*[Token<&src>]` must be freed, and
  freeing it does not touch the borrows inside; it still cannot outlive
  `src`. `func free(p: M::*T)` knows `p` is owned from its mode alone.

Linearity itself (exactly-once vs at-most-once, `Drop`) is separate work; see
"Open".

### `Clone` and `Copy`

```wx
pub trait Clone: StackValue {
    func clone(&self: Self) -> Self;
}

pub trait Copy: Clone {}
```

This is the shape `notes/structural-eq.md` decided for equality, and the
rules carry over from there:

| | Equality | Duplication |
|---|---|---|
| structural, compiler-implemented | `Eq` | `Copy` |
| guarantees | equal exactly when the fields are | the duplicated bits are a valid second value |
| written by users, guarantees nothing | `PartialEq` (`eq`) | `Clone` (`clone`) |
| the compiler supplies, for a structural type | `PartialEq`, field by field | `Clone`, bitwise |
| writing the user trait for a structural type | an error | an error |

- **`Copy` has no method.** The compiler duplicates a `Copy` value implicitly
  at every reuse, by using its bits again (a second `local.get`). That is
  acceptable only because it costs nothing and is always valid. A method
  would run user code invisibly at every second use of a variable, and a
  user-written body could not guarantee that duplicating bits is valid.
- **`Clone` is explicit duplication** with any logic: a `Vec` cannot be
  `Copy`, since its bits hold an owning pointer, but its `clone` can allocate
  and copy the elements. The cost shows at the call. `clone(&self) -> Self`
  is the borrowing form of linear logic's `(self) -> (Self, Self)`.
- **`Clone` needs `StackValue`**, as `PartialEq` does: it returns `Self` by
  value, and a slice cannot be one.
- **For a `Copy` type the compiler supplies `clone`**, bitwise. A written
  `impl Clone` for a type with `impl Copy` is an error: one `clone`, never two
  that disagree. Generic code bounded by `T: Clone` accepts every `Copy` type.

Who is `Copy`:

| Type | `Copy`? |
|---|---|
| integers, floats | by compiler rule |
| an enum | by compiler rule: its values are its constants, which anyone can name, so a non-`Copy` enum would restrict nothing |
| a tuple | by compiler rule, when every element is `Copy` |
| items, `funcref`, a function's item type | by compiler rule |
| a struct or a variant | when it has an empty `impl Copy` |
| a pointer, a slice, an array | never |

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
- A struct holding a pointer is never `Copy`. Its author may write `Clone` and
  decide there what duplication means, as they decide whether `PartialEq`
  means identity or contents.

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

`&place` in a type is a borrow of that place with the content type implied;
`&place Content` names the content when it differs.

```wx
func first(&arr: M::*[T]) -> &arr M::*T;
// sugar for
func first<&arr: M::*[T]>(arr: &arr) -> &arr M::*T;
// with a body: borrowing the element into an M::*T result gives its address
func first(&arr: M::*[T]) -> &arr M::*T { arr[0].& }

func get(&m: Map<K, V>, &k: K) -> &m V;     // the key is only read: not an origin
func as_slice(&v: Vec<T>) -> &v M::*[T];
func first_mut(&mut arr: M::*[T]) -> &mut arr M::*T;
```

- The caller substitutes its argument's place: `first(v.&)` has type
  `&v M::*T`.
- A result may be weaker than its source (`&mut` parameter, `&` result),
  never stronger.
- A borrow of something created inside the callee is an escape error;
  anything created there is returned owned.
- Generic `T` needs no rule: an origin travels inside `T`
  (`Vec<&src Token>`), so `push` needs no annotation.

### Structs with borrowed fields take place parameters

```wx
struct Iter<M: Memory, T, &s: M::*[T]>(items: &s, mut index: M::Size);

impl<M: Memory, T, &s> Iter<M, T, &s> {
    func next(&mut self: Self) -> &s T;      // borrows the slice: outlives the call
    func peek(&self: Self) -> &self T;       // borrows the iterator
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
`v.push(v.len())` is accepted without a two-phase rule. (Not yet: the checker
borrows the receiver first, so this is rejected today.)

**Fields and results.** A `&mut` borrow of stack data held in a field or
returned is stored inline and written back to the place its type names when
the loan ends. A struct with a `&mut` field is linear, so the end of the loan
is its consumption: exactly one write-back point. A callee that consumes it
names the origin as a parameter, writes back to the parameter, and the
parameter is copied out.

```wx
struct Ctx<&c: u32>(&mut count: &c, mut steps: u32);   // layout: (u32, u32)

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
- The unnamed origin is written `&_` / `&mut _`. In a parameter type it is a
  fresh origin the callee does not care about (`it: Iter<M, T, &_>`); in a local
  annotation it is inferred; in a result type it is an error. Diagnostics and
  hover attach the span: `&_ (temporary at 12:9)`.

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
variant OneOf<&a: X, &b: X, X> { A(&a), B(&b) }

impl<&a, &b, X> OneOf<&a, &b, X> {
    func get(&self: Self) -> &self X;
}

local src = if use_cache { OneOf::A(cache.&) } else { OneOf::B(fresh.&) };
process(src.get());
```

Both branches have the same type, a product of origins, not a union. The
same applies to collections: an array has one element type, so `[&a X, &b X]`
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
lifetimes (a function type `func(&x: T) -> &x U` binds `x` itself).

Expected to be accepted where rustc rejects it (to verify by writing it out):

- NLL problem case #3, conditionally returning a borrow:
  `match m.get_mut(k) { Some(v) => v, None => { m.insert(k, d); … } }`.
  In the `None` arm no live value names `m`.
- Lending iterators: `-> &self T` vs `-> &s T`, no GATs.
- Partial borrows across calls, once path origins are allowed:
  `-> &self.items T` leaves `self.other` usable.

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

- `func first(&arr: M::*[T]) -> &arr M::*T` is a restricted dependent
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
   copy-out lowering, `Copy: Clone`. Moves become errors here.
5. **Result origins and struct place parameters**, `&_`, borrowed
   temporaries. Place parameters are excluded from monomorphization instance
   keys.
6. **Remove `M::&T`**: literals become static borrows, `DATA_END` an address,
   stored shared pointers move to place parameters. Each site migrates once.
7. **`Drop` and exactly-once**, write-back fields, `OneOf` with variants,
   disjoint places.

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
- Literals are borrows of a static root, never owned values; the
  deduplication in `constant-data.md` makes two equal literals one address.
- A shared borrow with a static origin used where any origin `m` is expected
  (only `&`, only from static): optional sugar for fallbacks, since `OneOf`
  covers them.
- Globals holding non-`Copy` values: a `Copy` value type only, or `take` /
  `replace`.
- 12 `::&` uses in core and 316 in 43 example files migrate when `M::&T` is
  removed. Pointers stored in fields need place parameters first.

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
- Can a struct whose borrowed fields are all shared be `Copy`? Duplicating
  shared borrows is sound.
- Nested write-backs: a callee with `&mut c` that also returns
  `&mut c.count` produces the parameter's copy-out, then the result's
  write-back into `c.count`. State the order.
- `&mut` of a temporary (`fill(&mut Vec::new())`) is legal but its write-back
  is lost: a lint or an error.
- A lint for a `&mut` borrow never used to mutate (`local r = &mut a` only
  read), like `unnecessary_mutability`. It is not always redundant: `r` can be
  moved to a binding declared `&mut`.
- Where the analysis runs: a TIR pass over checked bodies, after
  construction, like the other checks. It classifies uses from the checked
  body, not from the resolution table.
- Validation: write the canonical Rust examples (`longest`, `split_at_mut`,
  iterator invalidation, entry-or-insert, a lending iterator, a parser over a
  buffer, a struct holding `&mut`) in this model and record where each lands.
