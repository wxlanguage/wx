# Item-level `where (…)` clauses

Status: steps 1 (syntax, 9a4d448a), 2 (checking) and 3 (the workaround
removed) implemented 2026-12-10; step 4 is later work. Decisions below are settled with Artem;
[Open](#open) lists what is not.

Related: `notes/type-application-and-packages.md` (the clause's syntax and
why `where` was freed for it), `notes/constant-clauses.md` (constant
predicates, a later kind of predicate), memory notes on bound member
constraints and the AST generics table.

## Goal

A clause after any item's header that states assumptions about the item's
types:

```wx
func as_ref<M: Memory>(self: M::&Self) -> M::&Self::Value
where (Self: Slice::{ Value: Sized }) { … }

struct Pair<T>(a: T, b: T) where (T: Eq);

trait Iterator where (Self: StackValue) { … }
```

This replaces the workaround in which a trait's or trait impl's function
writes `Self` as its first generic parameter, which is never a
parameter but a bound on the trait's `Self` or the impl's target:

```wx
func as_ref<Self: Slice::{ Value: Sized }, M: Memory>(self: M::&Self) -> …
```

Only bound predicates (`Type: Bound`) are in scope. Constant predicates
(`const N op X`) come later, as a second kind of predicate
(`notes/constant-clauses.md`).

## How bounds are checked today

`resolve_generic_params` (`tir/signatures.rs`) turns an item's generic
parameters into a frame, then lowers every *written entry* the same way.
An entry is a subject and its bound tree: each parameter is one, with its
own type as subject, and the `Self` entry is one more, whose subject
`self_entry` finds:

- in a trait's function, the trait's `Self` (the parent frame's first
  parameter);
- in a trait impl's function, the impl's target. Its clauses are
  deferred: a use proves them as written, and the function assumes them
  only once they are normalized (`Semantics::normalize_env`).

`Self` written anywhere else is `MisplacedSelfBound` (E2099). From the
entries, the clauses are built in a fixed order: every entry's
memberships are published first, then the bounds' sources are resolved,
then the values (equalities), then the item's env.

A trait's supertraits take a separate path: `resolve_subject_bounds` with
the trait's `Self` as subject and the header's one `supertraits` bound.

## The model

Where a bound is written does not change what it means. A predicate
`Subject: Bound` is a written entry whose subject is a resolved type
rather than a parameter's position. `where` adds no clause machinery; it
changes how the subject is found. The `Self` entry is the one case where
the checker finds a subject specially, and `where (Self: …)` writes it
directly, so the special case goes away.

## Decisions

1. **A trait's `where (Self: B)` is its supertrait `B`.**
   `trait Iterator where (Self: StackValue)` and
   `trait Iterator: StackValue` are the same trait.
2. **A bound written twice is merged.** `func f<T: Eq>() where (T: Hash)`
   assumes both, and `<T: Eq>` with `where (T: Eq)` is one bound written
   twice. No duplicate is reported.
3. **Only bound predicates for now.** Constant predicates wait for the
   constant-clauses work.
4. **Any item may write `where`**, with or without generic parameters,
   imports included. Without parameters it can only restate what its
   scope already assumes, so it is seldom useful, but that is no reason to
   forbid it. An import still cannot have generic parameters.

## Data

- `ast::ItemScope { params: Option<GenericParams>, predicates:
  Option<Predicates> }` holds both parts of the header, each with its list
  and its own span (`<…>`, and `where` through `)`). An item has an
  `ItemScope` when it writes either part.
- `ast::WherePredicate::Bound { subject: TypeId, bound: BoundId }`. The
  bound is parsed by the existing bound parser, so `+`, `Trait::{ … }`
  and nesting are the same as in an inline bound. `WherePredicate` is an
  enum so constant predicates can be added as a second variant.

## Steps

### 1. Syntax: AST, parser, formatter, language server

- `where (pred, …)` after every item's header, before its body or `;`:
  after a function's result, a struct's fields, an impl's target and
  trait, a trait's supertraits, an alias's type and an import's
  signature.
- The parser reads the general form for every item. Restrictions are the
  checker's, reported once per case, with no parser context flags.
- The formatter prints and round-trips it, breaking the predicate list
  like other parenthesized lists.
- The language server's semantic tokens, hover and go-to-definition cover
  types and traits inside predicates.

### 2. Checking: predicates become written entries

- `resolve_generic_params` takes the item's predicates along with its
  parameters. Each predicate's subject is resolved in the item's frame,
  and the predicate joins the written entries; memberships, sources,
  values and the env follow unchanged. Two entries on one subject merge
  through the usual clause publishing (decision 2).
- Subjects in this step:
  - a parameter of the item's own frame;
  - `Self` in a trait's or trait impl's function, keeping the trait
    impl's deferral;
  - `Self` in a trait's header: these predicates join the supertraits.
    `resolve_subject_bounds` takes the header's bound and each such
    predicate's bound, instead of one bound (decision 1).

  Any other subject is reported for now with a specific message (an
  existing diagnostic code), until step 4 widens the set.
- An item with no generic parameters gets its predicates checked in the
  frame it already uses (decision 4). Under this step's subject rule such
  an item has no subject it may name (outside a trait), so each of its
  predicates is reported as an unsupported subject. The clause itself is
  accepted; what it may state widens with step 4.

As implemented:

- `resolve_generic_params` takes the item's `Option<ItemScope>` and builds
  one list of `WrittenBound { subject, name, bounds }`: each parameter's,
  then each predicate's, merged into an existing entry on the same
  subject. Every bound is a requirement; it is assumed as written only
  when its subject `is_abstract` (a parameter or a projection out of one).
  Any other subject (a trait impl's target) is assumed only through
  `normalize_env`. The flag that marked this by where the bound was
  written is gone; entries on such subjects are sorted first.
- `where_subject` resolves a predicate's subject in the item's frame and
  accepts the three subjects above; a subject that fails to resolve was
  already reported, any other is reported as `Unsupported` ("this `where`
  subject is not supported yet").
- The trait arm passes its supertraits plus each `where (Self: …)`
  predicate's bound to `resolve_subject_bounds`, so cycles and the
  supertrait queries (`written_supertraits`, hover's bound lists) see
  them like written supertraits.
- An import's clause is checked through its signature as any function's.
  Package types and associated types report each predicate, since they
  have no frame of their own to bound yet.
- Completion reads predicates' subjects and bounds in every item's
  header.
- Tests in `tir/typecheck.rs` (`a_where_bound_…`, `a_parameters_inline_
  and_where_bounds_merge`, `a_traits_where_bound_on_self_is_a_supertrait`,
  …). All 46 examples build byte-identical.

### 3. Remove the workaround

- Rewrite core's 12 methods that write `<Self: …>` to `where (Self: …)`.
- Convert the tests that use the `Self` entry: `tir/typecheck.rs`,
  `tir/obligations.rs`, `tir/signatures.rs`, `ast/tests.rs`, and the
  formatter's and language server's.
- Delete `self_entry`, `is_self_entry` and the entry bookkeeping in
  `resolve_generic_params`; the trait impl deferral moves to predicates
  whose subject is `Self`.
- `Self` declared as a generic parameter becomes an ordinary error about
  a reserved name, suggesting `where (Self: …)`. `MisplacedSelfBound`
  (E2099) is removed, or kept for that message if it is the closest
  existing code.

As implemented:

- Core's 14 methods (the plan counted 12) write `where (Self: …)`.
- `self_entry`, `is_self_entry`, the entry's bookkeeping and
  `MisplacedSelfBound` (E2099) are gone. A parameter written `Self` is a
  keyword used as a name like any other: the parser reports it (E1007) and
  recovers every reserved name as the error symbol, as it does a missing
  name. The parameter is still declared and checked, but nothing can refer
  to it, so the item's `Self` keeps its meaning.
- The entry's tests in `tir/typecheck.rs`, `obligations.rs`, the
  formatter and the language server write `where`; the old rule's tests are
  `self_cannot_be_declared_as_a_parameter` (parser) and
  `a_parameter_written_self_is_declared_but_cannot_be_named` (checker).

### 4. Later

Order, settled 2026-12-10: concrete subjects, then the requirement/fact
split (`notes/requirements-and-assumptions.md`), then projection
subjects, then interning, then constant predicates.

- Concrete subjects (`where (u32: Eq)`, `where (Self: Eq)` in an
  inherent impl's function): implemented 2026-12-10, as requirements. A
  bound whose subject is not abstract is never assumed as written. One
  without a parameter is proved once, where the item is declared; a
  false one is reported there and nowhere else, neither again for the
  supertraits it brings in nor at each use. One with a parameter
  (`where (Wrap<T>: StackValue)`) is proved where it is written and at
  each use. Tests: `a_where_bound_on_a_concrete_subject_is_required_not_assumed`,
  `a_false_concrete_where_bound_is_reported_once_where_written`.
- Any subject in scope, implemented 2026-12-10: a projection
  (`Self::Value` in a trait's function, `C::Item` for an enclosing
  impl's `C`), an enclosing item's parameter, a qualified path. Each is
  assumed in the body and proved at each use. Tests:
  `a_where_bound_on_a_projection_is_assumed_and_proved_at_each_use`,
  `a_trait_functions_where_bound_on_a_projection_of_self_is_a_requirement`.
  Still restricted: a trait's header bounds only `Self`; an associated
  type or a package type takes no `where` yet.
- Shorthand through the item's own parameters, decided 2026-12-10: not
  supported; write the trait (`where (<C as Container>::Item: Show)`), or
  a nested binding (`C: Container::{ Item: Show }`). Both say the same,
  so nothing is lost but brevity. A shorthand path selects from bounds
  already published, and the item's own are published only after its
  subjects are resolved; it reports that it depends on unfinished bounds
  (E2075) and says to qualify. Lifting this means publishing bounds level
  by level, by how many shorthand steps a subject takes: a lookup must
  see every bound on its receiver before it accepts one candidate, or it
  would miss an ambiguity a later bound adds
  (`where (C::Inner::Item: Show, C::Inner: Tr2)` with `Item` in `Tr2`).
  A subject spelled through a type alias cannot be leveled from its
  syntax.
- When a member path resolves, settled 2026-12-10: once every membership
  it reads is known. Memberships are published first, then values, then
  the signature and body. A bound's value (`Into: StackValue::{ Repr ==
  From::Repr }`) adds no membership, so it may select through a sibling's
  bounds, as Rust allows (`U: Tr2<A = T::B>`); core relies on it in
  `transmute` and `copy_from`. A `where` subject is itself a membership,
  so it selects only through facts established before the item (an
  enclosing item's parameter, a trait's `Self`); through the item's own
  parameters it names the trait. One rule, which also makes a child's
  `C::Item` on its parent's `C` consistent with a parent's own. The
  report should state that rule rather than "depends on unfinished
  bounds", and name the trait when one bound declares the member.
- Equality predicates, planned with constant predicates: `where
  (From::Repr == Into::Repr)`, the same equality clause as
  `Into: StackValue::{ Repr == From::Repr }`. `==`, decided 2026-12-10,
  for types and constants alike, inside `Trait::{ … }` too
  (`notes/constant-clauses.md`); `=` only names an argument. A value, so resolved after
  memberships, and its shorthand may select through the item's own
  parameters. The left side must be a projection and is the side
  normalization rewrites; `where (T == u32)` states no rule the clause
  model holds and is reported (type equality constraints are another
  feature).
- Open, found on the way: while bounds are provisional, a misspelled
  member (`U::Innr` in a sibling's equality value) reports E2075, "depends
  on unfinished bounds", instead of E2056, "not found". The Pending comes
  from the lookup's fallback through equalities, which decision 1 of
  `notes/member-selection-and-equalities.md` seems to rule out. And a
  failed bound on a projection names it unnormalized
  (`<Blob as Container>::Item: Show`, not `Bytes: Show`), as the nested
  binding's report already does.
- Constant predicates (`notes/constant-clauses.md`).
- The conflict report for values names the subject type itself, so a
  trait header's reads `` `Self` requires conflicting bindings ``.

## Validation

- Parser tests: every item kind with `where`, with and without `<…>`;
  predicates with `+`, `::{ … }` and nesting; malformed clauses report at
  the token.
- Formatter round-trips, and language server tokens and hover inside
  predicates.
- Checking tests:
  - `where (T: B)` and `<T: B>` give the same clauses;
  - a bound written both ways is merged;
  - `where (Self: B)` in a trait's function, in a trait impl's function
    (deferred, then normalized), and in a trait header (the same as a
    supertrait, including cycle reports);
  - unsupported subjects reported once.
- After step 3: every example builds to byte-identical output, and the
  full test suite passes.

## Open

- Whether a trait's whole where clause is elaborated as its contract: a
  user of `T: Iterator` assumes `T: StackValue` today through
  supertraits. Decision 1 settles it for `Self` predicates; predicates on
  other subjects (projections, step 4) are still open.
- Concrete subjects (step 4).
