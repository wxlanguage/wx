# Item-level `where (…)` clauses

Status: planned 2026-12-10, nothing implemented. Decisions below are
settled with Artem; [Open](#open) lists what is not.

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

- `ast::Generics` holds both parts of the header:
  - `params: List<GenericParam>`, with `params_span: Option<TextSpan>`
    (the `<…>`, when written; today's `span`);
  - `predicates: List<WherePredicate>`, with `where_span:
    Option<TextSpan>`.

  An item has a `Generics` entry when it writes either part. Users of
  `generics.span` (`decls.rs`, `report_imported_generics`, the impl
  header's span) move to `params_span`.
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

### 4. Later

- Subjects that are projections: `where (Self::Value: Sized)`,
  `where (M::Size: …)`. A projection subject is resolved only after its
  base's memberships are published; the checker already orders equality
  values that way, but not subjects.
- Concrete subjects (`where (u32: Eq)`): what they mean (a requirement
  checked where the item is declared, or an assumption) is open.
- Constant predicates (`notes/constant-clauses.md`).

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
