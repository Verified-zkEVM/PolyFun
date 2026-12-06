/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
import Lean

/-!
# Init sweep: whole-library accounting of what a module costs when it is loaded

Walks the compiled environment and flags every constant whose module initialiser evaluates
something — before any `main` runs — when the value that runs materialises an enumeration of
a type.

The predicate, in one sentence: *a constant is flagged when loading its module evaluates a
value on its behalf — its own, because its compiled declaration takes no parameters, or an
`initialize` body registered for it — and that value either names one of
`enumerationEntryPoints` or names a *builder* of an `enumerationClasses` member.* A module's
initialiser also evaluates declarations that are **not** environment constants —
specialisations the compiler lifts out of functions, and boxed numeric constants — which have
no value to read; those are counted separately and tested by the only thing they carry, their
mangled name.

Every clause is load-bearing; `scripts/test-initsweep.sh` carries the fixtures that falsify
each one. Any figure this file cites is a measurement of some earlier build, not an invariant
of every head: read the current counts from the summary of the head being validated, and the
compiler and Mathlib source lines against the toolchain this package pins. What fixes the
gate's contract is the declaration fixtures and the baseline matching rules, not any fixed
whole-library count.

* **the module initialiser evaluates something for it.**
  `Lean.Compiler.LCNF.emitDeclInit` has exactly three sites that emit work into the module
  initialisation function: the bare call for an `initialize do` block, the call-and-assign
  for the initialiser registered for an `initialize x : T ← e`, and `x = _init_x();` for a
  parameterless declaration that is neither a lifted closed term nor a simple ground
  expression. `loadTimeSource` mirrors those three branches and nothing else. A declaration
  without parameters is a value whose cost is paid at load time whether or not anything reads
  it.

  A declaration *with* parameters is not itself initialised — but that is not the same as
  costing nothing at load, and the difference is a real hazard rather than a technicality.
  The compiler may lift a parameterless **specialisation** out of a monomorphic function's
  body, and when the specialisation's result is a ground value the backend assigns it in the
  module initialiser like any other value. In the emitted C:
  `def carrierCount (_u : Unit) : Nat := Fintype.card (Fin 3 → Bool)` declares no
  parameterless constant, and its module's initialiser nevertheless forces a closed term
  built by `Fintype.piFinset` — the function this gate exists for. Two neighbouring shapes are
  genuinely free: `def mkY (_u : Unit) : Fintype T := inferInstance` returns an
  already-initialised pointer, and `def elemsY (_u : Unit) : Finset T := Finset.univ` keeps
  its closed term behind a cell that is forced on the first call.
  `PolyFunInitSweepTestFixtures.Hazard.Specialised` is the first shape.

  The LLVM backend's `Lean.IR.EmitLLVM.emitDeclInit` makes the same parameterless decision
  (`d.params.size == 0`) and is **strictly more eager**: its `| none =>` branch calls the pure
  initialiser unconditionally, with no closed-term or ground-expression exemption, so on that
  backend every value-route constant is evaluated at load.

  One deliberate difference from the emitter: its `getInitFnNameFor?` test is nested inside
  `decl.params.isEmpty` and `loadTimeSource`'s is not. No constant is expected to satisfy both
  the `initialize` and the `isIOUnitInitFn` test, so the nesting does not change a verdict.

  This is where a `noncomputable` marker acts, and why a source-level rule is the wrong
  instrument: marking an instance `noncomputable` removes the instance's own compiled code
  and leaves the compiled auxiliary that carries the work, so the two spellings differ in
  source and not in effect. `@[extern]` declarations are excluded in the other direction:
  the emitter calls the foreign symbol, and the Lean-side value is dead.

  The clause is also strictly narrower than "its type is not a `∀`", which the shape of the
  hazard suggests and which would be wrong: values whose type unfolds to a function type have
  a parameterless compiled declaration too.
* **that value materialises an enumeration of a type.** The load-time population also holds
  parser descriptors, macro expanders, attribute and environment-extension registrations,
  `IO.Ref` cells and small closed values; a ceiling on *that* number would be noise. Two
  disjuncts do the narrowing, and the second is the one that makes the clause a class test
  rather than a spelling test: `enumerationEntryPoints` names the library functions that
  enumerate, and `enumerationClasses` catches any *builder* of an enumeration class — which is
  what `Pi.instFintype`, `Fin.fintype`, `Fintype.mk` and `FinEnum.ofList` are, however the
  author spelled the instance that uses them.
* **and the same test on the compiled declarations that have no constant.** The module
  initialiser assigns compiler-generated parameterless declarations beside the constants:
  specialisations (`Fintype.card._at_.<caller>.spec_0`) and boxed numeric constants. They are
  not in the environment, so there is no value to read and the name is all there is;
  `irDeclEvidence` tests the functions the specialiser recorded in the mangled name — by name
  against the entry points, and by what they consume, which is what survives the instance
  being specialised away. So the two halves of the sweep between them name every constant and
  every compiled declaration the modules' initialisers assign.

Compiler-internal names are deliberately **not** skipped. The hazard is carried by an
auxiliary — in the fixtures, `….instFintypeYBundle._aux_1` — and not by the user-written
instance; skipping internal names would make the gate blind to every spelling of it.

Modes (run after `lake build`):

```
lake exe polyfun-initsweep                     # summary only
lake exe polyfun-initsweep --out report.json   # also write the whole load-time population
lake exe polyfun-initsweep --check             # gate against the committed baseline
lake exe polyfun-initsweep --update-baseline   # rewrite the baseline from the current build
```

The committed baseline (`scripts/polyfun_init_sweep_baseline.json`) is a **list of constant
names** with the entry points each one is accepted for, rather than a per-library count:
accepting one benign instance costs exactly that one name and leaves every other constant of
its library at zero. It is an allowlist keyed by declaration, argued row by row in review,
with a scope attached: a row covers one constant *under one library* and exactly the entry
points it lists, so `--update-baseline` over a partial `--root` set rewrites only those
libraries' rows and preserves the rest, and a row written for one sweep cannot green the same
name in another.

Its nine rows, over the production libraries and the swept tutorials, read off the emitted C
rather than off their names:

* `PFunctor.StepClass.instHasProdFinite`, `instHasSumFinite`, `instHasOptionFinite` and
  `instHasULiftProdFinite` — the `finite` `StepClass`'s product/sum/option mixins, whose
  fields are closures (`prod {A B} a b := @instFintypeProd A B a b`). The value names an
  enumeration builder, but under a lambda: the emitter lays each constant out as a static
  closure literal (`= (const lean_object*)&…___closed__0_value`) with no `_init_` function,
  and the module initialiser assigns none of them, so loading enumerates nothing. They are
  the price of the `isCompiledValue` over-approximation that clause documents, and the LLVM
  backend aside they are false positives the emitter proves are never evaluated at load.
* `Cslib.Turing.SingleTapeTM.instFintypeDirToCslib` — `Fintype Turing.Dir` written as
  `⟨{Dir.left, Dir.right}, …⟩`. Its module initialiser really does build the two-element
  `Finset` at load. It is kept computable on purpose: `card_dir : Fintype.card Turing.Dir = 2`
  closes by `decide`, which a `Fintype.ofFinite` route would make noncomputable, so the fix
  that removes the work would break the fact that uses it.
* `PolyFunExamples.BoundedController.boundary`, `pairBoundary` and `realization`, and
  `PolyFunExamples.SequentialGames.FourCoins.instFintypeOffer` — the finite enumerations the
  tutorials exist to exhibit: the observable boundary of a four-slot bounded controller and
  its dependent index (`Slots` has four elements, `card_slots = 4`), and a two-element offer
  in a sequential game. Each is assigned in its module initialiser, each is a handful of
  elements, and each is computable because the finite-state model and the game's `decide`
  arguments need it to be. Routing them through `Fintype.ofFinite` would idealise away the
  enumeration the tutorial is about.

A flagged constant outside these rows fails `--check` until its finiteness is routed through
`Fintype.ofFinite` (its `Prop`-valued argument leaves no compiled code at all — the only fix
that removes the work rather than moving it) or a new row is argued, one constant at a time,
in review.

Known limits, measured or constructed rather than assumed. The first two are about *size*,
which this gate cannot see at all; the next three about what it can and cannot name; the
rest about reach.

* It says nothing about how **large** an enumeration is, only that one is built. A `Fintype`
  on an eight-element type is flagged exactly like a `Fintype` on `Bytes 16`; that is what
  a baseline row, were one ever added, would be for.
* A value whose size is given as an **argument** rather than by a type is deliberately out of
  scope: `List.range n`, `Finset.range n`, `Multiset.range n`, `List.finRange n`,
  `Array.replicate n x`, `List.replicate n x`. The gate's subject is a cost fixed by a *type*,
  because that is the cost a reviewer cannot see at the site — `bundle.Y` says nothing about
  `2 ^ 128` — whereas `Finset.range (2 ^ 40)` carries its size in the diff that introduces it.
  This is a boundary, not a claim of safety. Gating that class would mean enumerating every
  size-taking constructor in the library, which has no principled boundary.

  One family sits on the line and is settled here rather than left implicit: `Array.ofFn`,
  `Vector.ofFn` and `List.ofFn` take their size from a `Fin n` **type index**, so by the
  letter of "fixed by a type" they would be in scope. They are out, on the rationale rather
  than the letter — the `n` is written at the application and is as visible as
  `Array.replicate`'s.
* It reads the value that runs, and only that value. A helper **function** that enumerates
  and is *called* from an initialiser is the same hazard and is not flagged — constructed:
  `def h (u : Unit) : Nat := (Finset.univ : Finset (Fin 3 → Bool)).card` with
  `def top : Nat := h ()` is accepted, because `top`'s value names only `h`, whose type is a
  `∀`. The class disjunct closes the *polymorphic* version of this (a helper that takes or
  returns a `Fintype` names one in the elaborated term), not the monomorphic one.
* A hand-rolled enumerator that names nothing from the library is not flagged — constructed:
  a `List (Fin 3 → Bool)` built by nested `List.flatMap` over `[true, false]` is accepted.
  The gate keys on named entry points and on types, so an enumeration written from scratch is
  invisible to it.
* A **closure** carries the enumeration past all three compiled-declaration tests, because
  the specialised function then consumes no enumeration class at all. The declarations that
  *do* carry `Fintype.piFinset` in their names are lifted closed terms, which the
  compiled-declaration clause excludes by construction. The route is left open and named
  rather than closed at the price of flagging any module that merely *contains* a monomorphic
  call to an enumeration function.
* A **specialisation** is caught only by what its name records, which is the chain of
  functions and not the instance. Three kinds are caught, each in the fixture: a
  specialisation of an entry point (`Fintype.card._at_.f.spec_0`), of the other class's
  accessor (`FinEnum.toList._at_.f.spec_0`, whose result type is a `List`), and of a *user*
  helper that takes an enumeration-class instance (`count._at_.f.spec_0`, where
  `count (α) [Fintype α]`). What is not caught is a specialisation of a function that consumes
  an enumeration **class the list does not name**; the instance itself is flagged where it is
  defined, so the module is not reported clean.
* Conversely, the values it reads are the kernel's, and it reads the whole value: an entry
  point that occurs only in a position the initialiser never evaluates is a false positive
  rather than a false negative — e.g. an entry point under a lambda the initialiser only
  allocates a closure for. Separating them would mean deciding which binders the initialiser
  forces, which is the emitter's job rather than a name test's. The summary reports the whole
  load-time population, so the margin between what is tested and what is flagged stays visible.
* `@[implemented_by f]` moves the hazard rather than hiding it: the attributed declaration is
  not compiled at all (so it never enters the load-time population), and `f` — which must have
  the same type, hence is itself a parameterless value — is flagged in its place.
* It sees only what the swept roots transitively import — the same blind spot
  `scripts/PolyFunAxiomSweep.lean` documents, with the same mitigation (pair it with the
  import-completeness gate).
* It is a static check on the environment: it imports with `loadExts := false` and does not
  enable initializer execution. Lean can execute an imported initializer through its
  interpreter even when no swept-library native code is linked, so linking only the tool is
  insufficient. The gate reads serialized constant and compiler-extension data without loading
  environment extensions. The side-effect fixture first proves its initializer executes in a
  normal Lean import, then verifies that the sweep leaves its marker absent. Enumeration
  fixtures independently check that this import mode still exposes registered initializer
  bodies and compiler-generated declarations.

Exit codes are a contract with CI — `1` is a ratchet verdict, anything else an infrastructure
failure — which is why `main` traps uncaught exceptions into `2`. The `opaqueValues` line of
the summary is the gate's own completeness claim: it counts load-time constants whose value
could not be read, and therefore were accepted without being looked at.

`scripts/test-initsweep.sh` exercises all of this against the `PolyFunInitSweepTestFixtures`
library, whose `Hazard` root carries seven modules — the plain instance and the
`noncomputable` spelling that flags the same auxiliary, the named instance no entry-point test
can see, the `initialize` body, the `decide` over a bounded quantifier that writes no instance
at all, the `opaque` value the kernel hides, and the specialisations with no environment
constant to read — against one negative control per clause and the baseline's accept / drop /
narrow / widen / re-scope / preserve behaviour.
-/
open Lean

namespace InitSweep

/-- Root modules swept when no `--root` is given: the production umbrella libraries, which are
the importable roots `scripts/PolyFunAxiomSweep.lean` also sweeps by default. The example,
tutorial and test roots have glob-based libraries with no single umbrella module, so they are
swept by explicit `--root` after `lake build` has built their oleans; see
`scripts/validate.sh`. -/
def defaultRoots : Array Name :=
  #[`PolyFun, `ToCslib, `ComplexityBackends]

/-- The constants whose appearance in an eagerly-initialised value means the initialiser
enumerates a type. Listed in source, with the reason each one is here, so the gate's reach is
auditable where the gate is rather than in a data file.

Each reason below is what the **emitted C** does for a load-time constant that names it, not
what its declaration looks like. The declaration alone is not enough: `FinEnum.toList` returns
a `List` and `FinEnum.card` is a field, and neither fact predicts what the initialiser does.

* `Finset.univ` — the enumeration itself; the elements of a type as a `Finset`. Its constant's
  `_init_` forces a closed term that builds the `Finset`.
* `Fintype.elems` — compiles to exactly the same thing: the projection is folded through the
  instance and the constant forces the same closed term `Finset.univ` does.
* `Fintype.card` — forces the enumeration in order to count it; its `_init_` chain ends in a
  `Fintype.card._at_.…` specialisation of the carrier.
* `Fintype.piFinset` — the product enumeration; this is what a `Fintype (Bytes 16)` initialiser
  builds.
* `Fintype.ofFinite` — the noncomputable route from a `Finite` proof to a `Fintype`. A constant
  naming it *and* carrying compiled code means the route that was supposed to erase the
  enumeration did not. It is the one name here that no other test would catch on the
  compiled-declaration route: its type takes no enumeration-class instance.
* `Fintype.ofEquiv` — transports an enumeration along an equivalence, so it inherits the size
  of the source type.
* `Set.toFinset` — enumerates the ambient type in order to filter it.
* `FinEnum.toList` — materialises the list of every element of a `FinEnum`, through
  `List.finRange` and `List.mapTR`. It is needed for the case the class test cannot see:
  `def xs : List Bool := FinEnum.toList Bool` uses an instance the defining module already
  materialised, so the builder filter in `entryPointsOf` drops the instance and this call is
  all that is left.
* `FinEnum.card` and `FinEnum.equiv` — the class's two fields, and **not** pointer reads. The
  compiler inlines the instance and constant-folds the projection through it, so
  `def n : Nat := FinEnum.card Bool` emits an `_init_` that re-runs `FinEnum.ofList`'s
  `xs.dedup` and `xs.length` over the element list, and never references the instance symbol at
  all; `FinEnum.equiv` is the same chain with the deduplicated list captured in both closures
  of the equivalence.

The list is an occurrence test on the elaborated term, and on its own it is a test of how the
hazard is *spelled*: `instance : Fintype bundle.Y := inferInstanceAs (Fintype (Bytes 16))`
names `Finset.univ` and `Fintype.piFinset` only because `inferInstanceAs` forces an auxiliary
that unfolds the instance. `enumerationClasses` is what makes the clause a class test. -/
def enumerationEntryPoints : List Name :=
  [`Finset.univ, `Fintype.elems, `Fintype.card, `Fintype.piFinset, `Fintype.ofFinite,
    `Fintype.ofEquiv, `Set.toFinset, `FinEnum.toList, `FinEnum.card, `FinEnum.equiv]

/-- Classes an instance of which can materialise a collection of the type's elements, so that
naming one of their *builders* in a load-time value means the collection is built then.

* `Fintype` qualifies unconditionally: `Fintype.elems : Finset α` is the collection, so every
  instance carries one.
* `FinEnum` qualifies through its constructors rather than its signature. Its fields are
  `card : ℕ` and `equiv : α ≃ Fin card`, which a hand-written instance can fill with a numeral
  and two closures (`instance : FinEnum USize where card := 2 ^ …; equiv := ⟨…⟩` materialises
  nothing) — but every Mathlib instance for a composite type is built by
  `FinEnum.ofList xs h = ofNodupList xs.dedup …`, which takes a **materialised list of every
  element**, deduplicates it, sets `card := xs.length` and captures the list in both directions
  of the equivalence. `FinEnum.prod`, `sum`, `fin`, `Finset.finEnum`, `Subtype.finEnum`,
  `instSigma` and `Quotient.enum` all go through it. A `FinEnum` on a composite carrier is
  therefore the same hazard as a `Fintype` on one, and
  `def p : FinEnum (Fin 2 × Fin 2 × Fin 2) := inferInstance` is flagged.
* `Encodable` and `Denumerable` are **out on their instance population, not on their fields.**
  The fields look innocent — `encode : α → ℕ`, `decode : ℕ → Option α` — but that is the same
  argument that fails for `FinEnum`, and it fails here too:
  `Encodable.encodableOfList l H` holds the materialised list in both closures, and
  `Fintype.truncEncodable` feeds `Finset.univ.1` into it. What keeps them out is what is built
  from those: `encodableOfList` is a `def` and not an instance, `Fintype.toEncodable` is
  `noncomputable` and deliberately not global, and every constructive route to an `Encodable`
  on a finite carrier names a `Fintype` or `Finset.univ` that the value clause already flags.
  This is a cost decision about which classes are worth their baseline rows, not a claim that
  no `Encodable` instance can hold a collection.

The clause closes every respelling of the hazardous instance — `instance : Fintype bundle.Y :=
Pi.instFintype`, the `abbrev` route, field-by-field construction, `Fintype.ofBijective`, a
helper that returns the instance, and `def ok : Bool := decide (∀ x : T, p x)`, which
enumerates `T` at load through `Fintype.decidableForallFintype` — none of which names any of
`enumerationEntryPoints`. -/
def enumerationClasses : List Name := [`Fintype, `FinEnum]

/-- The entry points and classes are written as unchecked name literals because this tool
imports only `Lean` — linking Mathlib into a gate that has to run after every build is not
worth it — so nothing at elaboration time checks that they exist. `checkEntryPoints` does it
instead, against the environment actually swept, and fails the run as an infrastructure error
rather than reporting a clean verdict. The gate therefore fails **closed**: if one of these is
renamed upstream, `--check` goes red until someone re-derives the list, instead of silently
matching nothing. -/
def checkEntryPoints (env : Environment) : Except String Unit := do
  let missing := (enumerationEntryPoints ++ enumerationClasses).filter fun n =>
    (env.find? n).isNone
  if !missing.isEmpty then
    throw s!"entry point(s) not present in the swept environment: {missing} \
      (they were renamed upstream, or the swept roots do not reach Mathlib; \
      re-derive `enumerationEntryPoints` / `enumerationClasses` in scripts/PolyFunInitSweep.lean)"
  return ()

/-- Whether the backend emits `n`'s own value into its module's initialisation function:
a compiled function declaration with no parameters. `@[extern]` declarations are excluded,
because the emitter calls the foreign symbol and the Lean-side value is dead code.

This over-approximates, deliberately and in the harmless direction. `emitDeclInit` skips a
parameterless declaration whose value is a simple ground expression or a lifted closed term,
laying it out as a static literal instead; both of those caches are non-persistent environment
extensions, so neither survives the olean import this tool does and neither can be consulted
from here. A literal cannot enumerate a type, so the surplus can only cost a false positive,
which is then a baseline row for a constant the emitter proves is never evaluated at load. The
LLVM backend has no such exemption at all, so there the mirror is exact. -/
def isCompiledValue (env : Environment) (n : Name) : Bool :=
  match Lean.IR.findEnvDecl env n with
  | some (.fdecl (xs := xs) ..) => xs.isEmpty
  | some (.extern ..) => false
  | none => false

/-- What loading a module makes `n` cost, and which constant holds the code that runs.
`none` when `n` costs nothing at load time.

`Lean.Compiler.LCNF.emitDeclInit` has exactly three emission sites and this mirrors them in
the emitter's own order: an `initialize do` block is called bare, an `initialize x : T ← e`
is called through its registered initialiser and assigned, and a parameterless declaration
is assigned from its `_init_` function. `initialize x : T ← e` stores `e` in a separate
constant and leaves `x` itself valueless, which is why the source of the value is reported
separately from the declaration that carries it — reading `x` alone would accept every
`initialize` in the repository without looking at anything. -/
def loadTimeSource (env : Environment) (n : Name) : Option (String × Name) :=
  if Lean.isIOUnitInitFn env n then
    some ("initialize", n)
  else if let some initFn := Lean.getInitFnNameFor? env n then
    some ("initialize", initFn)
  else if isCompiledValue env n then
    some ("value", n)
  else
    none

/-- Whether `n`'s type, after stripping `∀`s, is an application of one of
`enumerationClasses` — i.e. whether `n` *is* an enumeration of a type, or a function that
builds one. -/
def namesEnumerationClass (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some ci =>
    match ci.type.getForallBody.getAppFn with
    | .const c _ => enumerationClasses.contains c
    | _ => false
  | none => false

/-- The evidence that the value of `n` builds an enumeration: the `enumerationEntryPoints`
it names, in list order, followed by the constants it names whose type is an application of
an `enumerationClasses` member *and* which are not themselves parameterless compiled values,
sorted so the report and the baseline are deterministic.

The second half of that condition is what separates building an enumeration from mentioning
one. `Pi.instFintype`, `Fin.fintype`, `Fintype.mk` and `Fintype.ofBijective` all take
arguments, so naming one means this value applies it and pays for the result. `Bool.fintype`
takes none: its enumeration was built by the module initialiser of the module that defines
it, whoever mentions it afterwards, so a value that names it copies a pointer. It costs
nothing in reach: a parameterless enumeration inside a swept library is itself in the
load-time population and is flagged on its own account; one inside Mathlib is paid for when
Mathlib's module is loaded and is outside what this gate governs. `#[]` if it names none or
has no readable value. An `opaque` declaration is read like a `def`: `opaque x : T := v` hides
`v` from unification and not from the backend, which compiles `v` and assigns it in the module
initialiser like any other parameterless value. -/
def entryPointsOf (env : Environment) (n : Name) : Array String := Id.run do
  let some ci := env.find? n | return #[]
  let some value := ci.value? (allowOpaque := true) | return #[]
  let used := value.getUsedConstants
  let mut hits : Array String := #[]
  for e in enumerationEntryPoints do
    if used.contains e then hits := hits.push e.toString
  let classHits := (used.filter (fun u => namesEnumerationClass env u && !isCompiledValue env u))
    |>.map (·.toString) |>.qsort (· < ·)
  for c in classHits do
    if !hits.contains c then hits := hits.push c
  return hits

/-- Whether `n` is a closed term the compiler lifted out of a declaration's body.
`Lean.Compiler.LCNF.ExtractClosed` names every one of them `<parent>._closed_<n>` and
registers it in `closedTermCacheExt`, and `emitDeclInit` skips exactly the names in that
cache — so the name is the emitter's own exemption, recovered without the cache, which does
not survive an olean import. -/
def isLiftedClosedTerm (n : Name) : Bool :=
  match n.eraseMacroScopes with
  | .str _ s => s.startsWith "_closed_"
  | _ => false

/-- The functions a compiler-generated name was specialised from. The specialiser writes
`<specialised>._at_.<caller>.spec_<n>`, nesting as it goes, so cutting the name at its `_at_`
components gives one segment per function in the chain, each with that function at its head.

The concatenation is `Name.appendCore` rather than `++`: `Name.append` is macro-scope-aware,
so on a name carrying `_hyg` it drops the hygiene marker and panics through
`extractMacroScopes` while the tool still exits `0`. These are compiler-generated names being
taken apart, not hygienic names being re-scoped. -/
def specialisationSegments (n : Name) : Array Name := Id.run do
  let mut segments : Array Name := #[]
  let mut current : Name := .anonymous
  for c in n.components do
    if c == `_at_ then
      segments := segments.push current
      current := .anonymous
    else
      current := current.appendCore c
  return segments.push current

/-- Whether the telescope of `e` binds an argument whose type is an application of an
`enumerationClasses` member. -/
partial def bindsEnumerationClass : Expr → Bool
  | .forallE _ t b _ =>
    (match t.getAppFn with
      | .const c _ => enumerationClasses.contains c
      | _ => false) || bindsEnumerationClass b
  | _ => false

/-- Whether `n` *takes* an enumeration-class instance, so that applying it materialises that
instance's collection. This is the test that survives specialisation: the specialiser records
the function chain in the mangled name and specialises the instance away, so what a compiled
declaration returns says little, while what the function it came from consumes is a signal
that survives. It is a sufficient condition and not a complete one — an enumeration can enter
a specialised function through a **closure** instead, and then no segment consumes a class at
all; see the `@[specialize]` bullet in the known limits.

`Fintype.card`, `Fintype.piFinset`, `FinEnum.toList` and a user's `count (α) [Fintype α]` all
take one; `useFinset (s : Finset α)` does not, because its caller built the enumeration and
the caller is tested on its own account. -/
def takesEnumerationClassArg (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some ci => bindsEnumerationClass ci.type
  | none => false

/-- The evidence that a compiler-generated 0-arity declaration builds an enumeration: the
`enumerationEntryPoints` its mangled name was specialised from, any segment that is itself a
constant of an `enumerationClasses` type, and any segment that *takes* an enumeration-class
instance. There is no value to read — these declarations are not in the environment at all —
so the name is all there is, which is why this clause is an addition to the value test and
not a replacement for it.

The argument test is the one with reach on this route, and the only one whose reach the
fixture matrix demonstrates. Of the ten entry points, nine also take an enumeration-class
instance, so on a segment the list finds nothing the argument test would not; the tenth,
`Fintype.ofFinite`, is `noncomputable` and has no compiled code, so it can never *be* a
segment. The result test covers a segment that builds an instance without consuming one
(`FinEnum.ofList`, `Fin.fintype`). All three are kept because they are sound and free. -/
def irDeclEvidence (env : Environment) (n : Name) : Array String := Id.run do
  let segments := specialisationSegments n
  let mut hits : Array String := #[]
  for e in enumerationEntryPoints do
    if segments.any (e.isPrefixOf ·) then hits := hits.push e.toString
  for seg in segments do
    if (namesEnumerationClass env seg || takesEnumerationClassArg env seg)
        && !hits.contains seg.toString then
      hits := hits.push seg.toString
  return hits

/-- One constant the module initialiser evaluates. `library` is the swept root the
constant's module sits under, which is the scope a baseline row carries. `via` is `value`
when the declaration is itself the parameterless value the initialiser assigns,
`initialize` when the code that runs is an initialiser body registered for it, and
`ir-only` when the declaration is compiler-generated and has no environment constant at
all; `source` is the constant whose value was read; `entryPoints` is empty for everything
the gate accepts without a baseline row. -/
structure Entry where
  name : String
  module : String
  library : String
  via : String
  source : String
  entryPoints : Array String
  deriving ToJson

/-- What one sweep of the environment found. `loadTime` is the whole population the
entry-point test narrows: every constant whose module initialiser evaluates something. It
is reported in full under `--out` and deliberately not gated on. -/
structure Census where
  constants : Nat
  modules : Nat
  /-- Load-time constants whose value the sweep could not read, and which the name test
  therefore accepted without looking at anything. This is the gate's own blind spot; it is
  reported on every run so it cannot grow unnoticed. `definition`s, `theorem`s and `opaque`
  declarations all have a readable value, so what is left here is the kernel's valueless
  kinds — an axiom, or a constructor or recursor — reaching a parameterless compiled
  declaration. -/
  opaqueValues : Nat
  loadTime : Array Entry
  /-- Compiler-generated parameterless declarations that are not environment constants:
  specialisations, boxed numeric constants and their like, which the backend assigns in the
  module initialiser exactly as it assigns a constant's own value — unless the same
  closed-term and ground-expression exemptions apply, so this over-approximates in the same
  harmless direction as `isCompiledValue` does. The environment sweep cannot name any of them
  — that is what made them a blind spot before they were counted here and tested by name. -/
  irLoadTime : Nat
  /-- Those of `irLoadTime` whose mangled name carries an enumeration entry point, a
  constant of an enumeration-class type, or a function that takes an enumeration-class
  instance. -/
  irOffenders : Array Entry

/-- The load-time constants whose value builds an enumeration of a type, and the
compiler-generated declarations whose name says they do. -/
def Census.offenders (c : Census) : Array Entry :=
  c.loadTime.filter (!·.entryPoints.isEmpty) ++ c.irOffenders

/-- Enumerate every constant of every module under one of `roots` and apply the predicate.
A constant realised on demand can appear in several modules' `constNames`; it is counted
once, under the first module that carries it. -/
def census (roots : Array Name) : CoreM Census := do
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut constants := 0
  let mut modules := 0
  let mut opaqueValues := 0
  let mut loadTime : Array Entry := #[]
  let mut irLoadTime := 0
  let mut irOffenders : Array Entry := #[]
  for i in [0:env.header.moduleNames.size] do
    let mname := env.header.moduleNames[i]!
    let mdata := env.header.moduleData[i]!
    -- A module is attributed to the root it was swept under, not to its own first
    -- component, so `--root Foo.Bar` and the baseline agree on one key.
    if let some root := roots.find? (·.isPrefixOf mname) then
      modules := modules + 1
      -- The compiler-generated half of the module's initialisation work, which has no
      -- environment constant to read: parameterless IR declarations the backend assigns
      -- from `_init_` exactly as it assigns a constant's own value.
      for d in Lean.IR.declMapExt.getModuleIREntries env i do
        if let .fdecl (f := f) (xs := xs) .. := d then
          if xs.isEmpty && (env.find? f).isNone && !isLiftedClosedTerm f then
            irLoadTime := irLoadTime + 1
            let hits := irDeclEvidence env f
            if !hits.isEmpty then
              irOffenders := irOffenders.push {
                name := f.toString
                module := mname.toString
                library := root.toString
                via := "ir-only"
                source := f.toString
                entryPoints := hits }
      for c in mdata.constNames do
        if seen.contains c then continue
        seen := seen.insert c
        constants := constants + 1
        let some (via, source) := loadTimeSource env c | continue
        if ((env.find? source).bind (·.value? (allowOpaque := true))).isNone then
          opaqueValues := opaqueValues + 1
        loadTime := loadTime.push {
          name := c.toString
          module := mname.toString
          library := root.toString
          via := via
          source := source.toString
          entryPoints := entryPointsOf env source }
  return { constants, modules, opaqueValues, irLoadTime,
           loadTime := loadTime.qsort (fun a b => a.name < b.name),
           irOffenders := irOffenders.qsort (fun a b => a.name < b.name) }

/-- One accepted constant: a name, the library it was swept under, and the entry points it
is accepted for. Accepting a constant is not accepting its library — every other constant of
`library` stays at zero — and it is not accepting more than what was reviewed: a row covers
exactly the entry points it lists, so the same constant gaining a new one is a regression. -/
structure Accepted where
  name : String
  library : String
  entryPoints : Array String
  deriving FromJson, ToJson, Inhabited

/-- The committed baseline: the constants whose load-time enumeration has been reviewed and
accepted. -/
structure Baseline where
  accepted : Array Accepted
  deriving FromJson, ToJson

/-- Project the current census into baseline form, deterministically sorted. -/
def currentBaseline (offenders : Array Entry) : Baseline where
  accepted := (offenders.map fun e =>
    { name := e.name, library := e.library, entryPoints := e.entryPoints }).qsort
      (fun a b => a.name < b.name)

/-- Read and parse a baseline file. `none` means the file does not exist. -/
def readBaseline (basePath : String) : IO (Except String (Option Baseline)) := do
  if !(← System.FilePath.pathExists basePath) then
    return .ok none
  match Json.parse (← IO.FS.readFile basePath) >>= fromJson? (α := Baseline) with
  | .ok b => return .ok (some b)
  | .error e => return .error e

/-- Compare the current census against the committed baseline. Returns the exit code: `1`
iff some flagged constant is not covered by a row of the baseline — either because it is not
named there, or because it names an entry point the row does not list. A constant the
baseline does not mention is not accepted, so a hazard cannot be greened by deleting a row.
Rows scoped to a library outside `roots` are left alone: they belong to a sweep this run did
not perform. -/
def runCheck (cur : Census) (roots : Array Name) (basePath : String) : IO UInt32 := do
  let base ← match ← readBaseline basePath with
    | .error e =>
      IO.eprintln s!"initsweep: cannot parse baseline {basePath}: {e}"
      return 2
    | .ok none =>
      IO.eprintln s!"initsweep: baseline {basePath} not found; \
        create it with `lake exe polyfun-initsweep --update-baseline`"
      return 2
    | .ok (some b) => pure b
  let inScope (lib : String) : Bool := roots.any (·.toString == lib)
  let offenders := cur.offenders
  let uncovered := offenders.filter fun o =>
    match base.accepted.find? (fun a => a.name == o.name && a.library == o.library) with
    | none => true
    | some a => o.entryPoints.any (!a.entryPoints.contains ·)
  if !uncovered.isEmpty then
    IO.eprintln s!"initsweep: {uncovered.size} constant(s) build an enumeration of a type \
      when their module is loaded and are not accepted in {basePath}:"
    for o in uncovered do
      IO.eprintln s!"  {o.name}  ({o.module})  via {o.via} {o.source}  \
        names {o.entryPoints}"
    IO.eprintln "initsweep: a top-level constant of non-function type is evaluated when its \
      module is loaded, before any `main` runs. Route the finiteness argument through \
      `Fintype.ofFinite`: its `Prop`-valued `Finite` argument leaves no compiled code at \
      all, which is the only fix here that removes the work rather than moving it."
    IO.eprintln s!"initsweep: `noncomputable` is not a fix — it removes the instance's own \
      code and leaves the compiled auxiliary that carries the work. Adding a parameter is \
      not reliably a fix either: the compiler can lift a parameterless specialisation out \
      of a function whose result is a ground value, and that specialisation is initialised \
      at load like any other value — `def cardY (_u : Unit) : Nat := Fintype.card T` emits \
      one. Check the emitted C under `.lake/build/ir/` if you take that route."
    IO.eprintln s!"initsweep: if the enumeration is genuinely small, record it with \
      `lake exe polyfun-initsweep --update-baseline` and argue the row — one constant, not \
      one library — in review."
    return 1
  let stale := base.accepted.filter fun a =>
    inScope a.library &&
      (match offenders.find? (fun o => o.name == a.name && o.library == a.library) with
        | none => true
        | some o => a.entryPoints.any (!o.entryPoints.contains ·))
  if !stale.isEmpty then
    IO.println s!"initsweep: good news — {stale.size} baseline entr(y/ies) no longer build \
      what they were accepted for; run `lake exe polyfun-initsweep --update-baseline` to \
      shrink the baseline:"
    for a in stale do IO.println s!"  {a.name}"
  IO.println s!"initsweep: check passed ({offenders.size} flagged, all accepted in \
    {basePath})."
  return 0

/-- Rewrite the baseline from the current build. Rows scoped to a library this run did not
sweep are preserved verbatim, so `--update-baseline` with a partial `--root` set cannot
silently drop another library's accepted constants; refusing rather than guessing is why an
unparsable existing file is an error here. Adding a row is the escape hatch, and the diff is
one constant per line, to be argued in review. -/
def runUpdate (cur : Census) (roots : Array Name) (basePath : String) : IO UInt32 := do
  let preserved ← match ← readBaseline basePath with
    | .error e =>
      IO.eprintln s!"initsweep: cannot parse baseline {basePath}: {e}"
      IO.eprintln "initsweep: refusing to overwrite it — rows for libraries outside this \
        run's roots would be lost."
      return 2
    | .ok none => pure #[]
    | .ok (some b) => pure (b.accepted.filter fun a => !roots.any (·.toString == a.library))
  let rows := (preserved ++ (currentBaseline cur.offenders).accepted).qsort
    (fun a b => a.name < b.name)
  IO.FS.writeFile basePath ((toJson ({ accepted := rows } : Baseline)).pretty ++ "\n")
  IO.println s!"initsweep: wrote baseline to {basePath} \
    ({rows.size} accepted constant(s), {preserved.size} preserved from libraries not swept)"
  return 0

structure Config where
  roots : Array Name := #[]
  out? : Option String := none
  check : Bool := false
  update : Bool := false
  baseline : String := "scripts/polyfun_init_sweep_baseline.json"

def parseArgs : List String → Config → Except String Config
  | [], cfg => .ok cfg
  | "--check" :: rest, cfg => parseArgs rest { cfg with check := true }
  | "--update-baseline" :: rest, cfg => parseArgs rest { cfg with update := true }
  | "--out" :: path :: rest, cfg => parseArgs rest { cfg with out? := some path }
  | "--baseline" :: path :: rest, cfg => parseArgs rest { cfg with baseline := path }
  | "--root" :: mod :: rest, cfg =>
    parseArgs rest { cfg with roots := cfg.roots.push mod.toName }
  | arg :: _, _ => .error s!"initsweep: unknown or incomplete argument: {arg}\n\
      usage: lake exe polyfun-initsweep [--out FILE] [--check] [--update-baseline] \
      [--baseline FILE] [--root MOD]*\n      (--check and --update-baseline are mutually exclusive)"

end InitSweep

open InitSweep in
/-- Tool body. Exit codes are a contract with CI, which reads `1` as a ratchet verdict and
anything else as an infrastructure failure; `main` wraps this so an uncaught exception
cannot masquerade as the former. -/
unsafe def run (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args {} with
    | .ok cfg => pure cfg
    | .error e => IO.eprintln e; return 2
  if cfg.check && cfg.update then
    IO.eprintln "initsweep: --check and --update-baseline are mutually exclusive"
    return 2
  let roots := if cfg.roots.isEmpty then defaultRoots else cfg.roots
  initSearchPath (← findSysroot)
  let env ← try
      importModules (roots.map ({ module := · })) {} (trustLevel := 1024)
        (loadExts := false)
    catch e =>
      IO.eprintln s!"initsweep: cannot import root modules {roots}: {e.toString}"
      IO.eprintln "initsweep: roots are module names built by `lake build`, not library \
        names — a `submodules` glob with no umbrella module has no importable library name \
        — and two roots that each define `main` cannot be imported into one environment."
      return (2 : UInt32)
  match checkEntryPoints env with
    | .ok _ => pure ()
    | .error e => IO.eprintln s!"initsweep: {e}"; return (2 : UInt32)
  let (cur, _) ← (census roots).toIO { fileName := "<initsweep>", fileMap := default } { env }
  IO.println s!"initsweep: {cur.constants} constants across {cur.modules} modules \
    under {roots}"
  IO.println s!"  evaluated when their module is loaded: {cur.loadTime.size}"
  IO.println s!"  of those, with no readable value (blind spot): {cur.opaqueValues}"
  IO.println s!"  compiler-generated declarations beside them, initialised or laid out as \
    literals: {cur.irLoadTime}"
  IO.println s!"  building an enumeration of a type: {cur.offenders.size}"
  if let some out := cfg.out? then
    let report := Json.mkObj [
      ("roots", toJson (roots.map (·.toString))),
      ("constantCount", toJson cur.constants),
      ("loadTimeCount", toJson cur.loadTime.size),
      ("opaqueValueCount", toJson cur.opaqueValues),
      ("irLoadTimeCount", toJson cur.irLoadTime),
      ("irOffenders", toJson cur.irOffenders),
      ("loadTime", toJson cur.loadTime)]
    IO.FS.writeFile out (report.pretty ++ "\n")
    IO.println s!"initsweep: wrote report to {out}"
  if cfg.update then
    return (← runUpdate cur roots cfg.baseline)
  if cfg.check then
    return (← runCheck cur roots cfg.baseline)
  return 0

open InitSweep in
unsafe def main (args : List String) : IO UInt32 := do
  try
    run args
  catch e =>
    IO.eprintln s!"initsweep: internal error: {e}"
    return 2
