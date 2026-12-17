# Realizability By Admissible State Machines

`PolyFun/Realizability/` answers the question "can this program be run by a
machine whose transition functions satisfy a given predicate?" — generically in
the predicate. It connects a behavioral specification to constraints on its
implementation:

| Question | Where it is answered |
| --- | --- |
| *What* interaction does the program perform? | `PFunctor.FreeM p β` |
| *How* does a machine perform it? | `PFunctor.DynSystem.DynComputation p α β` |
| Do the two agree (and within what budget)? | `Implements` / `ImplementsWithin` |
| Is the machine's *machinery* allowed? | **this subtree** |
| How many rounds and how much space does it use? | `PolyRun` |

Instances include finite-state realizability and machines with computable
transitions. Polynomial time additionally needs bounds on the rounds and the space of
a run ([Polynomial Runs](#polynomial-runs)), fixed encodings, and a theorem that relates the step
class to a machine, which [`PolyFunFrontier`](../../PolyFunFrontier/README.md) proves for
multi-tape Turing machines.

## Where to start

The [bounded-controller tutorial](../../Examples/Tutorials/BoundedController.lean) starts with
two worker slots and proves a finite-state `DynSystem` realization. It also transports that
witness between a function-shaped occupancy vector and an equivalent Boolean pair boundary.
Its four-state carrier supports finite admission; it does not claim an IO, word-machine or
asymptotic resource bound.

| Task | Entry point |
|---|---|
| Define represented types and allowed functions | [StepClass](../../PolyFun/Realizability/StepClass.lean) |
| State a program realization with a fixed boundary | [Basic](../../PolyFun/Realizability/Basic.lean), [first-order maps](../../PolyFun/Realizability/Machine.lean) |
| Realize a non-returning dynamical system | [DynSystem](../../PolyFun/Realizability/DynSystem.lean) |
| Compose qualitative realizations | [Closure](../../PolyFun/Realizability/Closure.lean), [DynSystemClosure](../../PolyFun/Realizability/DynSystemClosure.lean) |
| Use finite, computable, or word-function instances | [Instances](../../PolyFun/Realizability/Instances.lean) |
| Prove that terms over a binding signature denote admissible functions | [Scoped](../../PolyFun/Realizability/Scoped.lean), [scoped programs](ipfunctor.md#binding-signatures-and-native-ir) |
| Change an encoding without changing admissibility | [Representation](../../PolyFun/Realizability/Representation.lean), [polynomial runs](../../PolyFun/Realizability/PolyRunInvariance.lean) |
| Compose admissible lenses, and treat represented interfaces as a category over lenses | [Interface](../../PolyFun/Realizability/Interface.lean), [category](../../PolyFun/Realizability/Interface/Category.lean) |
| Carry a polynomial run to another step class | [refinements that keep sizes](../../PolyFun/Realizability/PolyRun.lean), [PolyRunInvariance](../../PolyFun/Realizability/PolyRunInvariance.lean) |
| Bound the rounds and space of a machine, including loops over lists and counts | [PolyRun](../../PolyFun/Realizability/PolyRun.lean), [combinators](../../PolyFun/Realizability/PolyRunClosure.lean), [loops](../../PolyFun/Realizability/Loop.lean), [lists](../../PolyFun/Realizability/Loop/List.lean), [counts](../../PolyFun/Realizability/Loop/Iterate.lean) |
| Bound the rounds and space of a run, and run it as one machine | [PolyRun](../../PolyFun/Realizability/PolyRun.lean), [Iterate](../../PolyFun/PFunctor/Dynamical/DynComputation/Iterate.lean), [Polynomial Runs](#polynomial-runs) |

`Machine.lean` and `StepClass.lean` are independent; `Basic.lean` joins them.
`DynSystem.lean` is the non-returning substrate used by the UC bridge; it is
also re-exported by `Basic.lean`.

## `StepClass`: A Class Of Admissible Functions

```lean
structure PFunctor.StepClass where
  Str : Type u → Type v
  Hom : {A B : Type u} → Str A → Str B → (A → B) → Prop
  id_mem : ∀ {A} (a : Str A), Hom a a id
  comp_mem : Hom a b f → Hom b d g → Hom a d (g ∘ f)
```

A category of represented types and admissible functions. Its objects carry
both an underlying type and a selected `Str` value. It is a wide subcategory
of the category of these represented types with arbitrary functions, with a
faithful forgetful functor to `Type u`; it is not in general a wide subcategory
of `Type u` itself. For example, the finite-state class has no representation
of `Nat`. Two deliberate choices:

- **`Str` is data, not a proposition.** A resource bound only makes sense
  relative to a chosen representation: "`f` runs in polynomial time" is a
  statement about encoded inputs, not about the bare function.
- **`Hom` is a proposition.** Realizability only asks *whether* a step map is
  admissible. It records no code and no running time for it.

`StepClass.Hom.congr` transports admissibility along pointwise equality of
functions. It is the workhorse of the closure theory: a step map of a derived
machine is almost never *syntactically* the admissible combination one builds by
hand.

## Mixins, and what each one buys

| Mixin | Required by | Content |
| --- | --- | --- |
| `HasProd` | the core | the flattened transition has a product domain |
| `HasSum` | the core | the one-step readout lands in a sum |
| `HasOption` | the core | the flattened transition is *partial* |
| `IsDistributive` | `seqComp`, `call`, `withInput`, `sumElim`, `loop`, and the `PolyRun` combinators built on them | case analysis in a context |
| `HasULiftProd` | interleaving closure only | `ULift` regrouping of product states |
| `HasOptionGetD` | `PolyRun.substitute`, `PolyRun.substituteStateful` and their derivation rules | reading an optional value with a retained fallback, for the *total* transition |

They are kept out of `StepClass` so that a cost-bearing successor can require
different structure, and split so that each theorem asks for exactly what it
consumes.

`HasOption` carries both ends of the optional interface: `none_mem` (the
constantly-absent transition of a returned machine) and `some_mem` (wrapping a
present value), and from `some_mem` with `obindCtx_mem` the derived
`HasOption.omapCtx_mem` gives the *strength* of `Option` — acting on the
present branch while retaining a context — which product-state machines need
to step one component while freezing the other.  `HasULiftProd` is the one
representation-level mixin: `Str (ULift A × ULift B)` and
`Str (ULift (A × B))` represent different types, and no `Hom`-level axiom can
convert representation data between types, so the regrouping used by
universe-normalized composite states is its own obligation.

### Binary distributivity on represented types

`HasProd` and `HasSum` select binary products and coproducts of represented
types. `IsDistributive` makes the canonical binary distributivity map an
isomorphism: its field supplies one direction, and `codistrib_mem` derives
the other from products and sums. Mathlib's
`CategoryTheory.IsCartesianDistributive` uses the cogap orientation; the local
`distrib_mem` field states admissibility of its inverse.

Only binary structure is required. No terminal or initial representation is
assumed, so this is not a claim of all finite products/coproducts or an instance
of Mathlib's categorical class. `StepClass.Distributive` additionally bundles
optional values for the closure theory. The definitions keep chosen encodings
explicit because resource bounds depend on them.

The ordinary-import countermodel in
`PolyFunTest/Realizability/RepresentationBoundary.lean` represents types with
two distinct points. It has all the `Distributive` mixins and represents `Bool`,
but represents neither `Unit` nor `Empty`. Thus the missing nullary structure
cannot be inferred from the bundled assumptions.

A categorical adapter should use represented types as objects, not a
`MorphismProperty (Type u)` that forgets the representation arguments. Add such
an adapter when a consumer needs categorical theorems, supplying the missing
nullary structure where required; the current machine closure proofs use the
smaller concrete interface. Interfaces have such an adapter: `RepresentedInterface C`
takes interfaces with represented positions and answer indices as objects and admissible
lenses as morphisms, over `LensCat`
(see [Representation Invariance And Codability](#representation-invariance-and-codability)).

Distributivity is a real axiom, not a theorem: every bicartesian *closed* category
is automatically distributive because `X × (−)` is a left adjoint, but the
motivating classes have no exponentials.

### A note on the complexity-theory tradition

The complexity-native presentation of a class of functions is a **function
algebra** (Cobham 1965; Bellantoni–Cook 1992; Clote's handbook survey). Those are
*single-sorted*, so branching enters as a *base function* (`caseBit`,
Bellantoni–Cook's `C`) and distributivity is invisible. Making the axiom visible
is a consequence of being multi-sorted and representation-indexed. The closest
existing statement that a complexity class *is* a distributive category is
Cockett–Díaz-Boïls–Gallagher–Hrubeš (ENTCS 286, 2012), which exhibits PTIME and
LOGSPACE that way.

## The First-Order Step Maps

There are two related first-order boundaries.

For an arbitrary `DynSystem`, `DynSystem.Realization` constrains `expose` and a
chosen partial extension

```lean
update? : State × p.Idx → Option State
```

with a law saying that it returns the system's actual next state on every
enabled direction. Its behavior on mismatched tags is deliberately
unconstrained. This formulation does not require decidable equality on
positions, which is essential for `ProcessOver`: its positions are decorated
type trees containing types and functions. `DynSystem.ulift` first normalizes
the state, position, and direction universes into the one universe represented
by `StepClass`.

For a returning `DynComputation`, the stronger canonical maps below remain the
cost boundary used by free-program closure.

`DynComputation`'s dynamics live in `view : State → β ⊕ p.Obj State`, whose
second component stores a *function-valued* continuation and is *dependent* on
the exposed position. Neither shape can be constrained by a predicate on plain
functions, so `Machine.lean` re-presents the same dynamics first-order:

```lean
def head (M : DynComputation p α β) : M.State → β ⊕ p.A :=
  M.toDynSystem.expose

def update? [DecidableEq p.A] (M : DynComputation p α β) :
    M.State × p.Idx → Option M.State
```

`head` is not a new definition — it is *definitionally* the position map of the
machine's underlying lens. The public transport laws record the following
equalities; bare definitional checks in the owner module additionally guard their
implementation:

| Operation | Effect on `head` | Holds by |
| --- | --- | --- |
| `setInit g` | unchanged | `rfl` |
| `mapResult f` | `Sum.map f id ∘ head` | `rfl` |
| `wrap lens` | `Sum.map id lens.toFunA ∘ head` | `rfl` |

**`head`, not a `result?` / `expose` pair.** Splitting the readout into
`result? : State → Option β` and `expose : State → p.A` forces a `default`
convention at resolved states, and that convention breaks compositionality:
`(M.wrap lens).expose` is *not* `lens.toFunA ∘ M.expose`, because the two
disagree exactly at resolved states. `head` has no such wart. `result?`, `expose`,
and `stepD` remain available as derived compatibility and execution accessors;
they are not the canonical cost boundary.

**`update?` is partial, and that is load-bearing.** `none` means the pair is not a
step the machine can take: the state has already returned, or the answer is tagged
with a position the machine is not exposing. The total compatibility variant
`updateFlat`, derived as `(update? step).getD step.1`, does **not** compose across
a state coproduct with a handoff:

| answer tag | composite `updateFlat` | `Sum.inr (M₂.updateFlat (M₂.init v, i))` |
| --- | --- | --- |
| matches `M₂`'s exposed position | `Sum.inr (next₂ d)` | `Sum.inr (next₂ d)` ✓ |
| does not match | `Sum.inl s₁` | `Sum.inr (M₂.init v)` ✗ |

Reconciling those junk values would require the class to contain a decidable
equality test on interface positions — provably not derivable from products,
coproducts, and distributivity, since in the free distributive category on one
object `Hom(X × X, 1 ⊕ 1)` contains only the two constants, and `StepClass` has no
terminal object. With `none` both rows agree, the both-resolved case is subsumed
(`M₂.update?` is `none` at a resolved state), and `update?_seqComp_inl` becomes an
equation *unconditional in the answer index*. That is the whole reason for the
partiality; the only cost is `DecidableEq p.A`.

**The presentation is faithful.** `ofStep_step_eq_of_flat_eq`: a step function is
determined by the `head` and `update?` it induces. So constraining those two maps
plus `init` constrains the machine, not a lossy projection of it.

**Spell the step maps with combinators, never `match`.** `Sum.elim`,
`Option.getLeft?`, `Sigma.fst`, and `dite` all reduce by congruence over the
shared `view`. An auto-generated matcher instead abstracts the computation and
blocks unification across distinct input types. Owner-module definitional
canaries pin the intended representation sharing; downstream proofs should use
the corresponding public equations rather than depend on reducer alignment.

## The Boundary Is A Parameter, Never An Existential

```lean
structure Boundary (C : StepClass) (p : PFunctor) (α β : Type u) where
  input : C.Str α
  out : C.Str β
  pos : C.Str p.A
  idx : C.Str p.Idx
```

A `Boundary` is always a *parameter* of a realizability statement. Existentially
choosing its representations can hide computation in an encoding and weaken
the intended resource restriction. Pin the boundary or supply the explicit
translation certificates discussed below. A realization chooses its internal
state representation subject to the step-map admissibility requirements.

`pos` and `idx` are supplied independently. Nothing derives one from the other,
since a step class is not assumed to represent dependent sums.

## The Predicates

```lean
def IsRealizableBy (C) (bd) (program : α → FreeM p β) : Prop :=
  ∃ R : Realization C bd, R.machine.Implements program

def IsRealizableWithin (C) (bd) (program : α → FreeM p β) (k : ℕ) : Prop :=
  ∃ R : Realization C bd, R.machine.ImplementsWithin program k
```

A `Realization` bundles a machine, a representation of its hidden state, and
three admissibility proofs — for `init`, `head`, and partial `update?`. Constraining
`init` is what forbids smuggling precomputed advice into the initial state.

`IsRealizableWithin.isTotalRollBound` extracts a bound on the *program*'s query
depth from the machine, and `IsRealizableWithin.isRealizableBy` drops the budget.

## Polynomial Runs

A `Realization` bounds one step. A machine-level class also needs the number of steps and the size
of the state, both as functions of the input. `PolyRun C bd allows dom` (in
[`Realizability/PolyRun`](../../PolyFun/Realizability/PolyRun.lean)) is a realization with:

```lean
structure PolyRun (C) [C.HasProd] [C.HasSum] [C.HasOption] [C.HasSize] (bd) (allows)
    (dom : Set α) extends Realization C bd where
  rounds : α → ℕ
  resolves : ∀ input ∈ dom, machine.ResolvesInUnder allows (rounds input) (machine.init input)
  rounds_poly : IsPolyBounded bd.input rounds
  space : α → ℕ
  space_le : ∀ input ∈ dom, ∀ reached, machine.ReachableUnder allows (machine.init input) reached →
    HasSize.size state reached ≤ space input
  space_poly : IsPolyBounded bd.input space
```

The set `dom` is a precondition on the input. The two bounds on runs, `resolves` and `space_le`,
are asked for only at the inputs in `dom`. The realization, the polynomial bounds `rounds_poly` and
`space_poly`, and the implementation of a program concern every input. `PolyRun.mono` passes to a
smaller set, and `Set.univ` asks for both bounds at every input. A composite asks for each part only
where that part runs: the continuation of a bind runs only at the values the first part can return
([below](#from-programs-to-polynomial-runs)).

`HasSize` gives each represented value an encoded size, and `IsPolyBounded a f` says that
`f x ≤ c * (size a x + 1) ^ d`. `PolyRun` needs nothing more.
The class `IsPolySize` adds four laws on the sizes. The output of an admissible map has size
polynomial in the size of its input (`size_hom`), and a pair has size polynomial in the sizes of its
components (`size_prod_le`). The payload of a sum, and the value inside a present optional value,
have size polynomial in the size of the whole value (`size_sum_payload`, `size_option_payload`). An
admissible map need not reach that payload, since case analysis on a sum needs a map for each side
and a step class need not have constant maps. Under these laws a bound on the size of a reachable
state bounds the size of what an admissible step computes from it, and of the values that sums and
optional values carry. At `StepClass.multiTapePolyTime` in `PolyFunFrontier`, sizes are encoding
lengths, and `multiTapePolyTime.instIsPolySize` proves the four laws. For an admissible map,
`Hom.isPolyBounded_size` bounds the size of its result by a polynomial in the size of its argument,
and `isPolyBounded_size_inl`, `isPolyBounded_size_inr` and `isPolyBounded_size_some` for the
injections into sums and optional values. In the other direction, `exists_size_le_size_inl`,
`exists_size_le_size_inr` and `exists_size_le_size_some` bound a payload by its injection. The
transition also reads the answer index, so `Realization.exists_size_update?_le` bounds the size of
its result by a polynomial in the sizes of the state and the index.

The rounds bound excludes a loop of exponentially many free steps. The space bound excludes a state
that outgrows every polynomial in the input, which per-step admissibility allows;
`not_exists_polyRun_call_snd` in `PolyFunTest/Realizability/PolyRunClosure.lean` shows it for a call
whose answers have no polynomial bound. Every step of a `DynComputation` returns or exposes a query,
so work between queries happens inside an admissible step map, or as a query to a summand with a
trivial answer (a silent step), which counts as a round. The answer relation `allows` limits the
runs a bound must cover. When `allows` admits no answer at some query, the bounds hold vacuously
beyond it, so a machine-level theorem takes `allows` from a handler whose answers always exist.

For a machine that implements a program, the rounds can be read off the program. By
`Implements.resolvesInUnder_init_iff_costUnder_le`, the machine returns within `k` rounds along
allowed answers from the initial state of `input` exactly when
`FreeM.costUnder (fun _ => 1) allows (program input)` is at most `k`. That unit-charge cost counts
the calls on the worst allowed branch, and a call with no allowed answer counts once on both sides.
`PolyRun.ofImplements` builds a `PolyRun` from a realization, a program it implements, a polynomial
`rounds` that bounds this cost on every input in `dom`, and the space fields.
`PolyRun.ofChargeBound` takes instead a natural-number charge bound,
`IsChargeBoundUnder (fun _ => 1) allows (rounds input)` on every input in `dom`, which says that
every allowed branch makes at most `rounds input` calls. `FreeM.isChargeBoundUnder_natCast_iff`
moves such a bound between `ℕ` and an ordered semiring that contains it, such as `ℕ∞`.
`PolyRun.withRounds` takes such a bound as the new rounds of an existing run of the program, and
keeps its realization and space.

A run against a handler gives the handled program when the handler respects the allowed answers.
`handler.CongrUnder allows` says that binding the handler's answer into two continuations that
agree on the allowed answers gives the same computation. In a monad with
`WeaklyLawfulMonadAttach`, `Handler.congrUnder_of_canReturn` derives it when every answer the
handler can return is allowed. Every handler satisfies it when every answer is allowed
(`Handler.congrUnder_true`). Suppose the machine implements `program` and returns within `n`
rounds along allowed answers from the initial state of `input`. Then `Implements.runWithInput_eq`
says that the `n`-query run is the handled program:

```lean
M.runWithInput handler n input = some <$> (program input).liftM handler
```

The same run is an iteration of one step.
[`DynComputation/Iterate`](../../PolyFun/PFunctor/Dynamical/DynComputation/Iterate.lean) defines
`stutterStep handler`, which moves a state that exposes a query to its successor at the handler's
answer and leaves a returned state where it is, and `result?`, which reads off a returned value.
`Nat.iterateM n` runs a monadic step `n` times, and `map_result?_iterateM_stutterStep` identifies
`M.result? <$> Nat.iterateM n (M.stutterStep handler) state` with `M.runWith handler n state`.
`Implements.map_some_liftM_eq_map_result?_iterateM_stutterStep` is the handled-program theorem in
this form. Under the same condition on the handler, `exists_iterateM_stutterStep_eq_val_map` factors
the iteration through the states that are `ReachableUnder allows` from its start. The space bound of
a `PolyRun` therefore covers every state that the iteration from an initial state can produce.

[`Realizability/PolyRunClosure`](../../PolyFun/Realizability/PolyRunClosure.lean) builds runs from
smaller ones. Each combinator extends the realization of the same construction in
[`Realizability/Closure`](../../PolyFun/Realizability/Closure.lean), and an `implements_` theorem
names the program that its machine implements:

| Combinator | Program | Rounds | Extra hypotheses |
|---|---|---|---|
| `PolyRun.ofFn hf` | `pure (f input)` | `0` | `IsPolySize` |
| `R.mapResult hg` | `FreeM.map g (program input)` | those of `R` | none |
| `R.precomp hf` | `program (f input)` | those of `R` at `f input` | `IsPolySize` |
| `PolyRun.call hquery hanswer htag out_le` | one call `query input`, then `answer (input, index)` | `1` | `IsDistributive`, `IsPolySize`, the tag test `(Lens.id p).IsAdmissible`, and `out_le` |
| `R.withInput` | `FreeM.map (·, input) (program input)` | those of `R` | `IsDistributive`, `IsPolySize` |
| `R₁.seqComp R₂ hret` | `(program₁ input).bind program₂` | those of `R₁`, plus the largest rounds of `R₂` at a result of `R₁` | `IsDistributive`, `IsPolySize`, and `hret` |
| `R₁.seqCompWithInput R₂ hret` | `(program input).bind fun value => next (value, input)` | as for `seqComp` | `IsDistributive`, `IsPolySize`, and `hret` |
| `R₁.sumElim R₂` | `Sum.elim program₁ program₂ input` | those of the run that runs | `IsDistributive`, `IsPolySize` |
| `R₁.branch R₂ htest` | `Sum.elim program₁ program₂ (test input)` | those of the run that runs | `IsDistributive`, `IsPolySize` |
| `R.wrap hlens contract` | `(program input).mapLens lens` | those of `R` | `lens.IsAdmissible` and `contract` |

The domain of a combinator follows its construction. `PolyRun.ofFn` gives a run on every domain, and
`PolyRun.call` on every domain at whose inputs `out_le` holds. `mapResult`, `withInput` and `wrap`
keep the domain of `R`, and `R.precomp hf` has the preimage `f ⁻¹' dom`. `R₁.seqComp R₂ hret` has
the domain of `R₁`, and `hret` says that every value `R₁` returns at a state reachable from an input
in that domain lies in the domain of `R₂`. `R₁.sumElim R₂` has the sum inputs whose payload lies in
the domain of the run on its side, `{input | Sum.elim (· ∈ s) (· ∈ t) input}`, and `branch` the
inputs whose test lands there.

`out_le` bounds the size of the result at every allowed answer of the call of an input in the domain
by a polynomial in the input. The states after the call hold those results, and an interface can
allow answers of any size, so the space bound needs it.
`PolyRun.exists_size_answer_le_of_size_idx_le` derives `out_le` from a polynomial bound on the size
of the allowed answer indices. `out_le` can also hold when no such bound exists: under the relation
that allows every answer, an answer map that returns the smaller of the input and the answer meets
it. The `contract` of `wrap` pulls every answer that the new relation allows back to an answer that
the old one allows. `PolyRun.inl` and `PolyRun.inr` are `wrap` along `Lens.inl` and `Lens.inr`,
which embed a run into one summand of a sum of interfaces. `PolyRun.ofReachableBound` takes as space
the largest size of a reachable state. It needs only a polynomial bound on those sizes, so a
construction can state its bound with existential constants. `isPolyBounded_size`,
`isPolyBounded_const`, `IsPolyBounded.mono`, `IsPolyBounded.add` and `IsPolyBounded.mul_succ_pow`
assemble such bounds. `IsPolyBounded.comp` and `IsPolyBounded.sumElim` carry them along an
admissible map and through a case analysis on a sum, and `IsPolyBounded.exists_le_of_size_le`
through a polynomial bound on the size of an argument.

In a sequential composition the second run starts at a result of the first, and its rounds and space
are polynomial in the size of that result. `PolyRun.exists_result_le` bounds that size by a
polynomial in the input, at every input in the domain of the first run. The first run's state at a
return fits its space bound, the readout is admissible, and `exists_size_le_size_inl` bounds a
returned value by its injection into `β ⊕ p.A`. `R₁.seqComp R₂` has as rounds those of `R₁` plus the
largest rounds of `R₂` at a value that `R₁` returns at a reachable state, and as space the largest
size of a reachable state. The second run reads `bd.mid outRep`, the results of the first.
`R.withInput` carries the input beside the state of `R` and returns the pair `(value, input)`, as
`DynComputation.withInput` does. `R₁.seqCompWithInput R₂` is `R₁.withInput.seqComp R₂`, so its
second run reads `bd.strongMid outRep`, that same pair.

`R₁.sumElim R₂` runs `R₁` on the payload of a left input and `R₂` on the payload of a right input,
on `DynComputation.sumElim`. `R₂` has the boundary `bd.withInput inputRep`, and the composite reads
the sum representation `S.sum bd.input inputRep`. The payload of a sum has size polynomial in the
size of the sum, so the rounds `Sum.elim R₁.rounds R₂.rounds` stay polynomial. `R₁.branch R₂ htest`
is `(R₁.sumElim R₂).precomp htest`, for an admissible test `test : δ → α ⊕ γ`. Each branch reads its
payload only. A branch that also reads the input takes a test that pairs each payload with the
input. `IsDistributive.withInput_mem` makes the paired test admissible when the original test is.
The lemmas of
[`DynComputation/BoundedClosure`](../../PolyFun/PFunctor/Dynamical/DynComputation/BoundedClosure.lean)
give the resolution and the reachable states of each construction.

### Loops

`DynComputation.loop tick B`, in
[`DynComputation/Loop`](../../PolyFun/PFunctor/Dynamical/DynComputation/Loop.lean), runs a body
`B : DynComputation p σ (σ ⊕ β)` from a loop state. When the body returns `Sum.inl next`, the loop
makes the call `tick` and starts the body again at `next`. When it returns `Sum.inr value`, the loop
returns `value`. The call between iterations is needed because a state's view is computed in one
step: restarting the body at `next` within the same view would recurse without bound when the body
returns at once with another loop state, so each restart takes a round.
`Implements.loop` says that the loop implements every family of programs that satisfies the
unfolding equation: run the body's program, and at `Sum.inl next` make the call `tick` and continue
at `next`. `behavior_loop_init_eq_of_invariant` asks for the equation only on an invariant of loop
states that every iteration keeps along every answer, and gives the behavior from its states.

[`Realizability/Loop`](../../PolyFun/Realizability/Loop.lean) makes the loop admissible and
polynomial. `Realization.loop` keeps the body's state representation. It needs the constant map
`fun _ => tick` on loop states to be admissible, and the tag test `(Lens.id p).IsAdmissible` of
`Realization.call`. `PolyRun.loop` starts the loop at `start input`, for an admissible `start`. Its
body is a polynomial run on the boundary `(bd.withInput stateRep).withOut (S.sum stateRep bd.out)`,
and the run bounds rounds and space from two facts about the loop states:

- An `invariant input` holds of `start input` and is kept by every iteration. It bounds the size of
  a loop state by a polynomial in the size of the input (`invariant_le`). This is what keeps the
  state from growing across iterations, which bounds on each iteration alone do not give. These
  facts are asked for at the inputs in the domain of the loop, and every loop state of the invariant
  lies in the domain of the body (`invariant_mem`).
- A `measure` decreases along every iteration, and a polynomial in the input bounds it at
  `start input` for the inputs in the domain of the loop (`measure_le`).

The facts about iterations are stated on the body's program, as a weakest precondition over the
allowed answers. `Implements.post_of_reachableUnder`, in
[`DynComputation/Charge`](../../PolyFun/PFunctor/Dynamical/DynComputation/Charge.lean), carries them
to the states that the machine reaches. From an input in its domain the loop returns within
`(measure (start input) + 1) * (r + 1)` rounds, where `r` is the largest number of rounds of the
body at a loop state of the invariant, and its space is the largest size of a state it reaches.
Outside the domain the rounds are zero.

Two files specialize the loop to common shapes. Their bodies are built from `branch`, `ofFn`,
`precomp`, `withInput` and `mapResult`, and each step is a polynomial run that reads the input and
may make calls. The loop state carries the input. The step of a fold reads the input, the
accumulator and the element. The step of a search reads the input and the element, and the step of
an iteration reads the input and the value. A step that ignores the input is `precomp` of a run
along the second projection.

| Run | Program | Representation |
|---|---|---|
| `PolyRun.foldlM` | `List.foldlM` over `list input` from `init input`, with a call to `tick` after each step | `IsListRep elemRep listRep` |
| `PolyRun.findSomeM?` | `List.findSomeM?` over `list input`, with a call to `tick` after each failed step | `IsListRep elemRep listRep`, and a case analysis of an optional result |
| `PolyRun.iterateM` | `Nat.iterateM (count input)` from `init input`, with a call to `tick` after each step | `IsNatRep natRep`, and a rank that each step lowers |

`IsListRep` asks for an admissible case analysis of a list into the empty list or its head and tail,
and for sizes that grow with each element, which bound the length of a list by its size, so the
number of iterations is polynomial. `IsNatRep` asks for an admissible test for zero with the
predecessor, and for sizes monotone in the count, as unary and binary counts have. A binary count
is not bounded by its size, so the iteration takes a rank instead: a number, read from the input,
the value and the steps left, that each step lowers along allowed answers and that a polynomial in
the size of the input bounds at the start. The steps left are a rank when the count is polynomial
in the size of the input, as a unary count is, and `IsPolyRealizableOn.iterateM_of_le_size` and
`IsPolyRealizableWithSilentOn.iterateM_of_le_size` take them as the rank when each count is at most
its size; the cost left of a loop whose steps each cost at least one is a rank whatever the count.
The fold and the iteration take an invariant on the accumulator for the space bound, which also sees
the input and the rest of the list or the number of steps left. It must bound the accumulator only
at suffixes of `list input`, or at counts up to `count input`. Each step runs on its own domain. For
the fold and the iteration, `invariant_mem` puts the arguments of every step in it. For the search,
`hmem` puts the input with each element of the list in it. `PolyRun.iterateM` is at universe `0`,
where counts live. In
`PolyFunFrontier`, `StepClass.isListRep_encList`, `StepClass.isNatRep_encUnary` and
`StepClass.isNatRep_encNat` give these representations for framed lists, unary numbers and binary
numbers at `StepClass.multiTapePolyTime`, and
`StepClass.optionCases_mem_multiTapePolyTime` gives the case analysis that the search needs.

A `PolyRun` is the certificate that machine-level adequacy consumes. In
[`PolyFunFrontier`](../../PolyFunFrontier/README.md), `PolyRun.isPPTOn` proves that a polynomial run
on every input at `StepClass.multiTapePolyTime` against a strict PPT handler is cslib-frontier's
`IsPPTOn` for the handled program it implements. A run on a smaller domain `dom` gives `IsPPTOn` on
the inputs in `dom`, encoded through `(Function.Embedding.subtype (· ∈ dom)).trans bd.input`
(`PolyRun.isPPTOn_subtype`): precomposed with the inclusion of `dom`, it is a run on every input of
the subtype. The proof runs the machine as a loop of `stutterStep` for a
polynomial envelope of `rounds`, certifies the loop with cslib-frontier's `IsPPTOn.iterate_spec`
with reachability by allowed answers as the invariant and `space` as the size bound, and reads the
law off `Implements.map_some_liftM_eq_map_result?_iterateM_stutterStep` at `PMF`.
`Handler.isPPTOn_of_finite_cases` supplies the handler hypothesis for a handler that answers
finitely many tagged kinds of request, each with a strict PPT procedure. The same handler
certificate bounds the results of a call at the answers the handler can give, which is the
hypothesis `out_le` of `PolyRun.call` on every domain (`PolyRun.exists_size_answer_le_of_isPPTOn`).
`Lens.isAdmissible_id_multiTapePolyTime` gives the tag test of a call once the position of an index
can be read off in polynomial time. A call against such a handler then needs only polynomial-time
maps: its query, its answer map and the map that reads the position of an index.
`MachineRealization.ofIsPPTOn`, in `PFunctor/Free/Realization`, chooses from the resulting `IsPPTOn`
proof one finite-control fair-coin machine and one polynomial clock for the handled program.

Over a signature with finitely many kinds of request, the handler certificate and these maps follow
from the signature. In `Realizability/Adequacy/Sigma`, the signature is the indexed sum
`PFunctor.sigma fun t => monomial (Payload t) (Answer t)` over a finite type of kinds, and the
handler is `Handler.sigma` of one procedure per kind. Requests are encoded by
`encSigma encKind encPayload`, the framed kind followed by the payload, and answered requests by
`PFunctor.encSigmaIdx`, the framed request followed by the answer in the encoding of its kind.
`Handler.isPPTOn_sigma` turns a strict PPT certificate for each procedure into the handler
certificate. A signature written as an inductive type of requests `P`, with an answer type for each
constructor, is presented by kinds through an equivalence
`e : PFunctor.sigma (fun t => monomial (Payload t) (Answer t)) ≃ₚ P`, and the indexed sum itself by
`PFunctor.Equiv.refl`. `SigmaAccess e` bundles the handler certificate with the maps that calls use:
reading the request of an answered request, building a request of each kind from its payload, and
reading an answer of each kind. `SigmaAccess.of_isPPTOn` proves it for the indexed sum at these
encodings. `SigmaAccess.of_equiv` carries it to a presented interface whose handler answers each
request with the law of the procedure of its kind, at the encodings of the indexed sum read through
`e`. `PolyRun.handledCall` is the call of one kind `t`, at the payload `payload input`, followed by
`g (input, answer)` at the typed answer, on every domain. It needs only that `payload` and `g` run
in polynomial time, and it takes one round (`PolyRun.handledCall_rounds`).
`PolyRun.implements_handledCall` names its program, which makes the request
`e.equivA (sigma.mk t (payload input))` and applies `g` to the input and the answer read back
through `e.equivB`. Such calls chained by `PolyRun.seqCompWithInput` give the run of a program that
makes several requests, and [the next section](#from-programs-to-polynomial-runs) derives the same
without writing a run. A call rule over `P + y`, such as `isPolyRealizableWithSilentOn_call`, takes
an answer map on the answer indices of `P + y`. `SigmaAccess.exists_answer_silent` gives one for
each kind at the silent encoding: it reads the answer of that kind and returns a fixed answer
elsewhere. The decidable equality on positions that a run needs is an instance on the
indexed sum (`PFunctor.sigma.instDecidableEqA`), and a derived one on an inductive type of requests.
The polynomial-time maps on dependent pairs at a fixed index that these proofs use are staged for
cslib-frontier under `PolyFunFrontier/ToCslibFrontier/`.

In `Realizability/Adequacy/Oracle`, `PolyRun.isOraclePPTOn` proves the oracle form: a polynomial run
on every input over cslib-frontier's word oracle interface that draws fair bits (`UsesFairCoins`)
and reads a polynomially bounded prefix of each reply (`ReadsReplyPrefix`) is `IsOraclePPTOn` for
the program it implements. At a draw its step samples a fair bit. At a call it makes one query with
cslib-frontier's `IsOraclePPTOn.query_take`, which keeps only the prefix of the reply; the step has
one branch for each of the finitely many operations. `IsOraclePPTOn.iterateWith_spec` certifies the
loop with reachability by any answers as the invariant. For each stateful oracle, the law comes from
`Implements.map_some_liftM_eq_map_result?_iterateM_stutterStep` at `StateT State PMF`, against the
handler that answers draws uniformly and calls by the oracle. Conversely, every `IsOraclePPTOn`
program has the interaction law of a program implemented by such a run
(`exists_polyRun_of_isOraclePPTOn`, below).

Programs are rarely written against the word oracle itself. In
`Realizability/Adequacy/OracleDerivation`, `PolyRun.isOraclePPTOn_mapLens` takes a run over any
interface `p` and a lens `lens : Lens p (wordOracle Operation)` that sends each position to a draw
or a call on a word, and each word reply back to an answer of `p`. Four conditions on the lens make
the relabelled program `program.mapLens lens` strict oracle PPT:

* it is admissible into the standard word boundary `wordBoundary`;
* every answer it pulls back is one the run covers;
* it reads at most `cap position` bits of a reply, for a `cap` computed in unary in polynomial
  time (`Lens.ReadsReplyPrefix`);
* the program's draws become fair bits.

The run relabelled along the lens has the same states, so its space bound limits `cap` at every
reachable state (`PolyRun.exists_limit`) and `ReadsReplyPrefix` holds.
`IsPolyRealizableWithSilentOn.isOraclePPTOn_mapLens` gives the same certificate to a derivation
with silent calls, for the program as written: each silent call becomes a fair bit that the run
discards, which changes no run against any oracle.

A typed interface reaches the word oracle along the lens of a cslib-frontier codec, `Lens.ofCodec`
in `Realizability/Adequacy/OracleCodec`. A query goes to its request, and a reply comes back as the
decoding of its first `cap q` bits; cslib-frontier's `OracleCodec.toWord` is this relabelling. The
lens is admissible from `typedBoundary` under the premises of cslib-frontier's
`IsOraclePPTOn.queryWord`. So the derivation stays over the program's own typed interface, where
typed answers bound the state without any bound on word replies, and
`IsPolyRealizableWithSilentOn.isOraclePPTOn_ofCodec` makes the lowered program strict oracle PPT.
That the lowered program runs as the typed one against the codec's word oracle is handler
transport along the lens (`runWith_wordOracle_mapLens_ofCodec`); it does not mention machines.

`Realizability/Adequacy/OracleConverse` proves the converse for derivations. The certificate of an
`IsOraclePPTOn` program is a finite-control machine with a polynomial clock. cslib-frontier runs
it as a loop of one step on finite configurations, with each reply cut to the clock
(`finiteRunFrom_take_runOracle`). That loop is written over the clocked interface `clockedOracle`
of `Realizability/Adequacy/OracleClock`, in which a call names how many reply bits it reads. The
budget sits in the call because the clock grows with the input, and a bound fixed by the call
alone (`replyBounded`) cannot. The loop is derived: one step by `branch`, the call rule and
`bindWith` on the configurations within cslib-frontier's space bound, and the loop by the counted
loop rule. Relabelled along `clockLens`, the loop is the machine's run. So
`exists_clockedDerivation_of_isOraclePPTOn` gives every oracle PPT program the law of a derivation,
and `exists_polyRun_of_isOraclePPTOn` gives it the law of a polynomial run with the premises of
`PolyRun.isOraclePPTOn`.

The converse equates laws against every stateful oracle, not programs. Turning each coin into a
request need not preserve the class: a program that draws and discards exponentially many coins can
have a polynomial law, while its coin-request form would make exponentially many calls, beyond the
query bound of `IsOraclePPTOn`. This is argued, not proved. `exists_coinRequests_of_isOraclePPTOn`
gives instead an oracle PPT representative over the word oracle with an operation `none` added. The
representative asks `none` wherever the machine draws a coin, and against an oracle that answers
`none` with a fair bit (`coinOracle`) it runs as the program.

### From programs to polynomial runs

A `PolyRun` is data: its machine, its rounds and its space. A proof that a program runs in
polynomial time usually follows the program instead. `IsPolyRealizableOn C bd allows dom program`,
in [`Realizability/PolyRun`](../../PolyFun/Realizability/PolyRun.lean), says that the machine of
some polynomial run on `dom` implements `program`. The combinators of `PolyRunClosure` give a rule
for it for each program form, stated on the program as a user writes it with `pure`, `<$>` and
`>>=`:

| Rule | Program | Boundary of the conclusion | Domain of the conclusion |
|---|---|---|---|
| `isPolyRealizableOn_ofFn hf` | `pure (f input)` | `bd` | any |
| `h.mapResult hg` | `g <$> program input` | `bd.withOut outRep` | that of `h` |
| `h.precomp hf` | `program (f input)` | `bd.withInput inputRep` | `f ⁻¹' s` for `h` on `s` |
| `isPolyRealizableOn_call hquery hanswer htag out_le` | `FreeM.lift (query input) >>= fun direction => pure (answer (input, ⟨query input, direction⟩))` | `bd` | any on which `out_le` holds |
| `h₁.bindWith h₂` | `program input >>= next input` | `bd.withOut outRep` | that of `h₁` |
| `h₁.branch h₂ htest` | `Sum.elim program₁ program₂ (test input)` | `bd.withInput testRep` | `{input \| Sum.elim (· ∈ s) (· ∈ t) (test input)}` |
| `h.wrap hlens contract` | `(program input).mapLens lens` | `bd.withInterface posRep idxRep` | that of `h` |

In `bindWith`, `h₂` is a derivation for the continuation on `bd.strongMid outRep`: it reads the
result of `program` paired with the input, `(value, input)`. A chain of binds therefore nests these
pairs, and the last value bound is the first component. The continuation is needed only where it
runs, at the pairs of an input in the domain `s` of `h₁` and a value that `program` can return there
along allowed answers:

```lean
{pair | pair.2 ∈ s ∧ pair.1 ∈ (program pair.2).reachableUnder allows}
```

Those values are the support of the program on the interface restricted to the allowed answers,
`MonadAttach.support ((program input).restrict allows)` (`FreeM.support_restrict`, through the
exact `MonadAttach` instance of free programs). A call whose only allowed answer is `0`, followed
by a loop that doubles its value `n` times, has a polynomial run this way, since the loop starts at
`0` ([`PolyFunTest/Realizability/Derivation`](../../PolyFunTest/Realizability/Derivation.lean)).
At a pair with a nonzero value the loop's invariant fails at the start. From the value `1` the loop
returns `2 ^ n`, and a run on every pair would have to bound that return by a polynomial in `n`; the
regression argues this in prose and does not prove that no such run exists. For another program,
`not_exists_polyRun_scaleCall` in
[`PolyFunTest/Realizability/Loop`](../../PolyFunTest/Realizability/Loop.lean) does prove a
separation of this kind: no polynomial run on every pair extends the realization of a call whose
result is its answer scaled by the second component. The rules for `pure` and for calls hold on
every domain, given a bound `out_le` stated for every domain, such as the one
`PolyRun.exists_size_answer_le_of_isPPTOn` gives in PolyFunFrontier. A continuation proved by one of
them takes this set by unification. A continuation derived on a larger set, for example one read off
a demonic postcondition of `program` through `FreeM.leavesSatisfyUnder_iff_forall_reachable`, meets
the premise through `IsPolyRealizableOn.mono`. `IsPolyRealizableOn.congr` replaces the program by
one equal at every input, `IsPolyRealizableOn.mono` passes to a smaller domain, and
`IsPolyRealizableOn.mono_allows` restricts the allowed answers. On the domain `Set.univ` the rules
state a polynomial run at every input; a premise proved on `Set.univ` fits a smaller domain through
`mono`.

The loops of `PolyRun` make the call `tick` between iterations, which a user's program does not
make. Their rules `IsPolyRealizableOn.foldlM` and `findSomeM?`, in
[`Realizability/Loop/List`](../../PolyFun/Realizability/Loop/List.lean), and
`IsPolyRealizableOn.iterateM`, in
[`Realizability/Loop/Iterate`](../../PolyFun/Realizability/Loop/Iterate.lean), are stated on the
program with these calls, and take the step on a tuple of its arguments, on its own domain.
[`Realizability/Silent`](../../PolyFun/Realizability/Silent.lean) puts the call `tick` on the
silent summand `PFunctor.y`. `IsPolyRealizableWithSilentOn C bd allows dom program` says that a
program over `p + y` with a polynomial run on `dom` erases to `program` under
`Handler.eraseSilent p`, with the answers of `allows` at a call to `p` and every answer at the
silent position (`allowsLeft allows`). The rules for `pure`, a call, `<$>`, a change of input,
`>>=` and `Sum.elim` hold for it. The call rule `isPolyRealizableWithSilentOn_call` makes the
call on the left summand; its answer map reads an answer index of `p + y`, and it takes the tag test
of `p + y`. The `bindWith` of `IsPolyRealizableWithSilentOn` asks for the continuation on the set
above for the program the user wrote. The values in that set are those that the program over `p + y`
can return (`FreeM.reachableUnder_allowsLeft_eraseSilent`).
`IsPolyRealizableWithSilentOn.foldlM`, `findSomeM?` and `iterateM` derive `List.foldlM`,
`List.findSomeM?` and `Nat.iterateM` with the user's step and no call between iterations. Their
invariants are stated on that step and the answers `allows` admits
(`FreeM.wpFold_demonicUnder_allowsLeft_eraseSilent`).
`IsPolyRealizableWithSilentOn.of_isPolyRealizableOn` brings in a derivation over `p` along an
admissible `Lens.inl`. Handling the program over `p + y` by `handler.sum Handler.silent`, the
handler beside `Handler.silent`, is handling the erased program by the handler
(`Handler.liftM_sum_silent`).

[`Realizability/Substitute`](../../PolyFun/Realizability/Substitute.lean) composes polynomial runs
along a free handler `impl : Handler (FreeM r) p`, which answers each request of `p` with a program
over `r`. `IsPolyRealizableOn.substitute` takes two derivations. The first is of `program` on `s`,
over the answers that `impl` can return along the answers `allows` admits, `impl.answersUnder
allows`. The second is of the implementation family `fun position => (⟨position, ·⟩) <$> impl
position` over `r`, at the boundary `bd.implementation posRep idxRep` of positions and answer
indices of `p`. It needs a domain `t` that holds every request the program makes along those
answers. The hypothesis `hcalls` states this with `FreeM.restrict` and `FreeM.CallsIn`, and
`FreeM.callsIn_univ` meets it when `t = Set.univ`. `Implements.mem_of_reachableUnder` carries it to
the states that the program's machine reaches. The rule concludes a derivation of `(program
input).liftM (impl.thenTick tick)` on `s` at `bd.withInterface posRep idxRep`: the composite makes
the call `tick` after the answer to each request. Its run is `PolyRun.loop` on the program's
machine. An iteration returns the value at a state that has returned. At a state that exposes a
request, it runs the implementation there and steps the machine with the answer index the
implementation returns. That step is the total transition `updateFlat`, so the rule asks that
reading an optional value with a retained fallback be admissible (`StepClass.HasOptionGetD`).
`IsPolyRealizableWithSilentOn.substitute` puts `tick` on the silent summand. From a derivation of
the implementation family over `q`, relabelled into `q + y` along an admissible `Lens.inl`, it
concludes a derivation with silent calls of `(program input).liftM impl`
(`Handler.eraseSilent_comp_thenTick`). Its derivation of the program is over `p`, without silent
calls. `IsPolyRealizableWithSilentOn.substitute_silent` takes a derivation of the program with
silent calls instead, at representations `posP` and `idxP` of the positions and answer indices of
`p + y`. Such a derivation comes from one of the loops above or from an earlier substitution, so
substitutions chain. Its run substitutes the handler extended to the silent summand,
`(impl.mapTarget (·.mapLens Lens.inl)).sum Handler.silent`, which answers a silent call with the
unit. The implementation family of that handler is a case split on the positions of `p + y`. The
rule asks that the split from `posP` to the sum of `bd.pos` and a representation of the silent
position be admissible (`hpos`). The answer indices of `p` and the silent answer index must map
admissibly into `idxP` (`hidx`, `hsilent`). The composite erases to the substituted program
(`Handler.eraseSilent_comp_sum_silent_thenTick`). The functor of Kleisli categories
`Handler.substFunctor impl` sends `program` to `fun input => (program input).liftM impl`. Read
through it, the rule says that when `impl` has a polynomial run, the functor sends a program with a
polynomial run after erasing silent calls to another such program. The contract changes from
`impl.answersUnder allows` to `allows` (`IsPolyRealizableWithSilentOn.substFunctor_map`).
`IsPolyRealizableWithSilentOn.mono_allows` shrinks the contract of a conclusion to the answers of
the next handler before the next substitution.

[`Realizability/Substitute/Counted`](../../PolyFun/Realizability/Substitute/Counted.lean) reads the
rounds of the substituted run off two cost bounds instead of `PolyRun.loop`.
`PolyRun.substituteDemand` takes the hypotheses of `PolyRun.substitute`, a vector budget `u input`
of `program input` over resources `ι` along the answers of `impl`, and a demand certificate of
`impl` along `allows`: each call at `position` within `∑ i, c position i • d i` over resources
`ι'` of `r`, as in `Handler.CostedOn.ofDemand`. Every call of `p` costs at least one unit under
`c`, and every call of `r` at least one unit under `e`. The run keeps the realization and space of
`PolyRun.substitute` and has the rounds `∑ j, vecMul (u input) d j + ∑ i, u input i`
(`Handler.isChargeBoundUnder_liftM_thenTick`). The first sum counts the calls of the
implementations, and the second the calls `tick`. The rounds count `tick` because the run makes it
after every answer, so a call that `c` prices at zero still costs a round, and no bound in `u`
bounds the rounds without unit domination of `c`. The certificate is asked only along `allows`,
which an implementation whose cost depends on its answers needs, such as one that receives a length
and then makes that many calls. `PolyRun.substituteCounted` is the case of a handler certified by a
count matrix on every branch (`Handler.Counted`). `PolyRun.withRounds` replaces the rounds of a run
of an implemented program by any polynomial charge bound on its calls.

[`Realizability/Substitute/Stateful`](../../PolyFun/Realizability/Substitute/Stateful.lean)
substitutes a stateful handler `h : Handler.Stateful (FreeM r) σ p`, which answers each request
from a state with a program over `r` that returns the answer and the next state. A lazily sampled
random oracle, a cache in front of a stateless sampler, is one: it answers a recorded call without
a call and forwards any other call once. In the category of comonoids `Cat♯`, what the answering
side remembers is a state comonoid `σy^σ`. `PolyRun.substituteStateful` is what that reading
becomes at the level of runs, stated in run terms because it needs the sizes of encoded states. Its
loop state pairs a state of the program's machine with a state of the handler, so `σ` needs no
decidable equality. An iteration runs the stateful implementation family
`fun x => (fun y => (⟨x.1, y.1⟩, y.2)) <$> (h x.1).run x.2` at the boundary
`bd.statefulImplementation stateRep posRep idxRep`, on the requests in `t` paired with the states
of an invariant `inv`. The program's run covers the answers that `h` can return from states of
`inv`, `h.answersUnder inv allows`. The composite starts the handler at `init input` and implements
`(h.thenTick tick).run (program input) (init input)`, which returns the value with the last state
(`PolyRun.implements_substituteStateful`, and `IsPolyRealizableOn.substituteStateful` for
derivations). The space needs additive growth (`Handler.Stateful.GrowsAdditively`): from a state of
`inv`, each answer at `position` comes with a next state of `inv` at most `growth position`
larger, with `growth` polynomial in the size of the position. A polynomial bound on the next state
in terms of the state before does not iterate, since doubling the state at each request is
polynomial in one step and exponential over `n` requests. The loop's invariant bounds the state by
the size of `init input` plus `G input` per round of the program's run, where `G input` bounds the
growth at the requests that run exposes from `input`, and it is stated without subtraction. On
programs, `Handler.Stateful.leavesSatisfyUnder_run_of_callsIn` gives the same bound: `k` calls at
positions of growth at most `G` end in a state at most `k * G` larger. Over `r + y` with the silent
call as `tick`, `IsPolyRealizableWithSilentOn.substituteStateful` names the program run through the
handler, `h.run (program input) (init input)`, in its conclusion. It substitutes `h.mapLensInl`,
which makes the calls of `h` as calls to `r`.

At `StepClass.multiTapePolyTime`, `Realizability/Adequacy/Derivation` in
[`PolyFunFrontier`](../../PolyFunFrontier/README.md) turns a derivation into the statement about the
handled program. Let `handler` be a handler with the certificate of `PolyRun.isPPTOn`, and let the
allowed answers be those it can give. From a derivation on `Set.univ`, `IsPolyRealizableOn.isPPTOn`
concludes `IsPPTOn bd.input bd.out fun input => (program input).liftM handler`, and
`IsPolyRealizableWithSilentOn.isPPTOn` concludes the same from a derivation with silent calls at
`bd.withSilent`. `IsPolyRealizableOn.machineRealization` and
`IsPolyRealizableWithSilentOn.machineRealization` choose one finite probabilistic machine.
`Boundary.withSilent` gives the encodings of the silent summand. The tag test of `p + y` and the
admissibility of `Lens.inl` follow from the map that reads the position of an answer index, which a
boundary over `p` already needs. The certificate of the handler beside `Handler.silent` follows from
the handler's own certificate (`Handler.isPPTOn_sum_silent`). `foldlM_multiTapePolyTime`,
`findSomeM?_multiTapePolyTime` and `iterateM_multiTapePolyTime` supply the list and count encodings
of the loops. `IsPolyRealizableWithSilentOn.sampleBits_multiTapePolyTime` derives `FreeM.sampleBits
coin (count input)`, a word of bits drawn by the program `coin`, as the counted loop that draws a
bit and appends it (`FreeM.sampleBits_eq_iterateM`).
`IsPolyRealizableWithSilentOn.substitute_multiTapePolyTime` supplies the silent call, the tag test
and the relabelling that `IsPolyRealizableWithSilentOn.substitute` asks for, and the step class
reads an optional value with a fallback (`StepClass.HasOptionGetD`). Over an interface presented by
kinds, `isPolyRealizableOn_handledCall` and `isPolyRealizableWithSilentOn_handledCall` are a call of
one kind on every domain as a step of a derivation. A derivation's `isPPTOn` needs a certificate
of the handler on every position, the word rule needs a derivation of the coin, and the substitution
rule needs a derivation of the implementation family and of the program without silent calls. A
handled program that only binds, maps and calls certified procedures needs none of these: the
module docstring of `PFunctor/Free/Realization` lists the lemmas that unfold it into a plain
cslib-frontier program, which `ppt` closes.

[The derivation regression](../../PolyFunFrontier/PolyFunFrontierTest/Derivation.lean) presents an
inductive type of three requests by the kinds of the indexed sum of the adequacy regression, with
a handler that answers each request by the procedure of its kind. Its program makes three calls
and compares the last answer with the second:

```lean
def source (word : List Bool) : Signature.FreeM Bool := do
  let chosen ← FreeM.lift (P := Signature) (.choose word)
  let bit ← FreeM.lift (P := Signature) .coin
  let guess ← FreeM.lift (P := Signature) (.guess chosen)
  return bit == guess
```

The derivation makes one step per bind and per call. `boundary out` has words as input and the
encodings of the indexed sum read through the presentation:

```lean
theorem source_isPPTOn (hchooser : IsPPTOn encBits encBits chooser)
    (hguesser : IsPPTOn encBits encBool guesser) :
    IsPPTOn encBits encBool fun word => (source word).liftM (runRequest chooser guesser) := by
  have access := requestAccess chooser guesser hchooser hguesser
  refine IsPolyRealizableOn.isPPTOn (bd := boundary encBool) _ access.isPPTOn ?_
  -- Choose at the input word.
  refine IsPolyRealizableOn.bindWith (isPolyRealizableOn_handledCall (bd := boundary encBits)
    access Kind.choose (payload := id) .id' (ComputableInPolyTime.snd _ _)) ?_
  -- Flip the coin, beside the chosen word and the input word.
  refine IsPolyRealizableOn.bindWith (isPolyRealizableOn_handledCall
    (bd := (boundary encBits).strongMid encBool) access Kind.coin (.const ())
    (ComputableInPolyTime.snd _ _)) ?_
  -- Guess at the chosen word, beside the coin.
  refine IsPolyRealizableOn.bindWith (isPolyRealizableOn_handledCall
    (bd := ((boundary encBits).strongMid encBool).strongMid encBool) access Kind.guess
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
    (ComputableInPolyTime.snd _ _)) ?_
  -- Compare the guess with the coin.
  exact isPolyRealizableOn_ofFn (((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.snd _ _)).beq (ComputableInPolyTime.fst _ _))
```

`requestAccess` is `SigmaAccess.of_equiv` of the access of the indexed sum, with the law of each
request by `id_map`. Each call names its boundary: unification cannot recover `bd` from
`bd.withOut outRep`. No call names its domain: each call holds on every domain. The first takes
`Set.univ` from `IsPolyRealizableOn.isPPTOn`, and each later call takes the one its `bindWith` asks
for. The nested pairs give the payload maps. The coin call reads `(chosen, word)` and ignores it,
the guess call reads `(bit, (chosen, word))` and takes the chosen word with `fst ∘ snd`, and the
comparison reads `(guess, (bit, (chosen, word)))`. The answer map of every call is `snd`, which
returns the typed answer. The same file derives a search with `findSomeM?_multiTapePolyTime`, whose
step makes one call of kind `guess` and returns the word when the answer is true. It also derives
`n` fair coin flips with `iterateM_multiTapePolyTime` and a trivial invariant. The step is a call
derived by `isPolyRealizableOn_call` on `Set.univ`, moved to the silent summand by
`IsPolyRealizableOn.withSilent` and given the loop state by `IsPolyRealizableWithSilentOn.precomp`.

`source` only binds and makes calls, and its handler answers each request with a procedure that has
an `IsPPTOn` certificate, so it also needs no derivation. Unfolding the handler's fold
(`FreeM.liftM_bind`, `FreeM.liftM_lift'`, `FreeM.liftM_pure`) and the handler's equations
(`runRequest`, the `change` step) leaves a plain program over the chooser, a fair bit and the
guesser, and cslib-frontier's `ppt` certifies it from the two certificates. The same regression
file states this beside the derivation. Derivations cover programs that the unfolding does not
reduce to a plain program that `ppt` certifies, such as loops whose state an invariant bounds and
searches whose step makes a call, and give statements for any step class.

[The realization regression](../../PolyFunFrontier/PolyFunFrontierTest/Realization.lean)
substitutes an implementation that makes two calls into a source that branches on its first call,
with `IsPolyRealizableWithSilentOn.substitute_multiTapePolyTime`, and derives a word of fair bits
with `sampleBits_multiTapePolyTime`.

### From call counts to machines

The main cost certificates of the library can be arranged as a ladder, from counts of calls up to
the running time of one machine. A theorem between two rungs says when a certificate on one gives a
certificate on the other. The order is loose: a sized contract bounds the same charges as a call
count, as a function of an input size.

| Rung | Counts | Certificates | Guide |
|---|---|---|---|
| Calls | the requests a program makes, priced by a charge | `FreeM.IsChargeBound`, `FreeM.costUnder`, `FreeM.Path.charge` | [interaction cost](cost.md#budgets-on-free-programs) |
| Calls through handlers | the requests of an implementation, per request of its client | `Handler.Costed`, `Handler.Counted` | [interaction cost](cost.md#layers-and-costed-implementations) |
| Sized contracts | the same charges, bounded by a function of an input size | `MeasuredProgram.CostWithin`, `MeasuredProgram.PolyCost` | [interaction cost](cost.md#measured-and-budgeted-programs) |
| Ticks | the calls and the priced local steps of a term of the cost language D | `CostD.Tm.cost` | [indexed functors](ipfunctor.md#binding-signatures-and-native-ir) |
| Runs | the rounds and the reachable state of a machine with admissible steps | `PolyRun`, `IsPolyRealizableOn` | [polynomial runs](#polynomial-runs) |
| Machines | the steps of one multi-tape machine | `IsPPTOn`, `IsOraclePPTOn` of cslib-frontier | [PolyFunFrontier](../../PolyFunFrontier/README.md) |

Theorems between the rungs:

- Handlers to calls. `Handler.Costed.transfer` bounds the charge of a handled program by the
  client's budget sent through an exchange map, and `Handler.Counted.isChargeBound_liftM_comp`
  does so through a composite of handlers certified by count matrices.
- Calls to sized contracts. Contracts read the charge of completed paths, and
  `FreeM.Path.charge_le_of_isChargeBound` bounds each such charge by a budget.
- Runs and sized contracts, in both directions (`PolyFun/Realizability/PolyRunSized.lean`). A
  family is a measured program through `MeasuredProgram.ofFamily`, on the subtype of a domain
  through `contramap Subtype.val`, with unit prices and the encoded input size. A polynomial run
  that implements the family gives its `PolyCostUnder` (`PolyRun.polyCostUnder`). Conversely,
  `isPolyRealizableOn_of_polyCostUnder` gives a polynomial run from `PolyCostUnder`, an admissible
  realization that implements the family, polynomially sized reachable states, and progress: every
  reachable call of the restricted program has an allowed answer
  (`FreeM.programProgress_restrict_of_forall_exists`). A contract bounds the charge of completed
  paths, which ignores a call with no allowed answer and the calls before it on its branch, while a
  run counts every call as a round. Without progress the converse fails: a chain of `n` calls
  ending in a call with no allowed answer meets the contract with envelope `0`, and its cost
  `n + 1` has no bound in a size that does not grow with `n`
  ([the regression](../../PolyFunTest/Realizability/PolyRunSized.lean)).
- Calls to runs, in both directions. The rounds of a machine that implements a program are the
  program's unit-charge cost (`DynComputation.Implements.resolvesInUnder_init_iff_costUnder_le`).
  `PolyRun.ofChargeBound` takes a charge bound as the rounds of a run, and
  `PolyRun.costUnder_le_rounds` bounds the unit-charge cost by the rounds of any run.
  `DynComputation.isPolyRealizableOn_iff_exists_realization` characterizes polynomial runs by a
  realization, a polynomial cost and polynomially sized reachable states.
- Ticks to runs. For a term of D in the first-order fragment,
  `Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` gives the term's denotation a polynomial run
  with silent calls from a polynomial cost. It also asks that the prices cover the sizes of results
  and the call charges the sizes of answers, and conditions on the step class and the counter
  ([indexed functors](ipfunctor.md#binding-signatures-and-native-ir)). In PolyFunFrontier,
  `isPPTOn_den_of_costUnder_le` takes such a term, run through a strict PPT handler, to `IsPPTOn`.
- Runs to machines. `PolyRun.isPPTOn` and `PolyRun.isOraclePPTOn`, and along derivations
  `IsPolyRealizableOn.isPPTOn`, in PolyFunFrontier.
- Machines to runs, up to law. In PolyFunFrontier, `exists_polyRun_of_isOraclePPTOn` gives every
  program in `IsOraclePPTOn` the law of a program that a polynomial run implements. The run is of a
  program with the same law, not of the original program.

The library has no theorem from handler certificates to runs, or from expected cost to a run or
a machine class. A charge bound alone never gives a run: the run also needs admissible steps and a
bound on the reachable state, which no count of calls supplies.

A polynomial run leaves the cost of a step to the step class and bounds what the class cannot see:
how many rounds a run takes and how large its state grows. At `StepClass.multiTapePolyTime` each
step map is computable in polynomial time, and a polynomial run is the certificate that the
adequacy theorems consume. `IsPPTOn` and `IsOraclePPTOn` are the machine-level classes that those
theorems conclude.

Size-relative bounds compose because admissible maps grow sizes polynomially
(`StepClass.IsPolySize.size_hom`). Precomposing a bound with an admissible map uses that law
(`StepClass.IsPolyBounded.comp`), and so does bounding what a run returns by its input
(`PolyRun.exists_result_le`), which sequencing needs. Sizes come from `StepClass.HasSize`, beside
the step class, so `Refines` translates no sizes. `PolyRun.mapRefines` carries a polynomial run
along a refinement whose sizes compare polynomially in both directions
(`StepClass.Refines.IsPolySized`).

## Representation Invariance And Codability

`StepClass.PolyTranslatable a b` contains admissibility proofs for the identity
in both directions between two representations of the same type. Its `hom_iff`
theorem makes admissibility invariant under translated source and target
representations. Products, sums, and optional-value representations inherit the
certificate componentwise.

`DynComputation.Boundary.PolyTranslatable` applies that condition to the input,
result, position, and tagged-answer representations. The theorems
`isRealizableBy_iff_of_boundary_polyTranslatable` and
`isRealizableWithin_iff_of_boundary_polyTranslatable` transport one machine
witness in both directions without changing its hidden-state representation or
query budget. This is the explicit invariance theorem needed before replacing a
pinned cryptographic boundary encoding.

Polynomial runs are invariant too, in `PolyFun/Realizability/PolyRunInvariance.lean`. There the
run is rebuilt in each direction rather than kept, so its rounds and space bounds change
polynomially. Translatable input encodings give the same programs with polynomial runs
(`isPolyRealizableOn_withInput_iff`, by `precomp` along the identity, which uses
`StepClass.IsPolySize`), and so do translatable result encodings (`isPolyRealizableOn_withOut_iff`).
Relabelling along a lens with an admissible left inverse keeps exactly the programs with polynomial
runs when the allowed answers correspond (`isPolyRealizableOn_mapLens_iff`, by `wrap` in both
directions). With the identity lens admissible in both directions between two interface encodings,
`isPolyRealizableOn_iff_of_polyTranslatable` puts the three together for whole boundaries.

Two results keep the machine. `PolyRun.translateBoundary` carries a run to a componentwise
translatable boundary with the same machine, rounds and space. So
`isPolyRealizableOn_iff_of_boundary_polyTranslatable` needs no admissible tag test. It asks instead
for translatable encodings of positions and answer indices, which the lens form relates only
through the identity lens's pullback.

`PolyRun.mapRefines` carries a run along a refinement of step classes whose two size comparisons
are polynomial (`StepClass.Refines.IsPolySized`). It is the counterpart of `IsRealizableBy.mono`.
The rounds stay polynomial in the translated input size, and the translated state stays polynomial
in the old space.

`DynSystem.Boundary.PolyTranslatable` is the non-returning counterpart for the
position and flattened-index representations used by open processes. Its
`isRealizableBy_iff_of_boundary_polyTranslatable` theorem transports the chosen
partial update extension and its enabled-step law unchanged. Since
`OpenProcess.StructuralBoundary` is this boundary at a canonical universe lift,
the same theorem supplies representation invariance for the UC bridge.

Interfaces carry representations too. An `InterfaceBoundary C p` represents the positions
and the answer indices of `p`, and `Lens.IsInterfaceAdmissible` asks that a lens's position
map and its answer pullback `Lens.pullIdx` be admissible between two such representations.
In a distributive class this is `Lens.IsAdmissible` at every boundary over the source
(`Lens.isAdmissible_iff_isInterfaceAdmissible`). Admissible lenses compose using products
and optional values (`Lens.IsInterfaceAdmissible.comp`), and `Lens.IsAdmissible.comp` also
uses sums. The identity lens is admissible only where the class compares encoded positions,
so a represented interface records that as a tag (`InterfaceBoundary.IsTagged`). Tagged
represented interfaces and admissible lenses form the category `RepresentedInterface C`,
with a faithful functor `RepresentedInterface.forget` to `LensCat`. Its isomorphisms include
changes of encoding: translatable position and index representations give one over the
identity lens (`RepresentedInterface.isoOfPolyTranslatable`), so a lens admissible from one
encoding is admissible from the other by composition. A refinement of step classes acts as a
functor over `LensCat` (`RepresentedInterface.mapRefines`).

`StepClass.PolyCodable word rep` is stronger than an injective bit encoding. It
contains a semantic `CodeRetract` with `decode (encode value) = some value`, an
admissibility proof for the encoder, and an admissibility proof for the partial
decoder. Consequently the encoder is injective, but an injective function whose
range cannot be decoded in the ambient class does not qualify. `CodeRetract`
constructors build product, sum, option, and dependent-sigma codes from explicit
word pairing/tagging codecs; admissibility remains a separate proof so a
concrete complexity library must expose the operations it actually closes.

## Universe Discipline

`StepClass.Str` speaks about types in a single universe. The returning-program
predicates are stated at `p : PFunctor.{u, u}` with `α β : Type u`, hence
`State : Type u`. Then `p.A`, `p.Idx`, `β ⊕ p.A`, and `State × p.Idx` all live in
`Type u`. The underlying `DynComputation` API stays fully universe-polymorphic;
only this layer is pinned.

Arbitrary dynamical systems use `DynSystem.ulift` instead. In particular,
`OpenProcess.StructuralBoundary` lifts residual states, decorated step
positions, and paths to `max u v (w + 1)` before applying a step class. The lift
is explicit in the boundary type and therefore cannot conceal a representation
change. `StepOver.mapContextLens` identifies context mapping with polynomial
wrapping, `Lens.uliftMap` carries that lens through normalization, and
`OpenProcess.IsStructurallyRealizableBy.mapBoundary` reduces boundary-map
closure to one explicit `Lens.IsDynAdmissible` certificate.

## Instantiating With An External Complexity Class

Complexity classes in the wild are presented on one concrete function type —
`Cslib.Turing.PolyTimeComputable` on `List Symbol → List Symbol` in cslib, and
`Turing.MultiTapeTM.ComputableInPolyTime` between fixed word encodings in cslib-frontier — with
no encoding-generic predicate. `StepClass.ofWordClass` is the bridge:

```lean
def ofWordClass (W : Type u) (Q : (W → W) → Prop) (hid : Q id)
    (hcomp : ∀ {f g}, Q f → Q g → Q (g ∘ f)) : StepClass.{u, u} where
  Str A := { encode : A → W // Function.Injective encode }
  Hom eA eB f := ∃ q, Q q ∧ ∀ x, q (eA.1 x) = eB.1 (f x)
```

Injectivity is deliberately the only demand of this low-level bridge, exactly as
for a raw bit encoding. A cryptographic boundary must additionally pin a
`PolyCodable` certificate (or an equivalent canonical-code theorem); existential
choice of this raw representation would permit an injective encoding with no
admissible decoder.

Products and sums are *not* automatic. They need a pairing codec and a tagging
scheme whose operations the word class admits, supplied as `WordPairing` and
`WordTagging` and consumed by `ofWordClass.hasProd` / `ofWordClass.hasSum`.
cslib's `PolyTimeComputable` has `id` and `comp` but no pairing or projection
machines at all. cslib-frontier's multi-tape machines do come with pairing codecs. PolyFun does not depend
on cslib-frontier, so instances over them belong in the nested
[`PolyFunFrontier`](../../PolyFunFrontier/README.md) package.

`StepClass.computable` — Mathlib's `Primcodable` representations and `Computable`
functions — is the in-repo instance that works today and exercises every mixin.

## Known Gaps

The operational dispatcher in `PFunctor/Free/HandlerMachine.lean` has executable phases,
resumable finite prefixes and a completion bound derived from caller and handler query bounds.
It counts administrative transitions explicitly. It is not a polynomial run: admissibility of the
host operations, a bound on the administrative steps and bounds on the encoded state still need
proofs. In particular, a syntactic query bound alone does not establish strict PPT.

- **Query bounds do not charge pure computation.** `FreeM.IsRollBound` holds of every `pure`
  leaf, so `pure (f x)` meets every budget whatever Lean function `f` is. A program with no
  queries can therefore solve any search problem posed in its input, by brute force when the
  answers are finitely enumerable and checkable. A class bounded only by queries carries
  information-theoretic hardness of an instance behind the interface, not computational hardness
  of a problem posed in the input.
- **Sizes sit beside the step class.** `StepClass.HasSize` is a separate class, not part of a
  representation, so `Refines` translates no sizes, and `PolyRun.mapRefines` asks for the two
  comparisons of `Refines.IsPolySized`. `HasSize` has instances at
  `StepClass.multiTapePolyTime` and in the test fixtures, and none at `finite`, `computable` or
  `unconstrained`.
- **A polynomial run states no running time.** It bounds rounds and space and asks for admissible
  steps. `PolyRun.isPPTOn` in PolyFunFrontier gives a machine with some polynomial clock, not an
  explicit one. For an explicit count, bound a charge of the program
  ([cost guide](cost.md)).
- **Polynomial runs concern programs that return.** A polynomial runtime for reactive machines, in
  the sense of `HUM13`, is not defined.
- **No nonuniform notion.** A family of machines, one for each parameter, with polynomially bounded
  descriptions has no definition here for interactive programs.
- **Open-process closure is a certificate obligation.**
  `OpenProcess.IsRealizabilityClosed` consists of four first-order lens
  admissibility certificates at the pinned boundary family
  (`structuralMapLens` plus the three `structuralInterleaveLens`
  instantiations); the composite closure theorems `par_mem` / `wire_mem` /
  `plug_mem` follow generically through the product-state combinator
  `DynSystem.IsRealizableBy.ulift_wrapChoiceProd` in `DynSystemClosure.lean`.
  Only the unconstrained canary instantiates the certificates in-tree; a
  concrete machine class must prove its own. `generatedRealizableSubTheory`
  records a composition derivation until that happens, and coincides with the
   direct view under the contract
   (`generatedRealizableSubTheory_eq_realizableSubTheory`).
- **`ImplementsWithin` is pinned to a uniform `ℕ` budget.** Its charge-generic
  counterpart is `DynComputation.ImplementsWithinCharge`, with
  `implementsWithin_iff_implementsWithinCharge_one` for the unit charge; the
  realization layer does not yet use it.
- **Terminal and initial representations are not required.** The closure API
  uses binary distributivity. Admissibility of equality tests is a separate
  obligation, not a consequence of the presence or absence of nullary structure.
- **Constant maps are not assumed admissible**, with one exception: `HasOption`
  asserts `none_mem`, because a machine that has returned takes no step and so has
  a constantly-`none` transition. (`some_mem` is not a constant: it wraps its
  argument.) Everything else — `isRealizableBy_pure`, for instance — takes
  constant-admissibility as a per-theorem hypothesis. The worked example
  `PolyFunTest/Realizability/MapsToExamples.lean` builds the honest
  set-preserving class (`Str := Set`, `Hom := Set.MapsTo`) with all mixins and
  a negative admissibility example, confirming the framework restricts
  something.
- **The raw structural UC boundary is never finite or computable.**
  `OpenProcess.StructuralPFunctor` positions are (lifts of) `Σ tree : TypeTree,
  Decoration Γ tree`, and `TypeTree.node` quantifies over a whole type
  universe, so no `Fintype` or `Primcodable` representation of the full pinned
  `StructuralBoundary` exists. Honest polynomial-time UC instances therefore need
  codable *sub-interface* boundaries — a lens onto a countable interface plus
  `mapAdmissible` transport — which requires a
  concrete interface and admissibility proof from the consumer.
- **Admissible lenses compose, but the identity lens is admissible only under a tag test.**
  Composition needs only products, sums and optional values (`Lens.IsAdmissible.comp`).
  `pullHeadIdx` compares the incoming answer's tag against the position the lens
  exposes, so even the identity lens's pullback performs an equality test on
  positions. Its admissibility is a genuine hypothesis about the class,
  satisfiable by every realistic one but not derivable from the mixins. It is also
  why `wrap` needs a hypothesis and `seqComp` does not. `Realization.call` and
  `Realization.loop` perform the same test in their own transitions, and take
  `(Lens.id p).IsAdmissible` for it, which a tagged represented interface supplies
  (`InterfaceBoundary.IsTagged.isAdmissible_id`).
- **A loop makes one call per iteration, and its rounds bound is a product.** `PolyRun.loop` makes
  the call `tick` between two iterations, because restarting the body within one view could recurse
  without bound when the body returns at once with another loop state. The program that the loop
  implements makes the same call, so a loop whose program has no call between iterations needs a
  summand with a trivial answer for `tick`, a silent step. To drop the calls, lift the step into
  `p + q` with `PolyRun.inl` and take `tick` in `q`. A handler that answers `q` with `pure` turns
  each call to `tick` into `pure`. The handled program then equals the handled program without the
  calls, by induction on the list or the count with `FreeM.liftM_bind`,
  `Handler.liftM_mapLens_inl_eq_of_apply` and the monad laws. The library does not state this
  equation. The rounds bound multiplies a bound on the number of iterations by the largest rounds of
  one iteration, instead of summing the rounds of the iterations that run.
- **No internal-language presentation.** The closure proofs explicitly assemble
  admissible functions using the class mixins. A term language for that plumbing
  is not part of the current API.

## References

See [`REFERENCES.md`](../../REFERENCES.md) — `AM74`, `AMMS13`, `PR89`, `Uus15`,
`PM15`, `Blum67`, `HUM13`, `GHP09` for the realizability notion, and
`Coc93`, `CLW93`, `Wal91`, `CF92`, `CDGH12`, `CH08`, `Clo99` for the
distributive-category and function-algebra vocabulary; plus `NS24`, `LS25`, and
`Abe26`.

Terminology follows classical (co)algebraic *realization* theory rather than the
word "implementation", which Aberlé (2026) uses for the free-monad Kleisli
morphism — that is, for the program side.

One clash worth flagging: in computable analysis *admissible representation* is a
fixed technical term (Weihrauch 1985), where "admissible" qualifies the
representation rather than the function class. This layer uses "admissible" in the
sense of Petcher–Morrisett's FCF admissibility predicate — a property of a
function, relative to chosen representations.
