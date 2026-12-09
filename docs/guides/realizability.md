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
| What backend work is charged to its interaction prefix? | `QuantitativeRealization` |

Instances include finite-state realizability and machines with computable
transitions. Cryptographic polynomial-time adversaries additionally require
quantitative run bounds, fixed encodings, and backend adequacy. These are
explicit certificates and downstream interpretation obligations.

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
| Change an encoding without changing admissibility | [Representation](../../PolyFun/Realizability/Representation.lean) |
| Retain executable evidence and exact local costs | [Quantitative](../../PolyFun/Realizability/Quantitative.lean), [prefixes](../../PolyFun/Realizability/Quantitative/Prefix.lean) |
| Bound the rounds and space of a machine, including loops over lists and counts | [PolyRun](../../PolyFun/Realizability/PolyRun.lean), [combinators](../../PolyFun/Realizability/PolyRunClosure.lean), [loops](../../PolyFun/Realizability/Loop.lean), [lists](../../PolyFun/Realizability/Loop/List.lean), [counts](../../PolyFun/Realizability/Loop/Iterate.lean) |
| Prove resource bounds and bounded iteration | [Resource](../../PolyFun/Realizability/Quantitative/Resource.lean), [Iteration](../../PolyFun/Realizability/Quantitative/Iteration.lean) |
| Bound the rounds and space of a run, and run it as one machine | [PolyRun](../../PolyFun/Realizability/PolyRun.lean), [Iterate](../../PolyFun/PFunctor/Dynamical/DynComputation/Iterate.lean), [Polynomial Runs](#polynomial-runs) |

`Machine.lean` and `StepClass.lean` are independent; `Basic.lean` joins them.
`DynSystem.lean` is the non-returning substrate used by the UC bridge; it is
also re-exported by `Basic.lean`.

`QuantitativeRealization.runPrefix` returns the actual reached state and transition resource
log. `runPrefix_trace` supplies its syntactic trace witness; `observedCost` adds initialization
and the final observation exactly once. A prefix that has not returned consumes its full query
budget (`runPrefix_queries`). Probability laws and expected-potential reasoning for these
prefixes need a measure interpretation; they belong in PolyFun's measure companions or
downstream.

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
- **`Hom` is a proposition.** The qualitative realizability layer only asks
  *whether* a step map is admissible. `QuantitativeStepClass` is a companion
  refinement whose `Type`-valued `Realizer` retains executable evidence and
  exact backend-relative cost while erasing back to `Hom`.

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
| `HasOptionGetD` | `PolyRun.substitute` and its derivation rules | reading an optional value with a retained fallback, for the *total* transition |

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
explicit because quantitative costs depend on them.

The ordinary-import countermodel in
`PolyFunTest/Realizability/RepresentationBoundary.lean` represents types with
two distinct points. It has all the `Distributive` mixins and represents `Bool`,
but represents neither `Unit` nor `Empty`. Thus the missing nullary structure
cannot be inferred from the bundled assumptions.

A categorical adapter should use represented types as objects, not a
`MorphismProperty (Type u)` that forgets the representation arguments. Add such
an adapter when a consumer needs categorical theorems, supplying the missing
nullary structure where required; the current machine closure proofs use the
smaller concrete interface.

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
`f x ≤ c * (size a x + 1) ^ d`. `PolyRun` needs nothing more. A quantitative backend's `size` is
such a size (`QuantitativeStepClass.toHasSize`), and `PolyRun` does not use the backend's `cost`.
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
(`Handler.eraseSilent_comp_thenTick`). The derivation of the program is over `p`, without silent
calls, so a program derived only with silent calls, such as one of the loops above, is not covered.
Substituting into such a loop can be moved into its step first, where the step is a program over
`p`.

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

## Quantitative Realizability

`QuantitativeStepClass C` retains executable evidence without declaring a
complexity class:

```lean
structure QuantitativeStepClass (C : StepClass) where
  Realizer : C.Str A → C.Str B → (A → B) → Type w
  size : C.Str A → A → ℕ
  cost : Realizer a b f → A → ℕ
  admissible : Realizer a b f → C.Hom a b f

class QuantitativeStepClass.HasComposition (Q) where
  identity : Realizer a a id
  compose : Realizer a b f → Realizer b d g → Realizer a d (g ∘ f)
  composeOverhead : … → A → ℕ
  cost_compose_le : cost (compose rf rg) x ≤
    cost rf x + cost rg (f x) + composeOverhead rf rg x

class QuantitativeStepClass.HasExactComposition (Q) : Prop where
  cost_compose_eq : cost (compose rf rg) x =
    cost rf x + cost rg (f x) + composeOverhead rf rg x
```

The semantic function indexes its code, so correctness is intrinsic. Executable
composition is optional: the generic closure API needs only a sound upper bound, while
operational backends can retain their exact equation through `HasExactComposition`
or the `ExactComposition` adapter. The cost remains relative to the chosen backend;
an adequacy theorem must still connect that backend to a conventional Turing/RAM
model before a downstream library calls the resulting bound polynomial time.

`QuantitativeRealization` gives `init`, `head`, and enabled partial `update?`
actual realizers. Its dependent `ExecutionTrace` records every typed
query-answer edge. `executionCost` charges initialization once, every source
readout and enabled update, the final readout, encoded boundary traffic, and
peak state/readout sizes. `ExecutionTrace.Conforms allows` records that every
answer in a prefix obeys a dependent relation. `RunsWithinUnder allows` combines
a bound over conforming prefixes with `ResolvesInUnder` on allowed branches and
`TraceProgressUnder` at every conformingly reachable state. The progress conjunct
is separate because universal resolution is vacuous when the relation allows no
answer. `RunsWithin` is the all-answers specialization. Filtered `queryCount` and
`interfaceTraffic` are bounded for both restricted and unrestricted runs, so
per-interface accounting cannot exceed the globally charged run.

`Quantitative/Closure.lean` mirrors the four qualitative structural mixins with
executable product, sum, option, and distributivity code. As in the qualitative
layer, executable `some` is a primitive of the option mixin. With `bindContext`
it gives `HasOption.strength` and `HasOption.mapContext`, the executable
strength of `Option`, which a product-state machine needs to step one component
while keeping the other. It constructs
immediate-return, precomposed, result-mapped, and sequentially composed
realizations, plus interface transport from executable lens maps. Its `seqComp`
result is intentionally only
`IsQuantitativelyRealizableBy`: a backend may prove bounded or polynomial
closure after supplying bounds for its structural realizers and size encodings,
but the generic layer does not assume those bounds.

`Quantitative/BoundedClosure.lean` provides `RankedRunCertificate`, whose
natural-valued potential decreases on every allowed response and whose explicit
progress field prevents an empty allowed-answer relation from proving
termination vacuously. `RankedRunCertificate.runsWithinUnder` deliberately
keeps its pathwise backend-cost premise separate from termination. Input
precomposition transports traces in both directions and derives its additional
work from `cost_compose_le`. Result postcomposition also transports source and
target traces, but its bounded theorem consumes a `MapResultCostCertificate`:
the assembled head code and changed output encoding must be compared pathwise
with source execution plus an explicit overhead.

Bounded `seqComp` splits every composite trace into exact first- and second-phase
source traces, including the no-silent-step handoff where the first second-phase
query moves directly from a left state to a right state. A
`SeqCompHandoffBound` makes the second-phase premise uniform over every
conformingly reachable intermediate return value, while a
`SeqCompCostCertificate` accounts for the backend's structural composition
overhead. Together they yield the generic bounded sequential-composition
theorem without pretending that arbitrary unreachable values have small
encodings.

### Strength and the strong bind

A `seqComp` continuation sees only the first phase's result. Reductions usually
need more: a later step reads a value the program had before an earlier call.
`Quantitative/Strength.lean` supplies that strength at machine level.

- **`QuantitativeRealization.withInput R`** realizes
  `fun a ↦ (·, a) <$> program a`. Its machine `DynComputation.withInput` carries
  the input in a second state component. Like `HasProd.withInput`, it pairs a
  result with the retained input; `Boundary.withInput`, which replaces an input
  representation, is unrelated.
- **`seqCompWithInput R₁ R₂`** realizes the strong bind
  `fun a ↦ program a >>= fun b ↦ next (b, a)`. Its second phase runs on
  `Boundary.strongMid`, which reads the pair of the result and the original input.

The input-retaining code is assembled from the carry combinators of
`Quantitative/Closure.lean`: `carryReadout` for the readout, and `carryUpdate`
(exchange, `pairRight`, then `HasOption.strength`) for the transition. The
transition never consults the readout, so no component code runs twice.

Bounds come in two layers.

- **Certificates.** `WithInputCostCertificate` states per-step carry
  allowances, required only at states reachable along conforming traces.
  `RunsWithinUnder.withInput` charges them:
  `ExecutionCost.withCarry` (`Quantitative/Carry.lean`) adds one initialization
  carry, `q + 1` readout carries and `q` transition carries for `q` queries, and
  shifts the peak sizes. Queries and traffic are unchanged, and resolution and
  progress transfer exactly.
- **Cost laws.** `Quantitative/CostLaws.lean` states per-primitive laws
  (`HasCompositionCost`, `HasProdCost`, `HasSumCost`, `HasOptionCost`,
  `IsDistributiveCost`), each bounding a structural primitive's own work by a
  monotone envelope of the encoded sizes it touches. Under them,
  `RunsWithinUnder.withInput_of_laws` discharges the certificate with
  `lawCarry`: identity and pairing at initialization, `carryReadoutCount`
  structural primitives per readout and `carryUpdateCount` per transition, each
  charged the combined envelope `structOverhead` at a size bounded by the
  source's peak sizes, its traffic and the input. The counts are named
  definitions in `CostLaws.lean`, built from the counts of the combinators the
  carry code is assembled from.

`RunsWithinUnder.seqCompWithInput` combines the strength carry with
`seqComp`'s handoff envelope and structural certificate. By
`queries_seqCompWithInput_bound`, the strength carry adds no queries; the
structural certificate's overhead may, since `SeqCompCostCertificate` does not
constrain its `queries` field. `seqCompWithInput_of_strengthLaws` discharges
only the strength carry from the laws; the handoff bound and the structural
certificate remain hypotheses.

The laws are additive: wrapped code is charged its own cost, and each primitive
an envelope of the sizes it touches. Only test fixtures instantiate them. The
single-tape backend has no executable structural code, so `withInput` and the
strong bind cannot yet be assembled over it, and its composition overhead
re-evaluates the second machine's polynomial at an inflated size, which is not
additive. `cost_pair_le` charges pairing at the shared input's size only, which
a backend that copies both results into one pair encoding cannot meet.

### Stateful handler substitution

A reduction often runs its adversary against a stateful handler that forwards
each call, logging or counting along the way. `StatefulLens p r σ`
(`PFunctor/Handler/StateLens.lean`) is such a handler when it answers every outer
query with exactly one inner query. Its data is that of a lens
`p ⊗ σy^σ → r` (`StatefulLens.equivLens`), and substitution along it is
`Handler.Stateful.run` of its handler (`mapFreeM_eq_run`). On the program side,
`StatefulLens.wpFold_charge_mapFreeM_le` bounds the worst-case charge of a
substituted program by the source program's, with each call charged its
forwarded query's worst case, the stateful counterpart of
`wpFold_charge_liftM_le`.
`DynComputation.wrapState` runs a machine against it as one product machine, and
`QuantitativeRealization.wrapState` (`Quantitative/Handler.lean`) assembles that
machine's code from the adversary's code and the lens code
`StatefulLens.QuantitativelyAdmissible`.

`RunsWithinUnder.wrapState` transfers a bound through the substitution. It needs
two hypotheses beyond the per-step `WrapStateCostCertificate`:

- a **contract**: allowed inner answers pull back to allowed outer answers;
- **progress**: every query the adversary can still answer has an allowed inner
  answer. Without it an empty inner contract would make the conclusion false,
  as `PolyFunTest/Realizability/QuantitativeHandler.lean` checks.

The bound `ExecutionCost.handled` keeps the adversary's query count, charges `q`
times the per-step inner traffic, and doubles the adversary's work, because the
product transition recomputes the adversary's readout to know which query is
pending. `RunsWithinUnder.wrapState_of_laws` discharges the certificate from the
cost laws and from handler invariants along conforming product runs: a
handler-state size bound, per-call work bounds for the lens code, and a per-step
inner-traffic bound. Its carry `handlerLawCarry` charges the named counts
`wrapStatePullCount`, `wrapStateStepCount` and `wrapStateUpdateCount`, which are
built from the counts of the combinators the product code is assembled from. A
handler that may answer without an inner query, such as a cache hit, needs
silent steps and is not covered.

`Quantitative/Polynomial.lean` supplies `FirstOrderPolynomial` and
`PolyRealizer`, which retains one executable realizer plus work and encoded
output-size polynomials. `PolynomialComposition` proves identity and composition,
including an explicit polynomial for `composeOverhead`. `PolynomialModel` is an
ordinary value collecting those composition bounds with a `StructuralKernel` and
`PolynomialStructuralClosure`; it is deliberately not a global instance.
Structural product, sum, and option encodings carry construction and payload
recovery bounds in both directions.

`Quantitative/Resource.lean` adds the generic open-system resource boundary. A
`ResponseResourceContract` pins how interface positions are labelled and which
response environments are admissible; every admitted response is bounded by a
monotone size modulus. `ExecutionCostPolynomial` places a second-order
polynomial over each `ExecutionCost` component. The central split is deliberate:
`PolynomialRunBound` bounds one selected realization without mentioning syntax,
while `PolynomialProgramWitness` separately records `FreeM` implementation and
returned-output recovery. Pure programs, ranked local potentials, and sequential
composition have constructors that discharge the shared run-bound interface.
These are backend-relative contracts, not a declaration of any complexity class.

`QuantitativeWordClass` lifts code, size, and cost from a word-function backend
through `WordClass` representations. Separate composition adapters lift either a
sound composition bound or the optional exact equation. As with the qualitative
adapter, clients must pin decodable representations rather than existentially
select arbitrary injections.

### Description measures and the counting separation

`Quantitative/Description.lean` adds the third measure a complexity backend
needs. A `DescriptionMeasure` gives every realizer a description size and, at
each size bound and each pair of representations, a finite type of canonical
descriptions, with the law that two realizers with the same description compute
the same function whenever the codomain representation is *faithful*.
Faithfulness is a parameter of the measure (injectivity, for raw string
encodings), never a field of the representation. `RealizableLE a b d` is the set
of functions with a realizer of description size at most `d`; against a faithful
codomain it is covered by a finite set no larger than the number of canonical
descriptions.

`Quantitative/Counting.lean` turns the cover into the nonuniform separation: if
every polynomial is eventually below a threshold and the description count at
that threshold is eventually below `2 ^ |D n|`, some Boolean predicate family has
no polynomially description-bounded realizer family
(`exists_not_realizableLE_poly`; `exists_not_realizableLE_poly_of_card_lt` fixes
the standard threshold `2 ^ (n / 4)`). Nothing about cost, time, or categorical
structure enters; the growth lemmas live in
`ToCslib/Algebra/PolynomialGrowth.lean`. The regression tests in
`PolyFunTest/Realizability/QuantitativeDescription.lean` record the two vacuity
canaries: the cost-free backend admits no measure against a trivial faithfulness
predicate, and admits a trivial one, under which everything is realizable at
size zero, against an unsatisfiable predicate. The theorem's content is therefore
entirely the backend's description count and the faithfulness of the pinned
boundary.

### Polynomial backends and families

`Quantitative/Family.lean` separates two contracts. `PolynomialTimeBackend` supplies a
canonical polynomial `timeOf` on every realizer, an output-size envelope, and composition
overhead, with shifted domination laws `p.eval k ≤ P.eval (n + k)`.
`DescriptionComposition` supplies identity and subadditive composition bounds for a selected
description measure. `PolynomialBackend` combines them for families; a time-only consumer
needs no description measure.

The canonical time law controls the second machine at hypothetical lengths produced by the
first machine's output envelope. A per-use `PolyRealizer` alone need not bound the backend's
chosen polynomial at those lengths. The family theorem consequently asks for uniform control
of that polynomial and its composition overhead. This is a requirement of this certificate
interface, not an impossibility of composing polynomially bounded functions.
On the single-tape backend `PolynomialBackend.overhead` is zero because the two-term canonical
time equation already includes the envelope. Its separate `HasComposition.composeOverhead`
is a conservative allowance relative to charges at the actual intermediate value.

`HasComposition` has no unit or associativity law on code. `HasExactComposition` adds the exact
cost equation, not those laws. Likewise two associations of `FamRealizer.comp` realize the same
function family but may choose different code and polynomial certificates. `FamRealizer.weaken`
enlarges bounds while retaining every member; certificate equality is not a semantic law.

A `FamRealizer` is one realizer per security parameter `n` with a uniform time
bound in `n + k` (`k` the encoded input size) and a uniform description bound in
`n` (the advice bound). The `n + k` form is the formal content of the `1^n`
convention at this layer. Families have an identity, compose (the parameter is
folded into the envelope's argument, so the composite is one substitution looser
than the backend's own), and arise from `FiniteTables`, the advice primitive:
every function out of a polynomially small finite domain with a faithful input
representation has a realizer whose description is the size of its table. The
single-tape backend's `EncPolyTimeFam` is this structure field for field
(`EncPolyTimeFam.toFam`, `ofFam`), with `Backend.polynomialBackend` supplying
the certificates and `Backend.finiteTables` the finite-table machine.

### Three notions of polynomial time

Three certificates in and around the library all deserve the name "polynomial
time". They differ in what is uniform and in what the polynomial is a function
of.

| | Certificate | Uniform in | Polynomial in | Advice |
|---|---|---|---|---|
| (A) | `PPoly.IsPPolyBy` in `ComplexityBackends/CslibSingleTape/PPoly.lean` | nothing: one machine per parameter `n` | the parameter `n` | polynomially bounded description sizes |
| (B) | `PolynomialProgramWitness` in `Quantitative/Resource.lean` | the input | the encoded input size and the response moduli, as a second-order polynomial | none |
| (C) | a uniform packed certificate, VCVio's `SecurityFamily.IsOraclePPTBy` | the input and the parameter, packed with the parameter in unary | the packed input size | none |

(A) is nonuniform: the certificate is a family of machines indexed by `n` with
polynomially bounded descriptions, and its bound is a polynomial in `n` alone.
(B) is uniform in the input: one realization, one contract on the response
environment, and one second-order polynomial that may consult the response
moduli. (C) is the cryptographic notion; it is in flight downstream, and
PolyFun does not define it.

`ComplexityBackends/CslibSingleTape/ProgramWitness.lean` is the bridge
(A) ⇒ (B) at each `n`. `Witness.toPolynomialProgramWitness` turns a P/poly
certificate into a program witness at parameter `n` whose second-order
polynomial is the constant `runBoundCost`, under the total-answer contract
`totalContract` and with tag-bit output recovery. The only extra hypothesis is
that every position admits an answer, which the progress conjunct of
`RunsWithinUnder` needs. Neither reverse direction is in the library: a witness
at every `n` carries no description bound, and (C) needs the unary parameter
inside the packed encoding.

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

`DynSystem.Boundary.PolyTranslatable` is the non-returning counterpart for the
position and flattened-index representations used by open processes. Its
`isRealizableBy_iff_of_boundary_polyTranslatable` theorem transports the chosen
partial update extension and its enabled-step law unchanged. Since
`OpenProcess.StructuralBoundary` is this boundary at a canonical universe lift,
the same theorem supplies representation invariance for the UC bridge.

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
[`PolyFunFrontier`](../../PolyFunFrontier/README.md) package. The `CslibSingleTape` backend supplies encoded machine families and finite-table
constructors and uses those concrete certificates directly; it does not claim a
complete `ofWordClass` structural instance.

`StepClass.computable` — Mathlib's `Primcodable` representations and `Computable`
functions — is the in-repo instance that works today and exercises every mixin.

## The Optional `ComplexityBackends` Library

Concrete machine models live in the optional `ComplexityBackends` library, one
self-contained subdirectory per backend, outside the generic `PolyFun` umbrella.
The `CslibSingleTape` backend grounds the quantitative layer in cslib's
single-tape Turing machines. Its machine half imports only cslib, Mathlib, and
`ToCslib`:

- `ComplexityBackends/CslibSingleTape/PolyTime.lean` supplies encoded single-tape
  witnesses `EncPolyTime` with a running-time polynomial and a description size.
- `ComplexityBackends/CslibSingleTape/BitEncoding.lean` packages injective encoding
  families and uniform polynomial time and description bounds; its `EncPolyTimeFam`
  is the generic `FamRealizer` over this backend.
- `ComplexityBackends/CslibSingleTape/BasicMachines.lean` and
  `ComplexityBackends/CslibSingleTape/Snoc.lean` build the constant, finite-table,
  and append-bit machines behind `EncPolyTime.const`, `EncPolyTime.ofFintype`,
  and `EncPolyTime.appendBit`.
- `ComplexityBackends/CslibSingleTape/Counting.lean` supplies the
  machine-theoretic half of the counting separation: canonical `d`-state tables,
  state relabeling (`exists_tmTable_of_card_le`), determinism of runs
  (`Outputs_unique`), and the table count at the threshold size
  (`eventually_count_lt`).

Its adapter half connects this theory to PolyFun:

- `ComplexityBackends/CslibSingleTape/Description.lean` instantiates
  `DescriptionMeasure` with the state count as description size and the tables
  as canonical descriptions, faithfulness being injectivity of the codomain
  encoding, and states the counting separation at the canonical bitvector and
  optional-Boolean encodings (`Backend.exists_not_realizableLE_poly`). No uniform
  running-time bound across input lengths is involved.
- `ComplexityBackends/CslibSingleTape/Family.lean` supplies the canonical polynomial
  certificates (`Backend.polynomialBackend`: certified time, envelope `1 + X + p`,
  overhead `0`, since `timeOf_compose_le` already charges the second machine's
  polynomial at the first machine's envelope), the finite-table primitive
  (`Backend.finiteTables`),
  and the round trip between `EncPolyTimeFam` and the generic families.

- `ComplexityBackends/CslibSingleTape/ProgramWitness.lean` bridges the
  nonuniform certificate to the generic program witness: at each parameter
  `n`, `Witness.toPolynomialProgramWitness` produces a
  `PolynomialProgramWitness` whose second-order polynomial is the constant
  `runBoundCost`, under the total-answer contract `totalContract`. See
  [three notions of polynomial time](#three-notions-of-polynomial-time).

- `ComplexityBackends/CslibSingleTape/Adequacy.lean` proves per-step adequacy.
  `Backend.cost_adequate` exhibits a halting run of the certified machine
  within `Backend.quantitative.cost`; `Backend.run_length_unique` and
  `Backend.run_length_le_cost` show that every run from the encoded input to
  the encoded output has that one length, so the envelope can only be
  overstated.

- `ComplexityBackends/CslibSingleTape/Backend.lean` interprets `EncPolyTime` as
  quantitative executable evidence. Its qualitative admissibility predicate is
  unconstrained; every quantitative map still carries a concrete machine certificate.
  Its quantitative `HasComposition` is the backend's only executable structural instance.
  Composition is the cslib machine composite, whose `composeOverhead` evaluates the
  second machine's polynomial at `1 + |x| + T₁(|x|)`, so composed cost is not additive
  in the costs of the parts. Without executable product, sum, and option code, the
  realizations `ofFn`, `seqComp`, and `wrap` do not yet apply to this backend.
- `ComplexityBackends/CslibSingleTape/PPoly.lean` pins the input, output, position,
  and dependent-answer encodings. `IsPPolyBy` carries initialization, combined head
  observation, and partial-update machine families, polynomial state-length and
  round bounds, bounded semantic implementation, and `FreeM.ProgramProgress` at
  every reachable query (the liveness predicate in `PolyFun/PFunctor/Bound.lean`).
  `Witness.executionWork_le_totalTime` bounds every finite execution prefix by
  `initTime + (rounds + 1) * headTime + rounds * updateTime`, using the generic
  trace length and additive cost lemmas in `Quantitative.lean`.
- `ComplexityBackends/CslibSingleTape/Nontriviality.lean` extracts, from a pure
  Boolean certificate, one composed machine per parameter (initialization
  followed by decoded observation) whose state count is polynomially bounded, and
  applies the counting separation.

The work charge is each machine witness's certified time envelope. It excludes
external answer computation and does not count the exact steps of a linked
whole-program machine. No equivalence with the circuit characterization of
P/poly is asserted. Encodings are fixed by the caller; arbitrary changes of
encoding have no automatic complexity-preservation theorem. Precomposition and
result mapping require supplied code families.

The ordinary-import examples in
`PolyFunTest/ComplexityBackends/CslibSingleTape/PPoly.lean` cover pure returns,
real Boolean queries, distinct answers, mismatched update tags, nontrivial
input/result maps, and rejection of an empty-answer query.
`PolyFunTest/ComplexityBackends/CslibSingleTape/Basic.lean` consumes the machine
substrate independently of PolyFun, and
`PolyFunTest/ComplexityBackends/CslibSingleTape/Description.lean` holds the
adversarial canaries described below. `PolyFunTest/ModuleAPI/Realizability.lean`
and `PolyFunTest/ModuleAPI/ComplexityBackends.lean` reach both layers through
ordinary imports. The generated `PolyFun` umbrella imports no backend, and
`scripts/check-modules.sh` rejects any such import.

## What A Certificate Cannot Fake

### Interpretation obligations

The generic certificate validates its selected mathematical contract. Its complexity
interpretation additionally depends on the concrete backend and encoding: a `Realizer`
indexed by a semantic function supplies executable computation only when the backend proves
that connection. Likewise a backend charge may be an upper envelope rather than an actual
step count. The single-tape adequacy theorem establishes that distinction explicitly.

Representation faithfulness prevents identifying distinct outputs, but does not certify
efficient encoding or exclude cached answers. Canonical constructors or executable
translation certificates are required when interpreting a boundary in a conventional model.
The raw backend product encoding is concatenation; variable-width operands need a justified
split point or a self-delimiting codec before operational product closure can be asserted.

Uniform time and description bounds on a family do not select one machine for all parameters.
A packed witness instead has one realization on a parameter-containing input. A bridge must
state which encoding it retains, whether it bounds reachable or all states, and whether its
conclusion is a function family, a program witness, or a concrete machine execution.

### Adversarial boundaries

The quantitative layer is only as honest as the facts that pin it. What a
dishonest prover cannot do, and where the definitions leave the burden with the
caller:

- **Understate cost.** `Backend.quantitative.cost` is the certified polynomial at
  the encoded input length. `Backend.cost_adequate` exhibits a halting run of
  the underlying machine within that bound, and `Backend.run_length_le_cost`
  shows that every run reaching the encoded output stays within it; a prover
  can only overstate.
- **Certify a hard family.** `exists_not_isPPolyBy_pure` exhibits a family with
  no witness at the pinned coin boundary, and the counting separation behind it
  is generic in the description measure.
- **Smuggle advice.** Description sizes are polynomially bounded by
  `EncPolyTimeFam.size_le`, finite tables cost one state per encoded input bit,
  and the description size is a projection of the witness, never chosen.
- **Terminate vacuously.** `RunsWithinUnder` carries a progress conjunct, and
  `rounds` is enforced through `ImplementsWithin`.
- **Move a certificate.** `recode` and `copy` preserve size and time.
- **Install a bogus measure.** A description measure with size zero exists only
  under an unsatisfiable faithfulness predicate, and the separation demands
  faithfulness at every boundary it separates.

Left to the pinned boundary, and exercised by the canaries in
`PolyFunTest/ComplexityBackends/CslibSingleTape/Description.lean`:

- `EncPolyTime` is trivially inhabited against a non-injective codomain encoding
  (the erasing machine), so faithfulness is always a hypothesis.
- An injective, polynomially wide `BitEncFam` may still cache the function in its
  encoding; only the canonical constructors are trustworthy, and a boundary is a
  parameter assembled from them, never an existential.
- The qualitative class `Hom := True` admits every function; the quantitative
  layer is load-bearing.

Still open: a whole-program linking theorem (below), completeness relative to a
standard model (reductions may be uncertifiable, never unsound), and the
`Type 0` pin of the single-tape description measure.

## Transporting resource certificates

[`QueryPolynomial.lean`](../../PolyFun/Realizability/Quantitative/QueryPolynomial.lean)
turns polynomial upper bounds on every response modulus into ordinary polynomials for query
counts and local work. `exists_natPolynomial_traceLength` and
`exists_natPolynomial_executionWork` apply to every conforming finite prefix. Nested oracle
applications become polynomial composition through `SecondOrderPolynomial.toNatPolynomial`;
the actual response modulus need not itself be monotone for this conversion. On first-order
syntax the substitution inverts `FirstOrderPolynomial.ofNatPolynomial`
(`FirstOrderPolynomial.toNatPolynomial_ofNatPolynomial`).

[`Recost.lean`](../../PolyFun/Realizability/Quantitative/Recost.lean) changes local work
charges while retaining the computation, codes and representations. Trace transport preserves
allowed responses, visible queries, traffic and peak sizes. `runsWithinUnder_recost` requires
a pointwise decrease of local charges. With arbitrary new charges, even an immediate return
can lose its old work bound: initialization and terminal readout are both charged. The
recosted backend keeps the original structural code, so `seqComp_recost` recosts a composite
part by part. Its composition instance can only charge a composite's own new cost as overhead,
since nothing relates arbitrary new charges to each other. A pointwise decrease of charges is a
simulation (`SimulatedBy.ofRecostLE`), which transports `PolyRealizer`s; run bounds transport
through `runsWithinUnder_recost`.

[`Simulation.lean`](../../PolyFun/Realizability/Quantitative/Simulation.lean) defines
`Q₁.SimulatedBy Q₂ str`: every `Q₁` code translates to `Q₂` code with the same semantic
function, so `Q₂` simulates `Q₁`. Simulations have an identity and compose
(`SimulatedBy.id`, `SimulatedBy.comp`). Size comparisons in both directions allow each
`PolyRealizer` to be bounded in its target input size; the lower comparison is what forbids a
target that erases sizes (`PolyFunTest/ModuleAPI/ResourceTransport.lean` checks that the size-free
`zero` model cannot simulate `metered`). The cost polynomial may depend on the source code,
including its tape count. This does not by itself transport a uniform family.
[`FamilySimulation.lean`](../../PolyFun/Realizability/Quantitative/FamilySimulation.lean)
requires additional uniform description and canonical-time comparisons. Its time comparison
permits polynomial dependence on source description size and controls the selected target
envelope at every length, beyond just the lengths of actual inputs. `FamilyBound.famRealizer`
uses only the code translation and the lower size polynomial: these two comparisons, not the
per-code laws, carry the family bound.

[`Reference.lean`](../../PolyFun/Realizability/Quantitative/Reference.lean) supplies the shared
`metered` and `zero` arithmetic models. `toMetered` preserves any backend's charges and sizes.
These models impose no computability restriction and serve to test accounting laws.

## Uniform pure families

[`CslibSingleTape/Uniform.lean`](../../ComplexityBackends/CslibSingleTape/Uniform.lean)
fixes packed bitvector inputs with a unary parameter and separator, and similarly tagged Boolean
outputs. `UniformPureWitness` contains one machine and fixed initialization/readout codes for
all parameters. `ofProgramWitness` extracts those codes from a packed pure program certificate
at that boundary. `toFam` gives a family with one time polynomial and constant description size.
At an injective position encoding, finite-description counting proves that some Boolean family
has no such uniform witness.

This bridge is for immediate returns. It does not convert arbitrary interactive witnesses into
P/poly. Unary framing is substantive: an output containing `n` unary bits has no polynomial
length bound in the binary parameter length `Nat.size n`, an arithmetic fact recorded as
`binary_no_envelope` in `PolyFunTest/ComplexityBackends/CslibSingleTape/Uniform.lean`.

No `UniformPureWitness` is constructed in the library. The single-tape machines it provides
(identity, constants, finite tables and bit appending) cannot move the unary prefix behind the
output tag, so the uniform notion is shown non-universal but not yet inhabited.

## Known Gaps

The operational dispatcher in `PFunctor/Free/HandlerMachine.lean` has executable phases,
resumable finite prefixes and a completion bound derived from caller and handler query bounds.
It counts administrative transitions explicitly. It is not a quantitative realizer: backend
code for the host operations, bounded administrative normalization, encoded state sizes and
actual work costs still require executable certificates. In particular, a syntactic query bound
alone does not establish strict PPT.

- **Handler substitution charges the adversary's readout twice.** The product transition of
  `QuantitativeRealization.wrapState` recomputes the adversary's readout to learn which query is
  pending, so `ExecutionCost.handled` doubles the adversary's work. Removing the factor needs
  either a decoder recovering the outer query from the forwarded one or a cached readout in the
  product state; neither is part of the current lens code.
- **Query bounds do not charge pure computation.** `FreeM.IsRollBound` holds of every `pure`
  leaf, so `pure (f x)` meets every budget whatever Lean function `f` is. A program with no
  queries can therefore solve any search problem posed in its input, by brute force when the
  answers are finitely enumerable and checkable. A class bounded only by queries carries
  information-theoretic hardness of an instance behind the interface, not computational hardness
  of a problem posed in the input.
- **`queries ≤ work` needs positive costs.** Each visible query adds one query and the costs of
  that step's head and update codes to an execution's `ExecutionCost`. The inequality therefore
  holds only for a backend whose codes cost at least one; the cost-free test fixtures run any
  number of queries in zero work.
- **No whole-program machine-adequacy theorem for the `CslibSingleTape` backend or the
  quantitative layer.** At `StepClass.multiTapePolyTime`, `PolyRun.isPPTOn` and
  `PolyRun.isOraclePPTOn` in PolyFunFrontier are whole-program adequacy theorems
  ([Polynomial Runs](#polynomial-runs)). The `CslibSingleTape` backend
  certifies the local step maps with cslib machines and bounds their additive
  time envelopes. `Backend.cost_adequate` is the per-step half: each certified
  step map has an actual halting run within its envelope, and by determinism
  every run reaching the encoded output has that length. A compiler and linking theorem for the
  complete interactive machine, in the sense of the reactive polynomial runtime
  of `HUM13`, and a circuit characterization remain separate obligations.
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
  `StructuralBoundary` exists. Honest quantitative UC instances therefore need
  codable *sub-interface* boundaries — a lens onto a countable interface plus
  `mapAdmissible` transport — which requires a
  concrete interface and admissibility proof from the consumer.
- **`Lens.IsAdmissible` has no `.id` and no `.comp`.** This is not an oversight:
  `pullHeadIdx` compares the incoming answer's tag against the position the lens
  exposes, so even the identity lens's pullback performs an equality test on
  positions. Admissibility of a lens is a genuine hypothesis about the class,
  satisfiable by every realistic one but not derivable from the mixins. It is also
  why `wrap` needs the hypothesis and `seqComp` does not. `Realization.call` and
  `Realization.loop` perform the same test in their own transitions, and take
  `(Lens.id p).IsAdmissible` for it.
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
`PM15`, `Blum67`, `FKL22`, `DH11`, `Cob65`, `HUM13`, `GHP09` for the realizability notion, and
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

`PureResourceCertificate.eval_polynomial` exposes the derived pure-program resource bound
through the component code's public work and size polynomials. Consumers can inspect exact
specializations without unfolding the resource implementation across package boundaries.

### Bounded iteration

`PolyFun/Realizability/Quantitative/Iteration.lean` gives a uniform `IterationCode` taking an
encoded count and state. Its backend comparison charges each actual step code at the reached
state, plus explicit loop administration. `PolynomialBounds` separately bounds the iteration
count and initial-state size in the encoded input, and supplies a uniform additive growth bound.
These premises derive a polynomial state envelope and count-times-step-work bound for the same
code. A polynomial one-step time bound alone does not control repeated state growth.

This is a certificate constructor, not an instance asserting that every backend can implement
loops. A concrete backend must supply the iterator code and prove its local cost decomposition.
The arithmetic regression fixture checks changing per-step costs, zero-iteration setup, and the
rejection of unbounded doubling or a count erased from the input representation.
