# Interaction Trees

`PolyFun/ITree/` adapts *Interaction Trees: Representing Recursive and Impure Programs
in Coq* (Xia, Zakowski, He, Hur, Malecha, Pierce, Zdancewic, POPL 2020).

## Why ITrees

Interaction Trees (ITrees) are a coinductive datatype for representing
recursive and impure programs that interact with an environment through a
fixed set of events. Rocq's presentation is

```coq
CoInductive itree (E : Type → Type) (R : Type) :=
| Ret (r : R)
| Tau (t : itree E R)
| Vis {X : Type} (e : E X) (k : X → itree E R).
```

In Lean we model the event signature as a *polynomial functor*
`F : PFunctor.{uA, uB}`: its positions are event names and its directions are
answer types. The event-position, event-direction, and return universes are
independent. The raw carrier is the M-type (final coalgebra) of the
operation-first polynomial `ITree.Poly F α := (F + y) + C α`. `ITree F α` is
a one-field wrapper whose `toM`/`ofM` maps are definitionally inverse. The
same carrier is `PFunctor.Resumption (F + y) α`. Bind uses resumption substitution, and
`mapSpec` applies a lens to the visible events while preserving the unary silent event. The
shape-indexed `ITree.ViewPoly F α` supplies the ergonomic pure/step/query view.

For `α : Type uR`, the public universe contract is:

```lean
ITree.Shape F α : Type (max uA uR)
ITree.Poly F α  : PFunctor.{max uA uR, uB}
ITree.ViewPoly F α : PFunctor.{max uA uR, uB}
ITree F α       : Type (max uA uB uR)
```

The empty direction type of a pure leaf and the unit direction type of a silent
step are lifted to `uB`; a visible query retains its original direction type.

| Rocq | Lean |
|---|---|
| `itree E R` | `ITree F α` |
| `itreeF E R T` | `ITree.Shape F α` |
| `RetF` / `Ret` | `ITree.Shape.pure` / `ITree.pure` |
| `TauF` / `Tau` | `ITree.Shape.step` / `ITree.step` |
| `VisF` / `Vis` | `ITree.Shape.query` / `ITree.query` |

## Where to start

| Task | Entry point |
|---|---|
| Construct and observe a tree | [Basic](../../PolyFun/ITree/Basic.lean), [tutorial](../tutorials/interaction-trees.md) |
| Run a tree in another monad | [Interpretation](../../PolyFun/ITree/Interp/Defs.lean), [state handler](../../PolyFun/ITree/Interp/State.lean) |
| Reason modulo finite silent steps | [Bisimulation definitions](../../PolyFun/ITree/Bisim/Defs.lean), [bisimulation guide](bisimulation.md) |
| Compare different event signatures | [Cross-signature relations](../../PolyFun/ITree/Bisim/CrossSignature.lean) |
| Run guarded loops in `do` notation | [Do](../../PolyFun/ITree/Do.lean) |
| Choose between ITrees and other models | [Computation models](computation-models.md) |

The Lean representation uses Mathlib's M-type. Familiarity with the Rocq
library helps with the algebra, but Lean constructors and universe parameters
follow the polynomial event interface described below.

## Proving exact equality

Use `ITree.bisim_of_step` when the two trees are functions of the same state.
For instance, in `interpState_bind` the state is the pair of the current store and
the remaining source tree. Split that tree with `ITree.shape_cases` and rewrite
the interpreter equations. Close an equal pair with `.refl _`, match two silent
steps with `.step s`, or match two queries with `.query a next`, where `next`
gives the next state for each answer. A silent step on just one side cannot be
dropped in a proof of exact equality.

## Mental model

- ITrees are exactly "programs in the signature `F`, including silent
  steps, modulo coinductive equality". They give a single Lean datatype
  that uniformly models pure programs, programs with effects, recursive
  procedures, and partial / non-terminating computations.
- The fixed-point bridge is explicit: `FreeM P α` is `W (P + C α)`;
  `Resumption P α` is `M (P + C α)`; and `ITree P α` is equivalently
  `Resumption (P + y) α`. Thus finite programs embed as the well-founded,
  tau-free fragment, while arbitrary ITrees use the same resumption boundary
  with `y` recording silent steps.
- The embeddings are the canonical monad lifts `FreeM P → Resumption P → ITree P`
  (`MonadLift` with `LawfulMonadLift`). A `do` block in `ITree P` runs a
  `FreeM P` program directly, and `liftM` of a finite program is
  `FreeM.toITree`. `Resumption P` is an abbreviation of an M-type, so a lift into
  it is written `liftM program`.
- Lean's core `whileM` has the same continue/terminate protocol as `ITree.iter`
  but uses generic partial recursion and requires an inhabited result type.
  Import `PolyFun.ITree.Do` and write `open scoped ITree` to make `while`
  inside an `ITree` `do` block use the guarded `ITree.iter` implementation.
- A `Handler E F` is the data needed to interpret one signature inside
  another. `simulate` is the recursive interpretation, `Handler.comp`
  composes interpretations, and `Handler.case_` routes coproduct events.
  `mapSpec` is the syntactically pure case (pure event rename via a
  `PFunctor.Lens`).
- Strong bisimulation `Bisim` is set to Lean equality, courtesy
  of the M-type universal property. `WeakBisimRel resultRel` ignores finitely many
  leading silent `step`s and compares returns through `resultRel`; `WeakBisim` is
  the same-type `Eq` specialization used as the ordinary ITree setoid.
- `CrossSignatureWeakBisim eventRel resultRel` generalizes `WeakBisimRel` to
  two different event signatures. `eventRel.event` relates event names and
  `eventRel.reply` dependently relates their replies. The identity event-signature
  relation recovers `WeakBisimRel` exactly, while `EventSignatureRel.ofLens`
  relates every tree to its `mapSpec` image. The current API
  adds only coinduction and congruence principles used by concrete consumers;
  it intentionally does not duplicate the upstream Paco up-to tower.
- State and exception are the current interpreted effect libraries. Other
  event signatures can be supplied as polynomials with their own handlers.
- `ITree.toLTS F α` has states `Option (ITree F α)`, with `none` as the
  terminal state after a return. Its finite traces ignore silent steps and
  observe `Observation.event a reply` and `Observation.ret result`. Thus a
  trace records which reply selected each query continuation and whether the
  observed prefix terminated. The generic `Control.LTS.WeakTrace` semantics
  is preserved by weak simulation, so `WeakBisim`-related trees have equal
  trace sets.
- The state and exception runners are direct productive corecursors. State
  operations become one silent step while threading the current state;
  exceptions terminate as `Except.error`; untouched external events remain
  visible. Their facts files expose exact computation and bind laws.
- Recursive calls separate input, result, external-event, and final-result
  universes. `mutualRec` and `fixRec` retain one local equality: recursive and
  external replies share a universe because the sum `PFunctor.add` requires
  it. No other ITree API inherits that constraint.

## Interpreting into a monad

`ITree.interp h t` ([`ITree/Interp/Defs.lean`](../../PolyFun/ITree/Interp/Defs.lean))
runs a tree over `E` in any iterative monad `m`, answering each event through a
handler `h : PFunctor.Handler m E`. It is Rocq's `interp`: one `iterM` loop that
returns at a leaf, continues past a silent step, and asks the handler at a
query. Interpreting into another interaction tree is `simulate` by definition
(`interp_eq_simulate`), so the strong computation equations and the weak
bisimulation laws of simulation transfer to it
([`Interp/Sim.lean`](../../PolyFun/ITree/Interp/Sim.lean)); the general form
adds `StateT σ (ITree F)`, `ReaderT ρ (ITree F)`, `OptionT (ITree F)`, and any
other iterative monad as targets. The loop state forces one universe: `E : PFunctor.{u, u}`,
`α : Type u`, `m : Type u → Type v`; `simulate` keeps its independent universes.

The laws hold for lawful iterative targets, such as `ITree F`,
`StateT σ (ITree F)`, and `ReaderT ρ (ITree F)`, up to the target's iteration
equivalence ([`Interp/Laws.lean`](../../PolyFun/ITree/Interp/Laws.lean)): `interp_pure`,
`interp_step`, `interp_query`, `interp_lift`, and `interp_bind`. The last is
the one that needs uniformity: the interpreted loop of `t >>= k` is run as a
two-phase loop whose state is a residual of `t` or of some `k a`; uniformity
identifies it with the loop of the sequenced tree, the codiagonal law splits it
into an outer loop over an inner one, and naturality and uniformity identify the
inner loops with `interp h t` and `interp h (k a)`. `liftHandler` leaves events in place up
to a monad lift, so a handler for a sum `E + F` that interprets `E` and lifts
`F` keeps the `F` events visible in the target tree.
[`Interp/State.lean`](../../PolyFun/ITree/Interp/State.lean) does this for
state: `StateE.stateHandler` answers `get` and `put` in `StateT σ (ITree E)`
and lifts the remaining events, and `interpState_weakBisimRel_interp` shows it
agrees with the direct corecursor `interpState` up to weak bisimulation and the
order of the returned pair. The corecursor keeps its exact computation rules;
the handler form is the one that composes with other iterative targets.

## Iterative monads

`ITree.iter` is an instance of the `MonadIter` interface in
[`Control/Monad/Iter.lean`](../../PolyFun/Control/Monad/Iter.lean): a monad
with a uniform loop combinator `iterM : (β → m (β ⊕ α)) → β → m α`. Its lawful
version, `LawfulMonadIter`, states the Elgot laws (the four Conway laws and
uniformity) over a monad-specific equivalence; for interaction trees that
equivalence is weak bisimulation, because every loop step inserts a silent
guard. [`Control/Monad/Iter/Instances.lean`](../../PolyFun/Control/Monad/Iter/Instances.lean)
makes `StateT`, `ReaderT`, `ExceptT`, and `OptionT` over an iterative monad
iterative, with `run_iterM` equations by definition. All four transformers
are lawful over a lawful base. State and reader equivalences compare runs
pointwise; exception and option equivalences retain errors and failure in the
base result. Transformer order determines whether state survives an abort: use
`ExceptT ε (StateT σ m)` when the error outcome must retain the final state.

`ITree.bind_eq_bind`, `ITree.pure_eq_pure`, and `ITree.iterM_eq_iter` identify
the monadic `>>=`, `pure`, and `iterM` with `ITree.bind`, `ITree.pure`, and
`ITree.iter`, whose exact equations (`bind_query`, `bind_pure_left`,
`iter_unfold`) compute concrete runs. The
[tutorial](../tutorials/interaction-trees.md) uses them to compute
interpretations into `OptionT (ITree E)`, including early failure.

## Running a tree as a machine

[`ITree/Machine.lean`](../../PolyFun/ITree/Machine.lean) reads an interaction tree
as a machine, so the dynamical-system and computation APIs apply to it.

- `ITree.toDynSystem` is a dynamical system over the raw polynomial
  `ITree.Poly F α`: the state is the tree, the exposed position its head node,
  and an answer the selected child. Its behavior is the raw M-type tree
  (`behavior_toDynSystem`).
- `ITree.toDynComputation` is a returning computation over `F + y`, through the
  resumption-with-tau encoding. Silent steps become visible unit queries, so the
  bounded, chunked, and `IO` runners of `DynComputation` run interaction trees,
  and a silent step can be counted like any other query. Its denotation is
  `toResumptionWithTau` (`denote_toDynComputation`).
- `ITree.withSilentSteps handler` extends a handler for `F` to `F + y`, as
  `handler.sum Handler.silent`. It answers each silent step with `pure ()`
  without invoking `handler`
  (`withSilentSteps_visible`, `withSilentSteps_silent`), so a visible-event
  handler runs `toDynComputation`. Silent steps still consume fuel, and a
  finite budget makes no claim of termination or productivity.

## Recovering Rocq references

Rocq file references in module docstrings and Lean comments use the file
names from the upstream
[`DeepSpec/InteractionTrees`](https://github.com/DeepSpec/InteractionTrees)
repository (`Core/ITreeDefinition.v`, `Core/Subevent.v`,
`Core/KTree.v`, `Events/State.v`, `Events/Exception.v`, ...). Treat those
as the canonical algebraic reference; the bibliography entry is
`Xia-Zakowski-He-Hur-Malecha-Pierce-Zdancewic 2020` in
[`REFERENCES.md`](../../REFERENCES.md).

## Relational transition-system theory

`Control.LTS.toLts` forgets the witness move and connects the polynomial
transition system to cslib. Strong and weak simulation composition, silent and
saturated transition transport, and finite-trace transport use cslib's generic
theorems through the public correspondences. Delay simulation retains its
separate silent-prefix-only semantics.

`Control.LTS.WeakTrace` keeps a visible-label induction API for ITree proofs.
Its cslib interpretation is `MTr` of the saturated system with `List.map some`
on labels. In particular, `WeakTrace.nil_iff` requires equal endpoints; it does
not quotient the empty trace by silent reachability. Trace concatenation and
simulation transport use that interpretation.

## Executable case study

The [Parliament behavior walkthrough](../../Examples/Parliament/Docs/walkthrough.md)
uses `DynComputation` behavior and `Resumption.toITree` to present the live application
as a tau-free interaction tree. It proves query/return observations and relates finite
chunks to resumption truncation; this does not require the meeting to terminate.

## Continuous domain interpretations

Domain interpretations give meanings to languages with general recursion, runtime
errors and lazy data. In such a language a computation can diverge, fail, or return
a value whose entries, arguments and results are still partial.
[`DomainResult`](../../PolyFun/Control/Domain/Result.lean) keeps those outcomes
apart. A result with a flat order, such as `Part (Except ε α)`, has no partial
information inside a returned value. The
[lazy-language tutorial](../../Examples/Tutorials/LazyLanguages.lean) works through
numbers, vectors, lazy sequences, functions, recursion and a quantifier.

[`PointedDomain`](../../PolyFun/Control/Domain/Pointed.lean) bundles the carrier,
omega-CPO structure, and bottom when a semantic domain depends on syntax.
Dependent products preserve each coordinate's partial information; `result`
adds a new outer suspension and an explicit error alternative. The strict
`DomainResult.elim` map can target any pointed omega-CPO, including a dependent
family without an additional suspension. For continuous local environments and
simultaneous recursive groups, see [binding families](ipfunctor.md#binders-that-change-parameter-contexts).

Strict operations fix an evaluation order. `DomainResult.strict1` and `strict2` demand one or two
discrete operands, from left to right, before they compute. `condContinuous (t, e) c` demands the
Boolean condition `c`, then returns only the branch it selects.

[`LazySeq ε X`](../../PolyFun/Control/Domain/LazySeq.lean) is a lazy sequence: a stream
`ℕ → DomainResult ε X` of suspended elements behind one suspension. Its length `n : ℕ∞` is static,
so a language reads it from the type and passes it to each operation, and it may be `⊤`.
`LazySeq.mk n` returns a stream whose spine is available at once, with bottom at and past `n`.
`index i` demands the spine, then element `i`. `map` and `zipWith` demand their operands' spines,
then combine elements lazily. `reindex` and `append` return a spine at once, and reading one of
their elements demands the spine of the source it reads from. On `encList`, the encoding of a
native list, the operations compute the corresponding `List` operations (`map_encList`,
`reindex_id_encList`, `reindex_add_encList`, `append_encList`). `LazySeq.forceSteps` forces a run
of elements from left to right.

[`DomainResult.LiftRel E R`](../../PolyFun/Control/Domain/ResultRel.lean) relates two results
constructor by constructor: bottom to bottom, errors by `E` and returned values by `R`. Neither
side needs an order, so the other side can be a native evaluator's result. It is core's
`Option.Rel` of `Sum.LiftRel` read through the encoding of results (`liftRel_iff_optionRel`), so
lemmas about those relations transfer. A relation that says
nothing about a semantic bottom is the disjunction `d = ⊥ ∨ ∃ r, P r ∧ LiftRel E R d r`. When at
most one result satisfies `P`, as for the outcome of a deterministic evaluation,
`admissible_bot_or_liftRel` makes it admissible, so it holds of a least fixed point by fixed-point
induction.

A native evaluator computes with results whose values have no order. `DomainResult.map`,
`bindPlain` and `ifValue` sequence such results, and `Fin.mOfFn` in their monad
(`DomainResult.monad`) collects a `Fin`-indexed family from left to right; `bindPlain` passes an
error through, and `ifValue` gives bottom instead. `applyPlain` applies a returned function, whose
argument may be a suspended result. On ordered values, the continuous `bind` is `bindPlain`
(`bind_eq_bindPlain`). Through an injective function, `map` is injective (`map_injective`), so a
result that reads back as `f x` returned `x` (`map_eq_value_apply_iff`). An evaluator that may
give up relates its result `r` to a meaning `d` by
[`DomainResult.Approx P d r`](../../PolyFun/Control/Domain/ResultRel.lean): bottom approximates
every result, an error only the same error, and a value a value related by `P`. Away from bottom it
is `LiftRel` with equal errors (`approx_iff`). `approx_bind` and `approx_bind₂` carry it through
the continuous `bind` and `bind₂`, and `approx_applyContinuous` through `applyContinuous` and
`applyPlain`. An evaluator that unrolls a least fixed point `k` times from bottom approximates it
without an admissibility proof: bottom approximates every meaning, and the least fixed point is
its own unfolding, so induction on `k` suffices. The
[scoped lazy-language tutorial](../../Examples/Tutorials/ScopedDomains.lean) relates such a
fuel-bounded evaluator to its lazy meaning.

A decoder `dec` into results over native values *decodes above* an encoder `enc`
([`DomainResult.DecodesAbove`](../../PolyFun/Control/Domain/Result.lean)) when the computations
that decode to `x` are exactly those above `enc x`. Reading a discrete value back is such a decoder
(`decodesAbove_map_value`), because over a discrete type a value has only itself above it
(`value_le_iff_eq`). Decoding is then stable upward (`dec_eq_of_le`), and a monotone map acts on
every computation that decodes to `x` as it acts on `enc x` (`dec_apply_eq_of_monotone`). A fact
proved by computation at an encoding thus transfers to a computation that only decodes to a value,
such as the accumulator of a fold. No order on the decoded type is needed. Decoders compose.
`DecodesAbove.bindPlain` decodes behind one suspension, and `DecodesAbove.prod` decodes a pair
componentwise. `DecodesAbove.lazySeq` lifts an element decoder to `LazySeq.decode n`, which reads a
sequence of length `n` from left to right. `dec_foldl_eq_of_monotone` carries a decoded value
through a fold of monotone steps whose accumulators need not be encodings.

[`ITree.Domain`](../../PolyFun/ITree/Domain.lean) interprets trees into any
pointed omega-CPO with a continuous algebra for each visible query. Silent
steps use identity. `ITree.denote` interprets the exact resumption-with-tau
representation; `denote_eq_fix` identifies it with the least solution of the tree equations;
`WeakBisim.denote_eq` proves it invariant under weak bisimulation.
`denote_corec` relates a corecursive tree to the least solution of its state
equations. This is a domain interpretation, separate from a chosen monadic
handler or a termination argument.

[`Resumption.Domain`](../../PolyFun/PFunctor/Resumption/Domain.lean) supplies
the same construction for resumptions, proves agreement with well-founded
free folds, and transports algebras along lenses. `denote_toResumptionWithTau`
connects the ITree and resumption presentations exactly.
[`DomainTruncate`](../../PolyFun/PFunctor/Resumption/DomainTruncate.lean)
interprets finite cutoff leaves as bottom and proves that the increasing
truncation folds have the full denotation as their supremum. These theorems
do not require finite branching or a uniform finite depth for a well-founded tree.

`DomainResult.generateStep body` wraps the generated array in `value`, so even an array with
a divergent first entry has an outer constructor. To apply `DomainResult.generateStep_fix_eq`,
supply a solution of `body (value xs) = xs` and prove that coordinate `i` depends only on entries
before `i`. Well-founded induction then makes the solution unique. An equation such as
`xs[0] = xs[0]` would leave the first entry undetermined. When the body on `value xs` is given by
continuous steps on `Fin i.val`, `generateStep_fix_eq_prefixRecursion` gives the solution directly.
The lazy-language tutorial uses this to solve `xs = [first, xs[0] + 1, xs[1] + 1]` for any
`first`, including bottom. [Generator equations](../../PolyFun/Control/Domain/PrefixRecursion.lean)
and [worked example](../../Examples/Tutorials/LazyLanguages.lean).

A recursive lazy sequence is a fixed point in stream form,
`X = mk n fun i => step i fun j => index j X`. Its step is productive below `n`
([`LazySeq.Productive`](../../PolyFun/Control/Domain/PrefixRecursion.lean)) when, at each position
below `n`, it reads only earlier elements. The masked stream equations then satisfy `UsesPrefix`
over `ℕ` (`Productive.usesPrefix_mask`). `LazySeq.eq_mk_of_productive` identifies
every fixed point with any stream that satisfies the step below `n`, at any length including `⊤`.
At a finite length, `fix_eq_encList_of_productive` gives the least fixed point as an encoded native
list.

### Sequencing and iterating continuous interpretations

[`Resumption/DomainLaws`](../../PolyFun/PFunctor/Resumption/DomainLaws.lean)
and [`ITree/DomainLaws`](../../PolyFun/ITree/DomainLaws.lean) provide algebra
fusion and substitution laws. A strict continuous map that commutes with query
algebras commutes with `denote`. Interpreting `bind tree next` changes the return
interpretation to `fun a => denote ret alg (next a)` and retains the query algebra.
The proof uses leastness and increasing approximants, so it covers unbounded
branching and divergence. `ITree.denote_toITree` connects these laws across the
canonical tau-free resumption embedding. Measure and kernel algebras belong in
PolyFun's measure companions; these laws themselves impose no
probability interpretation.

`ITree.denote_iter_eq` gives the semantic loop-body equation, and
`denote_iter_le` bounds an unbounded iteration by any family preserved by its
body. The rule also handles silent divergence and independent loop-state and
result universes. When the body interpretation is supplied as a continuous
operator, `denote_iter_eq_fix` identifies the existing executable iteration's
meaning with its least fixed point. These rules use the same `ITree.iter` and
continuous algebra as the substitution and weak-bisimulation laws.

[`Interp/Stateful`](../../PolyFun/ITree/Interp/Stateful.lean) exposes exact
`StateT` loop-body and `interp_run_*` equations when the target is another
interaction tree. A source silent step stays silent, and a service query runs
once before a silent guard enters its continuation with the updated private
state. The target operation and answer universes are independent of the source universe.

Weak equivalence does not identify clocks: a return leaf and one silent step
followed by that leaf are weakly equivalent, but their exact explicit-tau
resumption truncations differ at zero fuel. The ordinary-import continuous
interpretation canary checks both statements together.

## Weakest preconditions

[`ITree/WP`](../../PolyFun/ITree/WP/Basic.lean) reads a per-operation spec `OpSpec F l` over a
complete lattice on interaction trees. `ITree.wpTotal` is the least solution of the one-step
equations and `ITree.wpPartial` the greatest, so a silent loop reads `⊥` for total correctness and
`⊤` for partial correctness. Silent steps are transparent to both. Both readings:
- satisfy exact `bind` laws;
- are invariant under weak bisimulation;
- have loop rules for `ITree.iter`: an invariant rule for partial correctness, and a variant rule
  and an upper bound for total correctness.

They need only a monotone spec, not a continuous algebra; a demonic spec over infinitely many
answers is monotone but not continuous. For a continuous algebra, `ITree.denote` is the total
reading (`ITree.denote_eq_wpTotal`), and on a finite program both readings are `FreeM.wpFold`.
[`ITree/Support`](../../PolyFun/ITree/Support.lean) gives interaction trees `MonadAttach`, under
which demonic partial correctness is `AllOutputs`.
