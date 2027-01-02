# Upstream ownership and ongoing work

PolyFun builds on the definitions in its pinned dependencies. Read
[`lakefile.toml`](../../lakefile.toml), [`lake-manifest.json`](../../lake-manifest.json),
and [`lean-toolchain`](../../lean-toolchain) for the exact versions. A newer
upstream README can describe APIs that the pinned revision does not yet supply.

## Where a contribution belongs

| Project | Existing role | Guidance for PolyFun contributors |
|---|---|---|
| [Lean](https://github.com/leanprover/lean4) | Language, module system, basic effects, weakest-precondition infrastructure | Use core monad laws and the pinned `Std.WP` interfaces under the [core program-logic rules](../guides/program-logic.md#core-program-logic-rules). |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | `PFunctor`, W/M-types, algebra, order and category theory | Extend existing structures, notation, and typeclasses; use its naming and documentation conventions. |
| [CSLib](https://github.com/leanprover/cslib) | Polynomial and generic free monads, transition systems, temporal and machine foundations | Reuse `PFunctor.FreeM`, `Cslib.FreeM`, relational LTS laws and machine APIs; stage reusable additions in `ToCslib`. |
| [Batteries](https://github.com/leanprover-community/batteries) | Lean utilities and environment linter driver | Use the existing linter integration rather than a second policy implementation. |
| PolyFun | Polynomial interaction, machines, handlers, open composition, generic logic and realizability; measure interpretations in `Measure` companions | Keep applications and cryptographic security interpretations separate from the generic APIs. |
| [VCVio](https://github.com/Verified-zkEVM/VCVio) | Oracle computations and their probability conventions, cryptographic definitions and proofs | Consume PolyFun's public equations and instantiate its abstract observations and resource predicates. |

The remaining resolved packages support proof automation, widgets, import
graphs, search, and testing. They do not introduce another interaction model.
Their pins are recorded in the manifest; their README files live under
`.lake/packages/` after dependency setup.

## Finite partitions

Mathlib supplies `Finpartition` and the Stirling numbers of the second kind.
`Finpartition.allWithCard n k` enumerates the partitions of `Fin n` with exactly
`k` parts. It inserts each element into an occupied part or starts a fresh part.
The resulting list contains every such partition once and has length `Nat.stirlingSecond n k`.
The enumeration uses the standard Mathlib partition type and preserves its global instances.
The implementation and its cardinality theorem use only Mathlib.
[Enumeration](../../ToCslib/Order/Finpartition.lean) · [Mathlib sources](../../REFERENCES.md#finite-partitions)

## Integration contracts

- **Polynomial constructions:** CSLib's
  `Cslib.Foundations.Data.PFunctor.Basic` owns the monomial `A y^ B` and its
  special cases `C`, `linear`, `selfMonomial`, `purePower` (`y^ B`) and `y`,
  the constants `0` and `1`, `P + Q` (through `PFunctor.add`), `P * Q`
  (through `PFunctor.prod`) and `PFunctor.ext`, together with their simp
  lemmas. `PolyFun/PFunctor/Basic.lean` re-exports that module and adds the
  universe polynomial, indexed sums and products, tensor, lifts,
  exponentials, lenses and charts. The reducibility of
  the shared constructions is CSLib's; the
  [polynomial guide](../guides/pfunctor.md#cslibs-polynomial-constructions)
  describes what it implies for instance search and simp.
- **Free monads:** import the CSLib definitions through the appropriate public
  module. CSLib owns the carrier `PFunctor.FreeM`, its fold `FreeM.foldFreeM`
  with the fold laws (`Free.Fold`), and the W-type equivalence
  `FreeM.equivWOfIsEmpty` with its directions `FreeM.toWOfIsEmpty` and
  `W.toFreeM` (`Free.W`). `ToCslib/Data/PFunctor/Free/` adds
  constructor-spelled equations and loop transport without redeclaring any of
  them, and PolyFun-specific decorations, paths, machines, and handlers remain
  in `PolyFun/PFunctor/`. The syntactic weakest precondition `FreeM.wpFold Φ x`
  (`PolyFun/PFunctor/Free/WP.lean`) is the fold `foldFreeM` with the
  postcondition taken last, so that `wpFold Φ x` is the predicate transformer of
  `x`. `wpFold_eq_foldFreeM` states the agreement, so CSLib's fold laws apply to
  it.
- **Handlers and bundled functions:** `Handler m P` is a structure with one field that coerces to
  its answer function through `CoeFun`, with the projection `toFun` registered as the coercion.
  Mathlib's bundled morphisms coerce through `DFunLike` instead, whose coercion takes the domain
  and the answer family as arguments: here `P.A` and `P.B`. At a concrete interface such as
  `A y^ B` or `P + Q`, `simp` reduces those arguments before it consults its index, as in the
  `no_index` row below, so an application lemma stated for a variable interface does not fire.
  Marking the domain `no_index` repairs `simp`, but `(mk f) a = f a` then no longer holds by
  `with_reducible rfl`. Mathlib's `PiLp` and `PFunctor` also coerce through a projection. Verdict:
  retain, with Mathlib's bundled-morphism pattern otherwise (`@[simps]` application lemmas, `@[ext]`,
  `coe_injective`); reconsider if `DFunLike` gains a coercion that is not indexed by its domain.
- **Co-import:** neither PolyFun nor `ToCslib` redeclares a CSLib name, so
  `import Cslib` elaborates together with `import PolyFun` and `import ToCslib`. The ordinary-import canary
  [`CslibCoImport.lean`](../../PolyFunTest/ModuleAPI/CslibCoImport.lean)
  imports each owning CSLib module together with the PolyFun and `ToCslib`
  modules that build on it, so a redeclared name fails the test build without
  building the whole CSLib root.
- **Resumable execution:** `DynComputation.Resumable` retains machine state
  and derives budget composition and handler transport from the existing
  `FreeM.liftM` laws. The pinned CSLib, Mathlib, and Batteries APIs supply no
  residual-state driver for PolyFun's `DynComputation`. Keep this extension
  beside bounded execution; revisit ownership if the returning-machine
  abstraction moves upstream. The IO adapter adds no domain policy.
- **Handled execution:** `HandledDiagram.initial`, `runToken` and `runFIFO`
  wrap PolyFun's routed runtime and retain residuals. Their composition laws
  delegate to that runtime; CSLib's free-monad interpreters do not own
  PolyFun's packet topology.
- **Category theory:** Mathlib's categorical structures are adapters on carriers that fix one
  universe pair: `LensCat`, `TensorCat` and `CompCat` with their monoidal instances
  ([`Category/Monoidal.lean`](../../PolyFun/PFunctor/Category/Monoidal.lean)) and the
  vertical/cartesian `MorphismProperty`s
  ([`Category/Factorization.lean`](../../PolyFun/PFunctor/Category/Factorization.lean)). Lenses,
  lens equivalences, comonoids and substitution monoids keep independent position and direction
  universes, so they stay primary. A `Comonoid.{uA, uB}` presents a category whose objects lie in
  `uA` and arrows in `uB`; `Comon CompCat.{u, v}` requires positions in `max u v`, so a bridge to
  Mathlib's `Comon`/`Mon` covers only that case and does not replace the PolyFun structure.
  `ToCslib/CategoryTheory/DoubleCategory/Thin.lean` defines thin double categories, with the
  double category of commutative squares and that of lax squares of relations. The pinned Mathlib
  has `CommSq`, `Square` and bicategories but no double category; `Functor/TwoSquare.lean`
  lists the generalization to double categories as future work. The file is a candidate for
  Mathlib at the same relative path. Remove it at the pin that provides double categories, after
  restating `Complexity.GradedCat`'s instance against the upstream notion.
- **Transition systems:** `Control.LTS.toLts` forgets the polynomial witness
  move. Generic relational simulation and finite-trace results use CSLib;
  dependent response witnesses and delay semantics remain explicit in PolyFun.
  See [bisimulation](../guides/bisimulation.md).
- **Temporal reasoning:** reuse the pinned temporal operators and prove
  application-specific fairness statements over the chosen event/ticket model.
  The ticket-predicate characterizations stay beside `ProcessOver.Ticketed`.
- **Program logic:** ordered algebras and exact support connect to core's
  lattice-generic weakest-precondition framework `Std.WP`, which `vcgen` uses.
  Core's `Std.Do` framework, which `mvcgen` uses, is a distinct interface that
  PolyFun does not instantiate. See [program logic](../guides/program-logic.md).
  Material that core could own is stated in core's namespaces and marked with an
  `upstream candidate` comment: the `@[spec]` rules of
  `PolyFun/Control/Do/Spec.lean` with the registration of
  `Spec.tryCatch_MonadExcept`, and the control-flow equations `Std.WP.wp_ite`,
  `wp_dite`, `wp_option_elim`, and `wp_sum_elim` with the triples `Triple.option_elim` and
  `Triple.sum_elim` of `PolyFun/Control/Monad/ExactWP.lean`. The order bridge
  `ToCslib/Order/LeanOrder.lean`, with its transfer lemmas in the namespace
  `LeanOrder`, is a candidate for Mathlib.
- **Measure staging:** the Mathlib lemmas that PolyFun's `Measure` companions need are staged
  under `ToCslib/MeasureTheory/` and `ToCslib/Probability/`, in paths that mirror Mathlib's, so
  VCVio's `ToMathlib` modules of the same relative paths can re-export them. See
  [probability](../guides/probability.md).
  `ToCslib/MeasureTheory/Integral/Lebesgue/Singleton.lean` stages the lower integral of a
  function with a value at one point, a candidate for Mathlib's
  `Mathlib/MeasureTheory/Integral/Lebesgue/Add.lean`.
  `ToCslib/MeasureTheory/Integral/Lebesgue/Pow.lean` stages the power-mean inequality for a lower
  integral under a measure of total mass at most one, and
  `ToCslib/MeasureTheory/Integral/Lebesgue/Square.lean` two bounds on the square of a lower
  integral, the first its case of the square. Both are candidates for Mathlib's
  `Mathlib/MeasureTheory/Integral/Lebesgue/Countable.lean`.
  `ToCslib/MeasureTheory/Measure/Monotone.lean` stages the monotonicity of a Giry bind in its
  continuation and the value of the supremum of an increasing sequence of measures on a measurable
  set, which `PolyFun/PFunctor/Resumption/Measure.lean` uses. They are candidates for Mathlib's
  `Mathlib/MeasureTheory/Measure/GiryMonad.lean` (the bind) and
  `Mathlib/MeasureTheory/Measure/CompleteLattice.lean` (the supremum).
  `ToCslib/Probability/Distributions/SetBernoulli.lean`
  stages finite sums for independent trials with one probability for each element, which
  `PolyFun/PFunctor/Free/Measure/Selected.lean` uses. Mathlib's `setBernoulli` has one
  probability for every element.
  `ToCslib/Algebra/BigOperators/Intervals.lean` stages the sum of the natural numbers below `n`,
  cast to a semiring, as `n.choose 2`. It is the sum of the union bound along a run when each step
  is charged once for each earlier step (`PolyFun/PFunctor/Free/Measure/Positions.lean`), and a
  candidate for Mathlib's `Mathlib/Algebra/BigOperators/Intervals.lean`.
  `ToCslib/Topology/Algebra/InfiniteSum/Option.lean` stages an infinite product as its factor at
  a point times the product along an injection that misses the point, and the case of an option
  type, with additive forms `tsum_eq_add_tsum_comp` and `tsum_option`. `Positions.lean` uses the
  latter. They are candidates for Mathlib's `Mathlib/Topology/Algebra/InfiniteSum/Basic.lean`,
  beside `Multipliable.tprod_eq_mul_tprod_ite'`.
- **Equivalences:** `ToCslib/Logic/Equiv/SubtypeNe.lean` stages the complement of a point in a
  sum type and in a sigma type, a candidate for Mathlib's `Mathlib/Logic/Equiv/Sum.lean`. The
  product rule and the chain rule of `PolyFun/PFunctor/Derivative.lean` use them.
  `ToCslib/Logic/Equiv/PLiftEq.lean` stages two equivalences for dependent functions on the
  values equal to a point, which `PolyFun/PFunctor/Display/Selected.lean` uses.
- **Complexity:** CSLib has no probabilistic machine, so the step class of multi-tape polynomial time
  and the adequacy theorems are in the nested `PolyFunFrontier` package, over cslib-frontier. A module
  moves into `PolyFun/` once CSLib has what it uses.
  `ToCslib/Computability/Machines/Turing/SingleTape/Deterministic.lean` stages the uniqueness of the
  output of CSLib's single-tape machines.
- **Module APIs:** ordinary-import consumers should use named equations.
  Downstream `import all` is not a substitute for a missing public API.

When updating dependencies, compare the pinned and proposed definitions,
remove superseded local helpers, check ordinary imports, and run the full
[validation workflow](validation.md). An upstream theorem with the same name
is useful only if its universe parameters, hypotheses, and computational
behavior match the consumer.

## Finite case compilation

`ToCslib/Data/Fin/Cases.lean` proves compiler simplifications for core's
`Fin.cases` and Mathlib's `Fin.cons`/`Matrix.vecCons` wrappers. At the pinned
v4.37.0, strict evaluation of the induction-based definition computes
discarded recursive results; nested vector lookup compounds that work, so
compiled code reads entry `i` of a chain of `Fin.cons` in time exponential in
`i`. The replacement selects the underlying natural-number case directly,
with a kernel-checked equality and unchanged logical computation rules.
The wrapper equations matter because imported wrappers can be inlined after
the compiler simplification pass. A compiler simplification applies only to
definitions compiled in modules that import it, so a module that compiles
nested chains imports `Cases.lean`, as `MOfFn.lean` does.
[`PolyFunTest/ToCslib/FinCases.lean`](../../PolyFunTest/ToCslib/FinCases.lean)
reads the last entry of 64-entry chains in compiled code. Remove these staging
lemmas when the owning core and Mathlib definitions acquire equivalent compiled
implementations.

`ToCslib/Data/Fin/MOfFn.lean` defines `Fin.mOfFn`, which runs a `Fin n`-indexed
family of monadic computations in order and collects the results as a function.
The pinned Mathlib has only the vector-valued `List.Vector.mOfFn`; an upstream
version belongs beside it. Its `vcgen` rule `Fin.Spec.mOfFn` stays in
`PolyFun/Control/Do/MOfFn.lean`, because `ToCslib` imports no `Std.WP` module.

`ToCslib/Control/Monad/Iterate.lean` defines `Nat.iterateM`, which runs a monadic step a given
number of times. Core's `Nat.foldM` is an indexed fold over `0, …, n - 1`; `Nat.iterateM` is the
unindexed loop, with its unfolding equations exposed. The same recursion at `OracleComp spec` is
`Cslib.OracleComp.iterate` in cslib-frontier. A `Nat`-namespace loop belongs in core or Batteries
beside `Nat.foldM`, not in CSLib. Remove the local definition at the pin that ships an equivalent
loop.

`ToCslib/Data/Fin/Lattice.lean` splits a supremum over `Fin (n + 1)` into its first term and the
rest (`Fin.iSup_succ`). Mathlib unfolds suprema over `Bool`, `Option` and sums but not over `Fin`;
`cost_bound` uses it to evaluate worst-case costs over finite answer types. It belongs beside
Mathlib's `iSup_bool_eq`.

`ToCslib/Order/AddSupDistrib.lean` defines `AddSupDistrib`, the inequality
`a + sSup s ≤ ⨆ b ∈ s, a + b` for nonempty `s`, with instances for `ℕ∞` and pointwise addition.
It also proves `iSup_zero_eq_zero` in canonically ordered complete lattices. Mathlib proves the
corresponding equalities for `ℕ∞` and `ℝ≥0∞` in `ENat.add_sSup`, `ENNReal.add_sSup`,
`ENat.iSup_zero`, and `ENNReal.iSup_zero`. The general forms belong in Mathlib's order library.
Mathlib's `IsAddQuantale` requires equality on both sides of addition for every set.
On the empty set, its left addition law would force `a + 0 = 0` in `ℕ∞`.
`ToCslib/Data/ENNReal/AddSupDistrib.lean` adds the `ℝ≥0∞` instance in a module of its own, so that
PolyFun's core does not import the reals.

## Omega-CPO fixed points

`ToCslib/Order/` extends Mathlib’s omega-CPO API with continuous currying,
least fixed points, admissibility, discrete, lifted, and disjoint-sum orders,
finite prefix recursion, and uniqueness for prefix-dependent equations over any well-founded
order of coordinates. Order-only results are candidates for Mathlib or
CSLib; remove superseded local instances before upgrading their owning
dependency. The pinned Mathlib has no omega-CPO instance for `WithBot` or for
disjoint sums, and no equality-ordered wrapper; `DiscreteOrder` leaves the
ordinary order on numbers and Booleans intact.

Mathlib already supplies the Kleene chain
`OmegaCompletePartialOrder.fixedPoints.iterateChain`, its facts
`ωSup_iterate_mem_fixedPoint` and `ωSup_iterate_le_prefixedPoint`, and Kleene's
theorem `fixedPoints.lfp_eq_sSup_iterate` for complete lattices. It has no
least-fixed-point operator on a pointed omega-CPO that is not a lattice; `LawfulFix`
asks only for the unfolding equation, and Mathlib instantiates it for `Part`-valued
carriers. `ContinuousHom.approximants` is that chain started at bottom, so
`ContinuousHom.fix` is its supremum (`fix_eq_ωSup_iterateChain`, by `rfl`), and
`map_fix` and `fix_le` specialize the two Mathlib facts. `isLeast_fix`
characterizes `fix` as the least prefixed point. On the omega-CPO structure of a
complete lattice, `fix_eq_lfp` identifies it with `OrderHom.lfp`; carriers with a
separate pointwise instance, such as function types, combine `isLeast_fix` with
`OrderHom.isLeast_lfp_le`. The local additions are fixed-point induction, fusion
through strict maps, and continuity in the recursive body. `fix_induction` takes
the chain-closure hypothesis in unfolded form, so an `Admissible` proof can be
passed directly; `Admissible.fix_induction` states the same principle with the
named predicate. An upstream version belongs beside `fixedPoints.iterateChain`.

## Binding families and parameter transport

`ScopedFamily` describes changing parameter contexts, typed binding positions,
and constructor-local maps over the existing `IPFunctor.IFreeM` carrier.
Identity, composition, renaming, and relational-fold laws belong beside this
representation. Substitution laws state the compatibility required of the
language's parameter action explicitly.

The pinned CSLib `Foundations.Syntax.HasSubstitution` provides notation for a
replacement operation, and its locally nameless lambda calculi provide
language-specific substitution and binding theories. Neither supplies this
indexed polynomial family interface. Retain the binding-family layer in
PolyFun; revisit it when an upstream indexed binding abstraction supplies
equivalent mixed-binder and noninjective sort-map laws. Language semantics and
the proof that a concrete parameter action satisfies these laws remain downstream.

## Object, path, and trace interfaces

`FreeP.node`, `FreeP.encode`, and `FreeP.decode` use the owning polynomial
object API: `Obj.mk`, `fst`, `snd`, `rec`, and `ext`. Node projections and
encoding/decoding equations support ordinary imports. Positions of an indexed
sum have the parallel interface `sigma.mk`, `sigma.fst`, `sigma.snd`,
`sigma.rec`, `sigma.ext`, and `sigma.B_mk`. `Handler.sigma`, the sigma lenses
and charts, wiring evaluation, and the sigma displays and displayed handlers
are stated through it, so consumers need no reducibility override on `sigma`
to work with those positions. `FreeP.relabel` delegates
to `PFunctor.map`. Positions of composite polynomials and dependent path
decompositions that are defined as Sigma types retain those types; they are
distinct from the object carrier. The free-handler bridge explicitly selects
`SubstMonoid.Extension`, since a carrier alone does not determine its monad.

Trace observations use Mathlib's free-monoid operations and its `recOn`
eliminator. Cross into lists through `toList`/`ofList`; use the public
position, occurrence, lookup, and partial-map equations in consumers.
Polynomial-specific dependent lookup remains in PolyFun. The
[module API guide](module-api.md#monoid-traces-and-dependent-events) explains
these laws and the dependent-event elaboration boundary.

The [path bounds](../guides/cost.md) apply to CSLib's `PFunctor.FreeM` with dependent
replies. Keep the visit lemmas in PolyFun while they use `Path.ofHandler` and `Path.positions`.
The odd-count argument finds an accepting path through all designated requests. A lower bound
on the depth of a Boolean decision tree alone does not supply that witness. Results about
the trees themselves belong in the [Frontier package](../../PolyFunFrontier/README.md).

The ordinary-import regressions for
[objects](../../PolyFunTest/ModuleAPI/FreePolynomial.lean),
[paths](../../PolyFunTest/ModuleAPI/DependentPaths.lean), and
[traces](../../PolyFunTest/ModuleAPI/Traces.lean) exercise independent universes,
empty response fibers, path composition, displayed transport, ordered repeated
events, and filtering with dependent payloads. The replay consumers isolate
the structural boundary used by VCVio; they do not validate probability proofs.

## Remaining abstraction boundaries

Dependent elaboration can distinguish constructor and monadic spellings of
the same free tree during rewriting. This example needs only CSLib's
`Cslib.Foundations.Data.PFunctor.Free` at the current pin:

```lean
example {P : PFunctor} {α : Type}
    (F : PFunctor.FreeM P α → Type) (a : P.A)
    (next : P.B a → PFunctor.FreeM P α)
    (observe : F ((PFunctor.FreeM.lift a).bind next) → Nat)
    (value : F (PFunctor.FreeM.liftBind a next))
    (h : ∀ x, observe x = 0) : observe value = 0 := by
  change F ((PFunctor.FreeM.lift a).bind next) at value
  rw [h]
```

The direct application `exact h value` also works. Aligning the index avoids
an imported reducibility override and preserves upstream simp direction.

The dependent event boundary can be reproduced using only Mathlib's
`Mathlib.Algebra.FreeMonoid.Basic` and
`Mathlib.Data.PFunctor.Univariate.Basic`:

```lean
example {P : PFunctor} (a : P.A) (answer : P.B a)
    (observe : FreeMonoid P.Idx → Nat)
    (h : ∀ event : P.Idx, observe (FreeMonoid.of event) = 0) :
    observe (FreeMonoid.of (α := P.Idx) ⟨a, answer⟩) = 0 := by
  exact h ⟨a, answer⟩
```

Here direct application succeeds where rewriting can reject the reconstructed
Sigma/`Idx` pair at implicit transparency. The retained local `Idx` overrides
in trace and supply name the concrete generator/counting consumers and their
removal conditions. They do not require exposing the free-monoid carrier.

| Area | Next check and acceptance condition |
|---|---|
| Kernel-only `rfl` | [`KernelRfl.lean`](../../PolyFun/Logic/KernelRfl.lean) adds `kernel_rfl`, built like core's `decide +kernel` but for equations without a `Decidable` instance. Propose it to core as `rfl +kernel`, with the restore after a kernel failure; remove the local tactic at the pin that ships it. |
| Dependent events and request-network transport | Test an owning constructor/eliminator API against the generator reproducer; remove each override only after dependent lookup, supply, and transport consumers compile. |
| Cofree polynomials, displayed constructions, and pattern-runs-on-matter | Follow an object equality and dependent continuation through public object/lens equations; preserve type-level tensor and unit computation. |
| Reactive networks and realizability closure | Minimize actual transport/update consumers, retaining coherent representation and admissible-step data. |
| Core/CSLib dependent automation | Recheck the independent free-tree and event reproducers at a coordinated pin upgrade; treat WP/`vcgen` result-index matching as a separate question. |
| Simp lemmas over concrete polynomial abbreviations | A simp lemma whose left side carries `P.B a` in an implicit argument, as `FreeM.lift a` does, misses a goal in which `P` is a concrete `A y^ B`, `y`, `C`, `linear` or `purePower`, because simp reduces that argument to `B` before it consults its index. PolyFun's generic lift equations mark the argument `no_index`, as CSLib's `foldFreeM_lift` does, and [`ConcreteSimp.lean`](../../PolyFunTest/PFunctor/ConcreteSimp.lean) tests them against `Bool y^ Nat`. CSLib's `FreeM.liftM_lift` and `liftM_lift_bind` still miss. [`ToCslib/Data/PFunctor/Free/Basic.lean`](../../ToCslib/Data/PFunctor/Free/Basic.lean) stages `no_index` restatements, `FreeM.liftM_lift'` and `liftM_lift_bind'`, whose `Bool y^ Nat` cases are in `ConcreteSimp.lean`; remove them once a CSLib pin marks the originals `no_index`. The same file stages `FreeM.liftM_ite` and `liftM_dite`, which interpret a conditional and belong beside CSLib's `liftM_pure`. `FreeM.allOutputs_lift` and `FreeM.someOutput_lift` also miss, and `no_index` alone does not repair them: simp unifies their predicate `p : P.B a → Prop` before `FreeM.lift a` determines `P`, so the predicate's type is stuck. Rewrite with them on a concrete interface until a restatement fires under plain `simp` there. |
| CSLib polynomial W/M-types and resumptions | cslib#1088 adds `FreeM.toW` and `FreeM.ofW` to `Free.W`, which PolyFun does not declare, together with `M.dest_inj`, `M.corec_dest`, `W.toM`, `M.toW_toM`, and a `PFunctor.Resumption` API whose sum lists the summands in the opposite order. PolyFun declares the last five in [`M.lean`](../../PolyFun/PFunctor/M.lean), [`M/WellFounded.lean`](../../PolyFun/PFunctor/M/WellFounded.lean), and [`Resumption.lean`](../../PolyFun/PFunctor/Resumption.lean). At the pin that contains the request, adopt or rename each one so the co-import canary still elaborates. |
| Polynomial bounds in an encoded size | `StepClass.IsPolyBounded a f` ([`PolyRun.lean`](../../PolyFun/Realizability/PolyRun.lean)) bounds a function on represented values by `c * (size a x + 1) ^ d`. CSLib's `Cslib.PolynomiallyBounded` bounds a function `ℕ → ℕ`, and `Cslib.polynomiallyBounded_iff_le` puts it in the same `c * (n + 1) ^ d` form. Through that lemma, `IsPolyBounded a f` is equivalent to `∃ bound, Cslib.PolynomiallyBounded bound ∧ ∀ x, f x ≤ bound (size a x)`; no PolyFun module states the equivalence. PolyFun keeps its definition because CSLib's module publicly imports `Mathlib.Analysis.Asymptotics.Lemmas`, which PolyFun's core modules do not import directly. Restate `IsPolyBounded` through CSLib's definition once that import is acceptable in core or CSLib states the bound without it. |
