# Probability

PolyFun interprets its programs measure-theoretically, as Giry interpretations with Mathlib's
`Measure` and `Kernel`. The measure modules live beside the constructions they interpret, and
`import PolyFun` loads them. They contain no cryptographic security notions; those belong in
[VCVio](polyfun-and-vcvio.md).

## Scope

The measure modules hold statements about measures that need no security notion: subprobability
measures and kernels, and the measures and kernels that free programs, kernel handlers and their
paths denote. Security experiments, distinguishing advantage, adversary classes, negligibility,
hardness assumptions, named reductions and schemes stay downstream.

A generic construction takes a monad, a semantic carrier or an observation as a parameter, and
the measure modules supply measure-valued instances of those parameters.

## Conventions

- **Measures, not mass functions.** The measure modules use Mathlib's `Measure` and `Kernel` and
  the Giry operations (`Measure.bind`, `Measure.dirac`, `Kernel.comp`). They do not use `PMF`: the
  lawful monad instance on `PMF` lives in
  `Mathlib.Probability.ProbabilityMassFunction.Constructions`, whose import closure brings in most
  of Mathlib's analysis. A PMF bridge relates the construction of a measure module `<M>.lean` to
  `PMF`, through `PMF.toMeasure` and `Measure.toPMF`, in the sibling module `<M>/PMF.lean`. A
  bridge imports as little of `Mathlib.Probability.ProbabilityMassFunction` as it needs.
- **Subprobability for failure.** A computation that may fail to return denotes a measure of total
  mass at most one (`MeasureTheory.IsSubprobabilityMeasure`), so failure needs no `Option` wrapper.
  Missing mass is not always failure. The measure fold also loses mass at a step whose continuation
  is not almost-everywhere measurable, as the `reveal` program in
  [`MeasurabilityBoundary`](../../PolyFunTest/Probability/MeasurabilityBoundary.lean) shows. Over
  discrete answers every continuation is measurable, and the missing mass is the probability of
  failure. Mathlib's `IsZeroOrProbabilityMeasure` is a different condition: it allows only total
  mass `0` or `1`.
- **Explicit measurable spaces.** Theorems state the measurability hypotheses they use. Mathlib's
  `Measure.map` and `Measure.bind` return a junk value for a non-measurable function, so lemmas
  about them carry measurability or almost-everywhere measurability side conditions.
- **Staged Mathlib lemmas.** Lemmas that belong in Mathlib live under `ToCslib/MeasureTheory/` and
  `ToCslib/Probability/`, in paths that mirror Mathlib's, until they are upstreamed.

## Where the modules live

The measure interpretation of a construction lives in a `Measure` companion beside it, in the
measure home of its area. An area is a directory that holds one kind of construction, together with
its subdirectories. In `PolyFun/`, the areas with measure modules are `PFunctor/` (polynomial
interfaces), `PFunctor/Free/` (free programs), `PFunctor/Resumption/` (resumptions),
`PFunctor/Wiring/` (polynomial wiring), `Control/Monad/` (monads), `Control/Domain/` (partial
results), `Control/Semantics/` (correspondences), `Interaction/Multiparty/` (observations) and
`IPFunctor/Scoped/` (scoped syntax). A measure interpretation of another kind of construction starts
a new area. Each such area has one measure home: `<area>/Measure.lean` holds the area's main measure
module, and `<area>/Measure/` holds the others.

A subdirectory of an area uses the area's home, unless it is an area itself. Free programs
therefore have one home: a measure reading of their paths, weakest preconditions or costs
(`Free/Path`, `Free/WP`, `Free/Cost`) belongs in `PFunctor/Free/Measure/`, not in a companion under
`Free/Path/`, `Free/WP/` or `Free/Cost/`. Polynomial wiring is an area of its own, although it
sits inside `PFunctor/`, so its measure module is `PFunctor/Wiring/Measure.lean`.

The staged lemmas are about Mathlib's and core's types, not about PolyFun constructions, so they
live in `ToCslib/MeasureTheory/` and `ToCslib/Probability/`, in paths that mirror Mathlib's. Like
the rest of `ToCslib`, they import no PolyFun module.

In the whole repository, only a PMF bridge imports `Mathlib.Probability.ProbabilityMassFunction`,
and a bridge imports only its `Basic` or `Monad` module. `Basic` adds one Mathlib module to the
measure theory that the measure modules already import, and `Monad` one more, while
`Constructions`, which holds the lawful monad instance, adds more than a thousand.
`scripts/check-modules.sh` checks both rules on direct imports only, so a module may still reach
`Constructions` through another Mathlib module: `Mathlib.Probability.Distributions.Uniform`
imports it and passes the check. The script takes a module for a bridge when its path is
`<M>/PMF.lean` and a module `<M>.lean` sits beside it, and does not check that `<M>.lean` is a
measure module.

## Decisions on terminal observations

A terminal report is a kernel on the result and final state produced by `FreeM.runKernel`.
If `coarse = g ∘ₖ fine`, a decision `d` on the coarse report has the same action law as
`d ∘ₖ g` on the fine report, at every initial state (`FreeM.comp_runKernel_of_factor`).
This uses the same `g` for every handler. For deterministic displays,
[`Observation.Refines.exists_comp_runKernel`](../../PolyFun/Interaction/Multiparty/Measure.lean)
obtains the processing function from `coarse.Refines fine` when the fine report space is discrete.

The statistical comparison is described by
[Fritz, Gonda, Perrone and Rischel, §5](https://doi.org/10.1016/j.tcs.2023.113896).
[Robert Hawkins’s Lean formalization](https://github.com/linglib-community/linglib/blob/6745836b0510fd75285d72f605961b26b8dcd0eb/Linglib/Core/Probability/Decision/Blackwell.lean#L417)
relates kernel comparison to function factorization for deterministic experiments.

## Contents

- **Subprobability measures**
  ([`Subprobability`](../../ToCslib/MeasureTheory/Measure/Subprobability.lean)).
  `IsSubprobabilityMeasure μ` states `μ Set.univ ≤ 1`. It has instances for `dirac`, products
  and pushforwards, and `isSubprobabilityMeasure_bind` keeps the bound through a bind with an
  almost-everywhere measurable subprobability family. `Measure.defect` is the missing mass.
- **Subprobability kernels**
  ([`Subprobability`](../../ToCslib/Probability/Kernel/Subprobability.lean)).
  `IsSubprobabilityKernel κ` bounds every fibre. Constant, restricted, pushed-forward,
  pulled-back, composed and product kernels keep the bound, and every Markov kernel is a
  subprobability kernel.
- **Optional outcomes and sums**
  ([`MeasurableSpace/Option`](../../ToCslib/MeasureTheory/MeasurableSpace/Option.lean),
  [`MeasurableSpace/Sum`](../../ToCslib/MeasureTheory/MeasurableSpace/Sum.lean),
  [`Measure/Option`](../../ToCslib/MeasureTheory/Measure/Option.lean)).
  `Option α` carries the coproduct σ-algebra generated by `some` and the point `none`, and it is
  discrete, or has measurable singletons, when `α` does. The same holds for a sum `α ⊕ β`, whose
  injections are measurable embeddings. `Measure.dropNone` keeps the mass of the present outcomes.
  `Measure.withFailure` completes a subprobability measure to a probability measure on `Option α`
  by putting the missing mass on `none`. The two are inverse bijections between subprobability
  measures on `α` and probability measures on `Option α` (`dropNone_withFailure`,
  `withFailure_dropNone`).
- **Exceptional outcomes**
  ([`MeasurableSpace/Except`](../../ToCslib/MeasureTheory/MeasurableSpace/Except.lean),
  [`Measure/Except`](../../ToCslib/MeasureTheory/Measure/Except.lean)).
  `Except ε α` carries the coproduct σ-algebra generated by `error` and `ok`, both measurable
  embeddings. Mathlib's `Measure.comap Except.ok` keeps the mass of the successful outcomes. It is
  the Giry bind that sends errors to zero (`comap_ok_eq_bind`), and it commutes with maps and
  binds of successful values (`comap_ok_map`, `comap_ok_bind`).
- **Bit vectors**
  ([`MeasurableSpace/Instances`](../../ToCslib/MeasureTheory/MeasurableSpace/Instances.lean)).
  `BitVec n` carries the discrete σ-algebra `⊤`.
- **Uniform measures**
  ([`UniformOn`](../../ToCslib/Probability/UniformOn.lean)).
  Mathlib's `uniformOn s` is the counting measure conditioned on `s`: a probability measure when
  `s` is finite and nonempty, and zero when `s` is infinite. The staged lemmas give the mass of a
  point and of a decidable event under the uniform measure on a finite type or a finite set, and
  integrals and products of uniform measures. A measurable equivalence carries `uniformOn s` to
  `uniformOn (e '' s)` for every set, with no finiteness or measurable singletons
  (`MeasurableEquiv.map_uniformOn`). With measurable singletons, a measurable map injective on `s`
  does the same (`map_uniformOn_of_injOn`), so a measurable bijection preserves the uniform measure
  on the whole space (`map_uniformOn_univ_of_bijective`, `uniformOn_univ_map_equiv`).
- **Uniform measures and mass functions**
  ([`UniformOn/PMF`](../../ToCslib/Probability/UniformOn/PMF.lean)).
  The first PMF bridge. A mass function is the uniform measure on a finite set exactly when it
  gives each point of the set mass `1 / #s` (`PMF.toMeasure_eq_uniformOn_iff`), and
  `Measure.toPMF` of the uniform measure has these masses (`Measure.toPMF_uniformOn_apply`). The
  bridge imports only `Mathlib.Probability.ProbabilityMassFunction.Basic`. Mathlib has no uniform
  mass functions: `PMF.uniformOfFinset` no longer exists, and `PMF.uniformOfFintype` and the
  `PMF.uniformOfFinset_*` lemmas are deprecated aliases of the measure `Measure.uniformOfFinset`
  and its lemmas.
- **Independent trials on a finite type**
  ([`Distributions/SetBernoulli`](../../ToCslib/Probability/Distributions/SetBernoulli.lean)).
  Each element of a finite type is taken with its own probability, and the subsets are weighted
  by products. The statements are finite sums over `ℝ≥0∞`. Mathlib's `setBernoulli` is the
  measure for one probability shared by every element. A subset with a marked element is an
  element that is taken together with a subset of the others
  (`Finset.sum_powerset_prod_mul_prod_sdiff_mul_sum`). When every subset outside a family has
  small weight, the mean weight of the random subset is bounded through the subsets in the family
  (`ENNReal.sum_mul_le_add_mul_sum_indicator`).
- **Guessing one coordinate of a product**
  ([`Integral/Marginal`](../../ToCslib/MeasureTheory/Integral/Marginal.lean)).
  Under a finite product of probability measures, a measurable function that ignores coordinate
  `i` takes the value of coordinate `i` with probability at most the largest mass that the law of
  coordinate `i` gives a point (`Measure.pi_setOf_eq_apply_le`).
- **Scoped terms over random tapes**
  ([`Scoped/Measure`](../../PolyFun/IPFunctor/Scoped/Measure.lean)).
  An interpretation that depends on a tape makes the meaning of a scoped term a function of the
  tape. If the interpretation of every head the term uses ignores coordinate `i`, so does the
  meaning (`Term.denote_update_eq`). An observation of the meaning then equals coordinate `i` with
  probability at most the largest mass of a point under that coordinate's law
  (`Term.pi_setOf_denote_eq_apply_le`), which is `1 / |X i|` for a uniform coordinate
  (`Term.pi_setOf_denote_eq_apply_le_inv_card`). In
  [`Scoped/Measure`](../../PolyFunTest/IPFunctor/Scoped/Measure.lean), a program that reads the
  coordinate equals it with probability one, so the side condition is needed.
- **Partial results**
  ([`Domain/Measure/Measurable`](../../PolyFun/Control/Domain/Measure/Measurable.lean),
  [`Domain/Measure`](../../PolyFun/Control/Domain/Measure.lean)).
  In the measurable structure on `DomainResult ε α`, bottom and every error are atoms, and the
  values carry the σ-algebra of `α`. `DiscreteOrder ε` carries `⊤`, so errors need no σ-algebra
  on `ε`. `DomainResult.measurableEquiv` identifies results with `Option (DiscreteOrder ε ⊕ α)`, and
  its underlying function is the identity. `measurableEquivSum` identifies them with
  `Option (ε ⊕ α)` when `ε` is discrete. There is no instance on `WithBot α` in general. A measure
  `ν` on results splits into `DomainResult.success ν`, the subprobability measure of its values,
  and `DomainResult.failureMass ν`, the mass of bottom plus the errors. For a subprobability
  measure, the defect of `success ν` is the defect of `ν` plus `failureMass ν` (`defect_success`),
  so for a probability measure it is `failureMass ν` (`defect_success_eq_failureMass`). The
  pushforward of a probability measure along `toOption` is the failure completion of `success ν`
  (`map_toOption_eq_withFailure`). The failure mass of a pushforward `μ.map g` is the mass of the
  points at which `g` returns no value (`failureMass_map`).
- **The measure fold**
  ([`PFunctor/Measure`](../../PolyFun/PFunctor/Measure.lean),
  [`Free/Measure`](../../PolyFun/PFunctor/Free/Measure.lean)).
  `PFunctor.FreeM.measureFold μ` folds a free program into a measure on its results with
  `Measure.bind`, under arbitrary per-operation answer measures `μ`: probability measures,
  subprobability measures for operations that can fail, or other weightings. An unmeasurable
  continuation folds to zero. Subprobability answers give a subprobability result, and over
  discrete answers probability answers give a probability result. Substitution is pullback:
  folding a program simulated by a free handler is folding the source program under the
  measures its implementations fold to (`measureFold_liftM`), the measure counterpart of
  `wpFold_liftM`. `PFunctor.AnswerMeasure` assigns a probability measure to each operation, and
  `PFunctor.FreeM.denote` is the fold under it. Over discrete answers, `denote` preserves bind and
  map out of a discrete result type (`denote_bind_of_discrete`, `denote_map_of_discrete`), and two
  independent runs, the first with a discrete result type, denote the product measure
  (`denote_bind_bind_prod_mk_eq_prod`).
  A lens transports an answer law by pushing each target answer through its reply map.
  `FreeM.measureFold_mapLens` gives this law for a whole program. When the pushed
  measures agree with the source measures, use `FreeM.denote_mapLens`.
- **Expectations through the fold**
  ([`Free/Measure/Lintegral`](../../PolyFun/PFunctor/Free/Measure/Lintegral.lean)).
  `OpSpec.lintegral ν` specifies a call at `a` by the integral of its continuation under `ν a`. Its
  fold `wpFold (OpSpec.lintegral ν) x post` is the expectation of `post`, taken one call at a time.
  The fold needs no measurable space on the results and no measurability of `post`, and the
  results may lie in any universe. For all answer measures, the integral of `post` against the
  measure fold is at most the fold (`lintegral_measureFold_le_wpFold`). Over discrete answers, the
  two are equal for a measurable `post` (`lintegral_measureFold_eq_wpFold`).
  The laws of the integral at one call pass to the fold through the generic laws of
  [`Free/WP`](../../PolyFun/PFunctor/Free/WP.lean). Over discrete answers the fold is additive
  and homogeneous in `post` (`wpFold_lintegral_add`, `wpFold_lintegral_finset_sum`,
  `wpFold_lintegral_const_mul`). For all
  answer measures it is superadditive (`le_wpFold_lintegral_add`), as the lower integral is, and
  commutes with scaling by a finite constant (`wpFold_lintegral_const_mul'`).
  To see why `post` matters even for a pure return, give a bit the measurable sets `∅` and
  `univ`, and pay one for true and zero for false. On `pure true`, the fold pays one. The
  lower integral against the output measure is zero because every nonnegative measurable
  function below this payoff is constant and must be zero at false.
  A gap can also arise at a call, where the measure fold gives zero if the family of continuation
  measures is not almost everywhere measurable. Over discrete answers, the mass
  of a measurable event is the fold of its indicator (`measureFold_apply_eq_wpFold`). For source
  and target interfaces with discrete answers, pulling the integration spec back along a free
  handler uses the measures of its implementations (`OpSpec.lintegral_pullback`).
- **The expectation through a one-hole context**
  ([`Free/Measure/Context`](../../PolyFun/PFunctor/Free/Measure/Context.lean)).
  A one-hole context of a program reads, under `OpSpec.lintegral ν`, as an affine function of
  the value at its hole (`Context.wpFold_lintegral`). The slope is `Context.reach ν ctx`, the
  product of the masses of the answers taken along the context, and the constant is the reading
  with zero at the hole. So the expectation of a program is affine in the expectation of the
  subprogram at any hole and at any cursor (`wpFold_lintegral_plug`,
  `Cursor.Spine.wpFold_lintegral_eq`). Two programs that differ only below a hole have
  expectations that differ by at most the reach of the hole times the expectation there
  (`wpFold_lintegral_plug_le_add`). The reach is the mass with which the context, run as a
  program, ends at its hole (`Context.reach_eq_wpFold_withHole`,
  `Context.measureFold_withHole_singleton_none`), and it is at most one under subprobability
  answers (`Context.reach_le_one`). The answer spaces have measurable singletons, and nothing
  else is assumed of them. The statement at one layer is `PFunctor.Obj.lintegral_snd_plug`.
- **Where a run stops**
  ([`Free/Measure/Stopping`](../../PolyFun/PFunctor/Free/Measure/Stopping.lean)).
  `takeUntil x stop` runs a program to the first cursor at which a rule holds, or to its end. The
  probability that it ends at a given cursor is the reach of the cursor
  (`wpFold_lintegral_takeUntil_indicator`, `measureFold_takeUntil_singleton`). The cursor must be
  one at which the run can end: the rule holds there or the program has finished, and the rule
  holds nowhere earlier on the way (`mem_support_takeUntil_iff`). At any other cursor the
  probability is zero (`wpFold_lintegral_indicator_of_notMem_support`). Under the rule
  `Cursor.atCallOf charged n`, a run can end at every cursor that stands at call `n`
  (`Cursor.mem_support_takeUntil_atCallOf`). Over countable answers, the value of a program is
  the sum over these cursors of the reach times the value of what is left
  (`wpFold_lintegral_eq_tsum_support_takeUntil`), and under probability measures their reaches
  sum to one (`tsum_reach_support_takeUntil`).
- **Expected sums over the positions of a run**
  ([`Free/Measure/Positions`](../../PolyFun/PFunctor/Free/Measure/Positions.lean),
  [`Free/Measure/Leaves`](../../PolyFun/PFunctor/Free/Measure/Leaves.lean)).
  Under answer measures, `cursorSum (OpSpec.lintegral ν) x c` is the expected sum of the charges
  at the cursors that a run passes. Over countable answers it is the sum over all cursors of the
  reach of the cursor times its charge (`cursorSum_lintegral_eq_tsum`), and a charge for each
  request sums to the expected charge (`cursorSum_lintegral_headCharge`). If after `i` answers the
  next answer leads to a bad cursor with probability at most `f i`, a run with at most `q`
  requests meets one with probability at most `∑ i < q, f i`
  (`wpFold_lintegral_takeUntil_le_sum_range`). With `f i = i * p` the bound is `q.choose 2 * p`
  (`wpFold_lintegral_takeUntil_le_choose_two_mul`). Two families of answer measures whose integrals of
  functions bounded by one differ by at most `ε a` at each request give values that differ by at
  most the expected sum of `ε` along the run (`wpFold_lintegral_le_add_expectedCharge`), and by
  at most `q * ε` for a constant `ε` (`wpFold_lintegral_le_add_mul`). The value of a program is
  the sum over its cursors of the reach times the value at the leaf
  (`wpFold_lintegral_eq_tsum_reach`), so the probability of a whole run is the reach of its
  terminal cursor. Comparing that reach under two families gives the coefficient-H bound of
  Patarin (`wpFold_lintegral_le_add_of_reach_le`). Its hypothesis compares answer measures that
  do not depend on the history.
- **Pairs of calls**
  ([`Free/Measure/Pairs`](../../PolyFun/PFunctor/Free/Measure/Pairs.lean)).
  At each call of a set `second`, `pairCharge` counts the earlier calls of a set `first` and the
  earlier calls of `second`. Summed along a run with at most `q₁` calls of `first` and `q₂` of
  `second`, the counts are at most `q₂ * q₁` and `q₂.choose 2` (`cursorSum_pairCharge_le`). If the
  next answer at a call of `second` collides with each earlier call with probability at most
  `β`, the run meets a collision with probability at most `β * (q₂ * q₁ + q₂.choose 2)`
  (`wpFold_lintegral_takeUntil_le_pairs`).
- **The finder inequality for selected trees**
  ([`Free/Measure/Selected`](../../PolyFun/PFunctor/Free/Measure/Selected.lean)).
  A display marks answers, and a selected tree of a program has a subtree below each marked
  answer ([polynomial functors](pfunctor.md#selected-trees)). Over finite answers with
  probability measures, let `obs a` bound the measure of every set of answers to `a` that
  contains no marked set (`Display.ContainsMarked`). The slack of a program, `FreeM.slack obs t`,
  keeps the factor `1 - obs a` of the least slack below each request. On a program that asks
  the same requests on every path it is the product of the factors. `OpSpec.finder S ν` is the
  probability that a finder returns a selected tree. The finder runs once below every answer. It
  succeeds when the answers below which a run succeeded contain a marked set and an answer drawn
  from `ν` is one of them. The finder that draws the answer first has the same probability
  (`OpSpec.finder_apply_eq_sum_mul`). `finder_bound` bounds the weight of a postcondition by
  `(1 - slack) + slack * p`, with `p` the fold of the finder. Without a selected tree whose leaves
  satisfy the postcondition the finder never succeeds (`wpFold_finder_eq_zero`), so a
  postcondition of probability above `1 - slack` has such a tree
  (`nonempty_selected_of_one_sub_slack_lt`). The family of marks enters only through `obs`. For
  sets of `k a` answers it is `k a - 1` times the largest measure of one answer
  (`measure_le_of_not_containsMarked_subsetsOfCard`). With one mark the finder is the integration
  spec (`OpSpec.finder_single`), and with every answer marked it is the product of the runs
  (`OpSpec.finder_all`).
- **The finder as a program**
  ([`Free/Measure/Finder`](../../PolyFun/PFunctor/Free/Measure/Finder.lean)).
  `FreeM.find S leaf t` runs the finder over the requests of `t` and uniform draws (`Draw`,
  answered by `OpSpec.finderRun ν`), and returns a selected tree, if it finds one, with the number
  of runs it made. At a request it runs below one answer drawn from `ν`; if that run found
  something it searches the other answers in a uniform order, and its state is the request
  dissected into the answers tried, with their results, and the answers not yet tried
  ([McB08](../../REFERENCES.md)). It succeeds with the probability of the fold of
  `OpSpec.finder S ν` (`wpFold_find_success`). The results below the answers are a sampled supply
  read in the order of the draws, so the search is analysed by sampling first. For the display
  of sets of `k a` answers under uniform answers, the expected number of runs is at most the fold
  of the answer measures scaled by `k` (`wpFold_find_count_le`), the product of the thresholds
  over a fixed list of requests (`wpFold_find_sample_count_le`).

  For an executable program use `FreeM.findWith S sel leaf t`. A `Display.Selector S` decides
  when the successful answers support a configuration and picks one when they do.
  `Display.Selector.subsetsOfCard` tests the cardinality and picks the first successful answers
  in a supplied enumeration without duplicates. The success and count theorems
  (`wpFold_findWith_success`, `wpFold_findWith_count_le`) work for every selector.
  `find` uses classical choice for arbitrary displays. Both programs leave draws to the handler.
- **The expectation algebras**
  ([`Free/Measure/Expectation`](../../PolyFun/PFunctor/Free/Measure/Expectation.lean),
  [`Monad/Measure/Expectation`](../../PolyFun/Control/Monad/Measure/Expectation.lean)).
  `expectationAlgebra ν` is the ordered monad algebra that the integration spec induces
  (`OpSpec.toMAlgOrdered`). It is defined for all answer measures and answer universes. PolyFun's
  program-logic bridges make it an exact weakest-precondition interpretation in which `wp x post`
  is the fold of `post`. Over discrete answers, the fold of a measurable `post` is its integral
  against the output measure (`expectationAlgebra_μ_bind_pure`). Under subprobability answers
  the algebra restricts to the probability carrier `Set.Iic (1 : ℝ≥0∞)` (`probabilityAlgebra`).
  The carrier of an ordered monad algebra lies in the universe of the values, so these algebras
  apply to values in `Type`.
  `expectationAlgebraULift ν` is the algebra of the lifted spec `(OpSpec.lintegral ν).ulift` over
  `ULift ℝ≥0∞`, for values in any universe. `ExpectationWP.algebra m` and
  `ExpectationWP.algebraULift m` are the expectation algebras of any lawful measure semantics
  `m`. On free programs over discrete answers, they are the algebras of the integration spec of
  the answer measures (`ExpectationWP.algebra_freeM`, `ExpectationWP.algebraULift_freeM`). All of
  these algebras are definitions. `open scoped PFunctor.FreeM.Expectation` installs the algebra of
  `PFunctor.AnswerMeasure`.
- **Forks at a stopping rule**
  ([`Free/Measure/Fork`](../../PolyFun/PFunctor/Free/Measure/Fork.lean)).
  A fork runs a program to a stopping point and then runs what is left twice (`forkUntil`, in
  [`Free/Cursor/Stopping`](../../PolyFun/PFunctor/Free/Cursor/Stopping.lean)). Under answer
  measures of total mass at most one, and for every rule, the square of the expectation of `S`
  is at most the expectation over the fork of the product of `S` at the two outputs
  (`sq_wpFold_lintegral_le_forkUntil`). Over discrete answers the two runs can be asked to take
  different answers at the stopping point (`Path.Forked.Diverges`). At that request the
  one-hole context isolates the weight of the matching reply. Its contribution is the atom
  mass times the squared continuation value, averaged over first replies and stopping points
  (`replyAgreement`). Equivalently, run the fork and keep just the pairs that answer a
  request with the same reply (`replyAgreement_eq_wpFold_forkUntil`). A pair of leaves
  contributes zero. The second moment splits exactly into this term and the diverging forks
  (`wpFold_takeUntil_sq_eq_forkUntil_add_agreement`). For an output-selected rule,
  `forking_bound_with_agreement` keeps the sum of these terms. The square is then at most
  the expectation over the diverging forks plus `c` times the expectation of `S`, where `c`
  bounds the mass of one answer at the stopping points and `S` vanishes on the runs that end
  before the rule holds (`sq_wpFold_lintegral_le_forkUntil_diverges_add`). `forking_bound` sums
  this bound over a finite family of rules, for the fork whose rule is chosen from the output of
  the first run (`forkBy`).
  For a finite selector, `FreeM.forking_bound_mul` collects the selector masses into
  a product bound by finite Cauchy–Schwarz. The loss term uses the same atom cap as
  `FreeM.forking_bound`. The numerical lemma `ENNReal.le_mul_add_rpow_of_mul_tsub_le`
  solves that inequality when the number of indices is positive.
  Restricted to one rule, that fork is the fork at the rule
  (`wpFold_lintegral_forkBy_eq_forkUntil`). For discrete answers,
  `wpFold_lintegral_forkBy_diverges` computes the mass of divergent pairs selecting the
  same index. It sums `replyDivergence` over the stops. Each summand integrates the
  product of continuation values at distinct replies to a single stopped request.
  This identity needs neither a reachability hypothesis nor a bound on the measure.

  For a numbered call, [trace replay](../../PolyFun/PFunctor/Supply/Replay.lean)
  implements that fork from a log. `TraceList.beforeAt?` keeps every earlier
  request and reply, including those at other positions. `forkByTrace` reruns the
  program from its root with that supply, issuing live requests from the selected
  call onward. It checks both replies and the second selection after the run.
  An absent occurrence yields no pair. `forkByTrace_eq_forkBy` identifies the
  resulting program with the path fork followed by classification.
  `forkByTrace_map` allows a projection of the returned values whenever the
  selection can be computed from them. The folds of the fork programs for every
  specification are in [`Free/WP/Stopping`](../../PolyFun/PFunctor/Free/WP/Stopping.lean), with
  the possible outputs of `forkBy` (`some_mem_support_forkBy_iff`). The traces of a diverging
  fork share the trace of the prefix and continue with two different answers to one request
  (`Path.Forked.exists_trace_eq_of_diverges`), and a path stops before call `n` of an operation
  exactly when it holds more than `n` calls of it
  (`Path.head?_residual_cut_atCall_ne_none_iff`). Every fork has one shape: two runs share a
  program and complete it with programs of the same value, and the square of the expectation
  over the shared program is at most the expectation of the product of the two completions
  (`sq_wpFold_lintegral_le_completions`); the fork at a rule is the case that shares the run up to
  the stopping point.
- **Forks with `k` branches**
  ([`Free/Measure/Completions`](../../PolyFun/PFunctor/Free/Measure/Completions.lean)).
  `forksUntil program stop k` runs to the stopping point and then `k` times what is left, and
  `Path.Forks k program` are its paths. The `k`-th power of the expectation is at most the
  expectation over the fork of the product of `S` at the `k` outputs
  (`pow_wpFold_lintegral_le_forksUntil`, from `pow_wpFold_lintegral_le_completions`), by the
  power-mean inequality for one measure (`MeasureTheory.pow_lintegral_le_lintegral_pow`). When
  the branches must take pairwise different answers at the stopping point, the correction is `c`
  times the expectation for each of the `k.choose 2` pairs
  (`pow_wpFold_lintegral_le_forksUntil_diverges_add`). With two branches these are the bounds
  for `forkUntil` (`wpFold_forksUntil_two`).
- **Sampling a supply first, or calling on demand**
  ([`Supply/Sample`](../../PolyFun/PFunctor/Supply/Sample.lean)).
  A supply holds a list of answers at each operation. `Supply.sample positions` samples one with
  a call for each listed position, and `Supply.runOr` runs a program against a supply and makes
  the call once the list at a position is empty. The two ways of answering agree under every
  specification whose calls commute and whose unused calls keep each constant
  (`OpSpec.Commutative`, `OpSpec.Affine`, `wpFold_sample_bind_runOr`). Answers the program never
  reads are integrated out, so no bound on its calls is needed. Over countable answers and
  probability measures, sampling first gives the output measure of the program
  (`measureFold_sample_bind_runOr`). A supply cut before answer `n` at `i` is a sampled supply
  with fresh entries past the cut (`wpFold_sample_takeAt`), so a run against the supply and a
  rerun against the cut supply with one fresh answer at `i` are two completions of a shared
  program. The square of the mass of a set is at most the mass of that fork on pairs in the set
  (`Supply.forkAt`, `sq_measureFold_le_measureFold_forkAt`). The cut is chosen in the supply, not
  in the run, so no premise that a run reaches it is needed.
- **Rewinding until a second success**
  ([`Free/Measure/Rewind`](../../PolyFun/PFunctor/Free/Measure/Rewind.lean)).
  An extractor that reruns the residual at a cut until it succeeds again runs the retry
  resumption of the [cost guide](cost.md). If the success probability from the cut is `ε`, the
  reruns take at most `1 / ε` trials in expectation, and the first run reaches the cut and
  succeeds with probability `ε`, so the expected number of reruns is at most one
  (`wpFold_takeUntil_mul_retry_le`).
- **The expectation readings**
  ([`Free/Measure/WP`](../../PolyFun/PFunctor/Free/Measure/WP.lean)).
  `expectationWPMonad ν` is the weakest-precondition interpretation of `expectationAlgebra ν`, in
  which `wp x post` is the fold of `post`, and `upperExpectationWPMonad ν` is its dual reading, whose
  triples state upper bounds. Both are exact. `open scoped PFunctor.FreeM.Expectation` also
  installs the expectation reading of `PFunctor.AnswerMeasure`, and
  `open scoped PFunctor.FreeM.UpperExpectation` installs its dual. The integral of a postcondition
  against the output measure is at most its weakest precondition, for all answer spaces
  (`Expectation.lintegral_evalDist_le_wp`), so an upper-bound triple bounds the integral
  (`UpperExpectation.lintegral_evalDist_le_of_triple`). Over discrete answers, the two agree for a
  measurable postcondition (`Expectation.wp_eq_lintegral_evalDist`), and the expectation reading is
  the interpretation of `ExpectationWP.algebra (FreeM P)` (`ExpectationWP.toWPMonad_algebra_freeM`).
  The [program-logic guide](program-logic.md#expectation-readings-of-free-programs) describes their
  rules for `vcgen`.
- **Expected charge**
  ([`Free/Measure/ExpectedCharge`](../../PolyFun/PFunctor/Free/Measure/ExpectedCharge.lean)).
  `OpSpec.expectedCharge ν c` reads a call at `a` as costing `c a`, followed by the expected value
  of its continuation under `ν a`. Its fold with zero leaf costs is the expected charge, the
  expected counterpart of the worst-case `cost c x`. Under subprobability answers it is at most the
  worst case (`wpFold_expectedCharge_le_costWith`). Over discrete answers the fold of the leaf
  cost splits off (`wpFold_expectedCharge_eq_add`). A measurable leaf cost contributes its
  integral against the output measure (`wpFold_expectedCharge_eq_add_lintegral`).
  Under probability answers over discrete answer types, the expected charge is the integral
  of the charge of the completed path (`lintegral_measureFold_withPathCharge`), and the expected
  query count is the expected unit charge (`expectedQueryCount_eq_wpFold`).
  Expected cost transfers through a free handler as an instance of `wpFold_liftM_le`.
  If each implementation has expected charge at most `c a`, the
  simulated program's expected charge is at most the source program's under `c`, with each call
  answered by the measure fold of its implementation (`wpFold_expectedCharge_liftM_le`; the exact
  form is `wpFold_expectedCharge_liftM`).
- **Kernel handlers**
  ([`Free/Measure/Kernel`](../../PolyFun/PFunctor/Free/Measure/Kernel.lean),
  [`Free/Measure/Kernel/Transport`](../../PolyFun/PFunctor/Free/Measure/Kernel/Transport.lean),
  [`Wiring/Measure`](../../PolyFun/PFunctor/Wiring/Measure.lean)).
  A `KernelHandler P S` samples each operation's answer together with a successor state.
  `PFunctor.FreeM.runKernel` extends it to a kernel from initial states to results and final
  states, and it agrees with first interpreting a free handler's implementations
  (`runKernel_liftM`). Almost-everywhere state invariants and state projections transport from
  single steps to whole programs. `Wiring.runKernel` interprets recursive polynomial wiring.
  [`Free/Measure/Kernel/Handler`](../../PolyFun/PFunctor/Free/Measure/Kernel/Handler.lean) gives
  the constructions: pullback along a free handler (`KernelHandler.comap`, with `comap_comap`), the
  Dirac handler of a deterministic step (`KernelHandler.ofFun`, run by `runKernel_ofFun`), Markov
  program kernels from Markov operation kernels, and the stateless kernel of answer measures
  (`KernelHandler.ofMeasure`), whose run is the measure fold (`runKernel_ofMeasure`).
- **Possible outputs and positive mass**
  ([`Free/Measure/Support`](../../PolyFun/PFunctor/Free/Measure/Support.lean)).
  Over discrete answers and a result type with measurable singletons, every result of positive
  mass is in PolyFun's `MonadAttach` support of the program, and under answer measures of full
  support the two sets agree (`support_eq_setOf_measureFold_ne_zero`). Without full support, the
  two sets can differ. For all answer measures, a result that is not a possible output has
  probability zero (`wpFold_lintegral_indicator_of_notMem_support`). Over countable answers, an
  expectation is the sum over the possible outputs of the probability of each times the value
  there (`wpFold_lintegral_eq_tsum_support`). Take countable discrete answers and measurable singletons in the result
  type. Then a coupling judgment with a free program on the left may also require its left
  result to be a possible output (`FreeM.relWP_and_mem_support_left`).
- **Path measures**
  ([`Free/Measure/Path`](../../PolyFun/PFunctor/Free/Measure/Path.lean)).
  Use `queryCountMeasure` when only the number of queries matters. A single coin flip has two
  answer paths, both of length one. `withPathLength` returns the count before denotation, so
  measuring it requires no choice of measurable space on paths. Its mean, `expectedQueryCount`,
  is at most any total roll bound when the answer spaces are discrete
  (`expectedQueryCount_le_of_isTotalRollBound`).
  To measure events on completed paths, choose a measurable space on paths and use `pathMeasure`.
  Over discrete answer spaces, both measures have mass one. A measurable length map recovers
  the query-count measure (`map_length_pathMeasure_of_measurable`), and a measurable output
  map recovers the program denotation (`map_output_pathMeasure_of_measurable`). For the
  distribution of a cost of the path, see
  [generating polynomials of finite runs](pfunctor.md#generating-polynomials-of-finite-runs).
- **Measure semantics of monads**
  ([`Monad/Measure`](../../PolyFun/Control/Monad/Measure.lean),
  [`Monad/Measure/Failure`](../../PolyFun/Control/Monad/Measure/Failure.lean),
  [`Monad/Measure/Lossless`](../../PolyFun/Control/Monad/Measure/Lossless.lean)).
  `EvalDistSemantics m` interprets each computation `mx : m α` as a subprobability measure
  `evalDist mx` on its successful outputs, in every measurable structure on `α`. Under lawful
  semantics the missing mass is the probability of failure or divergence. Without the bind law it
  can also include mass lost by the free-program fold at a continuation whose law is not almost
  everywhere measurable. Four `Prop` mixins describe the laws of a semantics.
  `LawfulPureEvalDistSemantics` sends `pure` to a Dirac measure, `LawfulEvalDistSemantics` sends
  a bind with a measurable continuation to the Giry bind, and `LawfulFailureEvalDistSemantics`
  sends `failure` to zero. `LosslessEvalDistSemantics` states that every computation denotes a
  probability measure. Over a discrete source the laws need no measurability proofs
  (`evalDist_bind_of_discrete`, `evalDist_map_of_discrete`), and two independent draws denote the
  product measure (`evalDist_pair`).
- **Events and failure**
  ([`Monad/Measure/Event`](../../PolyFun/Control/Monad/Measure/Event.lean),
  [`Monad/Measure/WithFailure`](../../PolyFun/Control/Monad/Measure/WithFailure.lean),
  [`Monad/Measure/EvalDistEq`](../../PolyFun/Control/Monad/Measure/EvalDistEq.lean)).
  `prEvent mx` is the mass that `mx : m Prop` puts on `True`, so an event `p` of `mx : m α` has
  probability `prEvent (p <$> mx)`. The measure modules define no event notation, and state the
  event laws in this form. For a lawful monad with a lawful semantics, the mass of a measurable
  event is the weakest precondition of its indicator in the expectation reading,
  `MAlgOrdered.toWPMonad` over `ExpectationWP.algebra m` (`ExpectationWP.evalDist_apply_eq_wp`), and
  `prEvent mx` is the weakest precondition of the indicator of `{True}`
  (`ExpectationWP.prEvent_eq_wp`). The scope `ExpectationWP.Lower` installs that reading, with its
  laws and the rules that turn event bounds into triples
  ([event bounds](program-logic.md#event-bounds-through-core)). No `vcgen` rules are registered for
  it. For free
  programs over discrete answers, `PFunctor.FreeM.Expectation.prEvent_eq_wp` states the same
  equation in the scoped reading of `PFunctor.FreeM.Expectation`, which `vcgen` steps with the
  rules of the scope.
  `prFail mx` is the probability of failure or divergence: the defect of
  the output measure with the outputs erased to `PUnit`, so it needs no measurable structure and is
  defined at every universe. Under lawful semantics it is the defect in every measurable structure
  (`prFail_eq_defect`), and a lossless semantics never fails (`prFail_eq_zero_of_lossless`). A bind
  over a discrete source fails when its prefix fails, or when the continuation fails after a
  successful output (`prFail_bind_eq_add_lintegral_of_discrete`). Under the failure law, `failure`
  fails with probability one (`prFail_failure`) and `guard p` fails exactly when `p` does not hold
  (`prFail_guard`). `evalDistWithFailure` completes the output measure to a probability measure on
  `Option α` that puts the missing mass on `none`. Under lawful semantics that mass is `prFail`
  (`evalDistWithFailure_none_eq_prFail`). Otherwise the two can differ: the free program `reveal`
  in [`MeasurabilityBoundary`](../../PolyFunTest/Probability/MeasurabilityBoundary.lean) has
  `prFail` zero and puts mass one on `none`.
  `EvalDistEq mx my` says that two computations, possibly in different monads, give every event the
  same probability. Under lawful semantics it is equality of the output measures in the discrete
  structure (`evalDistEq_iff_evalDist_eq`), and maps and binds preserve it (`EvalDistEq.map`,
  `EvalDistEq.bind`, `EvalDistEq.bind_right`). Event probabilities and equality in distribution are
  stated for outputs in `Type`.
- **Instances**
  ([`Monad/Measure/Deterministic`](../../PolyFun/Control/Monad/Measure/Deterministic.lean),
  [`Free/Measure/EvalDist`](../../PolyFun/PFunctor/Free/Measure/EvalDist.lean),
  [`Domain/Measure/EvalDist`](../../PolyFun/Control/Domain/Measure/EvalDist.lean)).
  `Id`, `Option` and `Except ε` have lawful semantics: a Dirac measure at a returned value, and zero
  at a failure. `Id` is lossless. `PFunctor.FreeM P` has the semantics of `PFunctor.FreeM.denote`.
  It satisfies the pure law for any answer spaces, and is lawful and lossless over discrete
  answers. The instances name the universe of the results, as in `FreeM.{w, uA, u} P`, so they
  apply at results in any universe, independently of the universes of the operations and answers.
  A downstream instance at fixed universes must name its universes in the same way, as VCVio's
  instance for its oracle computations does (`OracleComp.{u, v, v} spec`); otherwise proofs that
  mix `prEvent` at two universes can fail to unify.
  `DomainResult ε` is not a monad. A partial result reaches the semantics through `toOption` and the
  `Option` instance, under which it denotes the values of its Dirac measure
  (`DomainResult.evalDist_toOption`).
- **Uniform draws**
  ([`Monad/Measure/Uniform`](../../PolyFun/Control/Monad/Measure/Uniform.lean),
  [`Free/Measure/Uniform`](../../PolyFun/PFunctor/Free/Measure/Uniform.lean)).
  `EvalDist.IsUniformOn mx s` states that the output measure of `mx` is `uniformOn s` in every
  measurable structure with measurable singletons, and `EvalDist.IsUniform mx` is the case
  `s = Set.univ`. The predicate names no sampler. On a finite type one output measure establishes
  it (`IsUniformOn.of_evalDist_eq`). Under lawful semantics, a map injective on `s` gives a uniform
  draw from the image (`IsUniformOn.map_of_injOn`), so a bijection keeps a draw uniform
  (`IsUniform.map_of_bijective`). A uniform draw from a finite nonempty set has failure probability
  zero. For an empty or infinite set, `uniformOn` is the zero measure and the failure probability
  is one (`IsUniformOn.prFail_eq_zero`, `IsUniformOn.prFail_eq_one`). Two independent uniform
  draws from finite types are uniform on their product (`IsUniform.pair`). Two uniform draws from one
  set are equal in distribution (`IsUniformOn.evalDistEq`), and equality in distribution preserves
  uniformity (`EvalDistEq.isUniformOn_iff`). Events of a uniform draw from a finite set are
  counting statements
  (`IsUniformOn.prEvent_eq`, `IsUniform.prEvent_eq` and the `prEvent_eq_singleton`,
  `prEvent_eq_zero_iff`, `prEvent_pos_iff` and `prEvent_eq_one_iff` forms). A bijection onto a
  second uniform draw transports events (`IsUniform.prEvent_comp_of_bijective`) and continuations
  (`IsUniform.evalDistEq_bind_comp`). A call to an operation whose answer measure is uniform is a
  uniform draw (`PFunctor.FreeM.isUniform_lift`). The answer measures of
  `PFunctor.AnswerMeasure.uniformOfFiniteNonempty` satisfy its hypothesis by `rfl`.
- **Transformers**
  ([`Monad/Measure/OptionT`](../../PolyFun/Control/Monad/Measure/OptionT.lean),
  [`Monad/Measure/ExceptT`](../../PolyFun/Control/Monad/Measure/ExceptT.lean)).
  `OptionT m` and `ExceptT ε m` denote the pullback of the run measure along `some` and
  `Except.ok`, so a `none` or an error is missing mass. `ExceptT` needs a σ-algebra on `ε`. Both
  are lawful when the base semantics is lawful, and `OptionT` satisfies the failure law when the
  base semantics preserves `pure`. Lifting preserves the output measure (`OptionT.evalDist_lift`,
  `ExceptT.evalDist_liftM`) and adds no failure (`OptionT.prFail_lift`). After a lifted draw, a
  guard contributes its condition to the event (`OptionT.prEvent_bind_guard`).
- **Bundled semantics**
  ([`Monad/Measure/SemanticsVia`](../../PolyFun/Control/Monad/Measure/SemanticsVia.lean)).
  `SemanticsVia m` selects a semantics as data instead of as an instance. It interprets `m` in an
  internal monad by a monad morphism, and then observes each internal computation as a
  subprobability measure. The observation need not preserve bind, so it may fix an initial state
  or an environment. `sem.prFail mx` is the mass missing under the selected observation. When
  `SemanticsVia.ofEvalDistSemantics` bundles a lawful semantics, this agrees with failure
  probability after output erasure (`SemanticsVia.ofEvalDistSemantics_prFail`).
  `SemanticsVia.optionT` and `SemanticsVia.exceptT` bundle the transformer observations above.
- **Couplings**
  ([`Measure/Coupling`](../../ToCslib/MeasureTheory/Measure/Coupling.lean),
  [`Measure/Coupling/Bind`](../../ToCslib/MeasureTheory/Measure/Coupling/Bind.lean)).
  `Measure.IsCoupling c μ ν` states that the joint measure `c` has
  marginals `μ` and `ν`, and `Measure.Coupling μ ν` bundles such a measure. The constructors are
  the diagonal, the graph of a measurable map, Dirac pairs, the swap and pushforwards. Finite
  measures of equal total mass have a normalized product coupling (`IsCoupling.smul_prod`).
  Every coupling has the same total mass as each of its marginals. A coupling concentrated on the
  graph of a measurable map is that map's graph coupling (`IsCoupling.joint_eq_map_of_ae_eq`), and
  composes with any coupling of its first marginal (`IsCoupling.trans_of_ae_eq`). Couplings of
  arbitrary relations do not compose in these modules. `IsCoupling.bind` composes a coupling with a
  measurable family of conditional couplings.
- **Relational program logic**
  ([`Monad/Measure/Relational`](../../PolyFun/Control/Monad/Measure/Relational.lean),
  [`Monad/Measure/Relational/Bind`](../../PolyFun/Control/Monad/Measure/Relational/Bind.lean),
  [`Monad/Measure/Relational/Deterministic`](../../PolyFun/Control/Monad/Measure/Relational/Deterministic.lean)).
  `ExpectationWP.CouplingPost μ ν R` asks for a coupling under which `R` holds almost everywhere.
  `ExpectationWP.RelWP mx my R` applies this to the successful outputs of two computations,
  possibly in different monads. For `Option ℕ`, two `some` values satisfy exactly the relation on
  their contents. Two `none` values satisfy every relation, even `False`, because the zero joint
  measure witnesses it. A `none` and a `some` have different total masses, so even `True` fails
  (`relWP_true_iff`). In that case the quantitative judgment `ExpectationWP.eRelWP` is zero for
  every reward because it takes the supremum over an empty family of couplings.

  An equality coupling gives equal output measures. For lawful semantics, an equality coupling
  in the discrete structure proves equality in distribution (`EvalDistEq.of_relWP_eq`).
  In the other direction, use `EvalDistEq.relWP_eq` for a measurable diagonal or
  `EvalDistEq.relWP_eq_of_ae_mem_countable` for a countably concentrated output measure with
  measurable singletons.

  Three constructors build couplings. `CouplingPost.and_of_ae_left` adds to the postcondition a
  left predicate that holds almost everywhere. The predicate need not be measurable.
  `couplingPost_of_map_restrict_le` starts from a measurable event `G` and a measurable map `g`.
  Suppose that the image of `μ` restricted to `G` under `g` is at most `ν`. Suppose also that `μ`
  and `ν` have the same finite mass. Then a coupling relates every `a ∈ G` to `g a` almost surely.
  The right side needs a measurable diagonal (`MeasurableEq`), which countable types have under
  `⊤`. Regression tests show that the conclusion can fail without it or without finite mass.
  `relWP_of_joint` takes a computation of pairs whose marginal laws are those of `mx` and `my`.
  If its pairs satisfy `R` almost surely, then `RelWP mx my R`.

  To couple two binds, use `relWP_bind` with a measurable family of conditional couplings. If
  you have chosen the initial coupling, `relWP_bind_of_aemeasurable` allows the family to be
  almost everywhere measurable under its joint measure. Both rules require measurable continuation laws on each
  side and a measurable final relation.

  Couplings bound events. Take measurable sets `s` and `u` on the left and `t` on the right.
  If every related pair `(a, b)` with `a ∈ s` has `b ∈ t` or `a ∈ u`, then
  `CouplingPost.apply_le_add` gives `μ s ≤ ν t + μ u`. If every related pair with `b ∈ t` has
  `a ∈ s` or `a ∈ u`, then `CouplingPost.apply_right_le_add` gives `ν t ≤ μ s + μ u`. In both
  bounds the error term `u` is on the left. For related computations, `RelWP.prEvent_le_add` and
  `RelWP.prEvent_right_le_add` state the two bounds with `prEvent`. Consider a predicate `p` on the left that defines a
  measurable set. A measure is coupled with a Dirac measure under `p` exactly when it has mass
  one and satisfies `p` almost everywhere (`couplingPost_dirac_right_iff`).
- **Countable support and the coupling algebra**
  ([`Monad/Measure/Countable`](../../PolyFun/Control/Monad/Measure/Countable.lean),
  [`Monad/Measure/Relational/Algebra`](../../PolyFun/Control/Monad/Measure/Relational/Algebra.lean)).
  `CountableEvalDist m` says that in spaces with measurable singletons, each computation's law
  concentrates on a countable set. The set may depend on the computation. `Id`, `Option`,
  `Except ε`, and free programs over countable discrete answers have this property.

  When both monads have lawful, countably concentrated semantics, use
  `relWP_bind_of_countableEvalDist` with discrete intermediate spaces and measurable singletons
  in the final spaces. It suffices to couple the intermediate results so that their continuations
  satisfy the desired relation almost everywhere. The rule chooses the conditional couplings.
  To use the generic relational triple rules, install `ExpectationWP.couplingAlgebra m₁ m₂`
  as a local instance. It chooses discrete spaces for all outputs in `Type`. In discrete spaces,
  `evalDistEq_iff_relWP_eq` identifies equality in distribution with an equality coupling using
  just the left monad’s countable concentration.
- **Stateful handlers up to a bad event**
  ([`Handler/Stateful/Relational`](../../PolyFun/PFunctor/Handler/Stateful/Relational.lean),
  [`Handler/Stateful/Relational/Measure`](../../PolyFun/PFunctor/Handler/Stateful/Relational/Measure.lean)).
  Two stateful handlers answer the same interface with different state types, related by `R`, and
  `bad` is a predicate on the left state. In the coupling algebra,
  `Handler.Stateful.relWP_run_until_bad_of_lossless` couples the runs of every program that start
  from related states or from a bad left state. Under this coupling, the left run ends in a bad
  state or both return the same value in related states. The lemma needs the per-query coupling
  only from related states whose left state is not bad. It also needs three per-query hypotheses.
  From a bad state, the left handler never fails (`prFail` zero) and stays in bad states almost
  surely. The right handler never fails from any state. The
  regression tests show that the coupling can fail without the two failure hypotheses. Under
  `LosslessEvalDistSemantics` both failure hypotheses hold automatically
  (`relWP_run_until_bad_of_losslessEvalDistSemantics`).

  Let `E` be any event of the returned value. `prEvent_run_le_add_prEvent_bad` bounds the
  probability of `E` for the left run by a sum. The sum adds the probability of `E` for the right
  run and the probability that the left run ends in a bad state.
  `prEvent_run_right_le_add_prEvent_bad` is the mirror form.
- **Correspondences**
  ([`Semantics/Measure`](../../PolyFun/Control/Semantics/Measure.lean)).
  A correspondence `f : Control.Semantics.Correspondence input output` agrees with its native
  implementation on every encoded input. Pushing a measure on native inputs forward along the
  encoded meaning `f.meaning ∘ input` therefore gives the encoding of the implementation's
  pushforward (`Correspondence.map_meaning`). A `CorrespondsOn` fact on an admissible set gives the
  same equation when almost every input is admissible (`CorrespondsOn.map_meaning_ae`). For a
  computation `mx`, the meaning's pushforward of its output measure is the encoding of the output
  measure of `f.implementation <$> mx` (`Correspondence.evalDist_map_meaning`,
  `CorrespondsOn.evalDist_map_meaning_ae`). The statements need measurability of the output
  encoding and of the implementation only. A decoded correspondence, whose output encoding is
  `DomainResult.valueEmbedding`, pushes a measure on native inputs to a measure whose values are
  the implementation's pushforward and whose failure mass is zero
  (`Correspondence.success_map_meaning`, `Correspondence.failureMass_map_meaning`, and the
  correspondence forms `CorrespondsOn.success_map_meaning_ae` and
  `CorrespondsOn.failureMass_map_meaning_ae`). These forms need the implementation to be
  measurable only almost everywhere. The `ScopedDomains` tutorial's decoded `addTwo`, `pred` and
  recursive `double` are their consumers in `PolyFunTest/Probability/ScopedDomains.lean`.

The measure modules keep the names and namespaces of the declarations they took over from VCVio,
so VCVio can import them without renaming. The coupling predicates and the expectation algebra
`ExpectationWP.algebra` therefore live in VCVio's `ExpectationWP` namespace, apart from the
abstract `MAlgRelOrdered.RelWP`.

## Relation to VCVio and to interaction cost

VCVio specializes these interpretations to oracle computations. Its `OracleComp` programs are
PolyFun free programs, and its measure semantics is an `EvalDistSemantics` instance. VCVio
supplies the notation for the declarations defined here: `𝒟[…]` for `evalDist`, `Pr{…}[…]` for
`prEvent` and `=ᵈ` for `EvalDistEq`. Its canonical samplers `$ᵗ α` (`SampleableType`) stay in
VCVio. The law of a sampler is the field of `EvalDist.IsUniform` for its program, so the
uniform-draw laws here apply to it. `Pr{let x ← mx}[p x]` elaborates to `prEvent (p <$> mx)`,
the form in which the measure modules state the event laws. That notation takes the functor of the
map from the monad. Over `OptionT m` and an `AlternativeMonad`, `p <$> mx` finds its functor through
`Alternative` instead. The event laws over these monads therefore write the map as `p <$>ₘ mx`, a
scoped notation for the map through the monad's functor (`open scoped EvalDistSemantics`). The
[`EventForms`](../../PolyFunTest/Probability/EventForms.lean) tests check that these statements
map through the monad's functor up to syntactic equality.

The interaction-cost modules are probability-free. An expected cost is a measure-valued reading
of the same programs, so it belongs in a measure companion. It is the fold of
`OpSpec.expectedCharge`, so the comparison and transfer principles of the core readings
(`wpFold_le_wpFold_of_le`, `wpFold_liftM_le`) apply to it unchanged.
