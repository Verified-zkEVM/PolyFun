# Program-Logic Core

PolyFun's program-logic layer extends core's lattice-generic weakest-precondition framework
`Std.WP` and its tactic `vcgen`. It adds exactness of interpretations (`ExactWPMonad`), with the
equational `simp` set that exactness licenses on core's `wp`, ordered monad algebras as a
presentation of exact interpretations, exact support, and a relational layer, which core does not
have. The layer is parameterized by the effects and by an ordered algebra of results.

An *interpretation* of a monad is a core `WPMonad` structure on it, and a *reading* is a named
interpretation. The *demonic* reading (`MonadAttach.toWPMonadDemonic`) asks the postcondition of
every possible output, and the *angelic* reading (`MonadAttach.toWPMonadAngelic`) asks it of some
possible output. Together they are the *support readings*. The *dual* reading of an exact
interpretation (`ExactWPMonad.dual`) states upper bounds. An *expectation* reading takes
postconditions valued in `ℝ≥0∞` and gives their expected values. A measure interpretation of a
program, such as those in PolyFun's measure companions, determines one. On free programs, the
expectation reading and its dual under the answer measures of `PFunctor.AnswerMeasure` are scoped
instances (see [Expectation readings of free programs](#expectation-readings-of-free-programs)).
[Names in VCVio](#names-in-vcvio) lists VCVio's names for these readings.

For a small application-facing entry point, read
[UpdatePolicies](../../Examples/Tutorials/UpdatePolicies.lean). A finite proposed update shows
all-response validation, an explicit permitted-answer policy, exact reachability, and one
noncompliant handler. An empty policy illustrates why partial correctness alone is not progress.
The tutorial consumes the public `OpSpec` and `FreeM.wpFold` APIs, without core's `WPMonad` or
`vcgen`. [LazyRandomOracle](../../Examples/Tutorials/LazyRandomOracle.lean) computes expectations
through a stateful handler whose answers depend on its cache, under the expectation reading (see
[Expectations through stateful handlers](#expectations-through-stateful-handlers)).

## Layers

| Module | Content |
|---|---|
| `PolyFun/Control/Monad/Algebra.lean` | `MonadAlgebra`/`LawfulMonadAlgebra` (Eilenberg–Moore structure maps); `MAlgOrdered m l`: ordered monad algebras over a complete lattice, a structure map `μ` fixing `pure` and monotone under `bind` — the presentation of an exact interpretation that `MAlgOrdered.toWPMonad` installs |
| `PolyFun/Control/Monad/Algebra/Restrict.lean` | `MAlgOrdered.restrictIic`: an algebra that respects a bound `c` restricted to the lower set `Set.Iic c` (Mathlib's complete lattice on it), with `wp_restrictIic_val` and `restrictIic_triple_iff` on core's `wp`/`Triple` — the shape of a probabilistic carrier `[0, 1] ⊆ ℝ≥0∞` |
| `PolyFun/Control/Monad/Algebra/Relational.lean` | `MAlgRelOrdered m₁ m₂ l`: relational `rwp`/`RelWP`/`Triple`, asynchronous one-sided bind rules, structural pure rules, explicit named `StateT`/`ReaderT` side lifts, the honest `rwpExc`, and the `StrictBind` / `Anchored` subclasses (Maillard et al. POPL 2020 shapes; `Anchored` ties `rwp` to core's `wp` of each side at `pure`) |
| `PolyFun/Control/Monad/Algebra/Relational/Support.lean` | Named demonic and angelic exact-support relational algebras; support characterizations; matching `StrictBind` witnesses and `Anchored` witnesses over `toWPMonadDemonic`/`toWPMonadAngelic` |
| `PolyFun/Control/Monad/Support.lean` | `ExactMonadAttach m`: additional pure/bind composition laws for `MonadAttach.CanReturn`; `MonadAttach.support`; the `AllOutputs`/`SomeOutput`/`NoOutput` judgments and scoped `⊨ₐ`/`⊨ₛ`/`⊭` notation with their `pure`/`bind` laws |
| `PolyFun/Control/Monad/Support/Instances.lean` | Concrete support for base monads and transformers, the support lift into `SetM`, and transport of judgments along lawful lifts |
| `PolyFun/Control/Monad/Support/Indexed.lean` | Per-run support of `StateT`/`ReaderT` (`supportFrom`, `supportAt`) with exact laws and the indexed judgments `⊨ₐ[s]`/`⊨ₛ[s]`/`⊭[s]` |
| `PolyFun/Control/Monad/Support/Structural.lean` | Branch rules for conditionals and option and sum eliminators, and exact support rules for mapping and applicative sequencing |
| `PolyFun/Control/Monad/Support/Loops.lean` | Invariant rules for `forIn'`/`forIn`/`foldlM`/`forM` over lists and `PureForIn` containers, for `AllOutputs` (from core's `Spec.*` and `Spec.forM_list` under the demonic reading) and `SomeOutput` (angelic) |
| `PolyFun/Control/Monad/Support/Charged.lean` | `MonadAttach.chargedFoldlM`: a `List.foldlM` that also accumulates a state-dependent charge per event; induction over its possible results (`chargedFoldlM_induction`) and the potential method (`chargedFoldlM_le`), with a matching lower bound and constant-charge count |
| `PolyFun/PFunctor/Free/Support.lean` | `MonadAttach`/`ExactMonadAttach` for `FreeM P` with the inductive return predicate `FreeM.CanReturn` and a computable, axiom-free `attach`; structural equations as theorems, so neither the kernel nor the elaborator evaluates a program to compare memberships in its support; coherence with `Free/Path.lean` (`support_eq_range_output`) and with the powerset fold (`support_eq_liftM_univ`); every path is a possible output of `withPath` (`support_withPath`) |
| `PolyFun/ITree/Support.lean` | `ITree.CanReturn` (a finite run returns the value) with its equations for `pure`, silent steps, queries, `bind` and `diverge`; `ITree.attach` by corecursion; `MonadAttach` and `ExactMonadAttach` for `ITree F` |
| `PolyFun/PFunctor/Free/WP.lean` | `OpSpec P l` per-operation specs; syntactic `FreeM.wpFold` (with `demonic`/`angelic`), which is CSLib's `FreeM.foldFreeM` (`wpFold_eq_foldFreeM`); comparison of specs (`wpFold_le_wpFold_of_le`); comparison of postconditions at the possible outputs only (`wpFold_congr_of_forall_mem_support`, and `wpFold_mono_of_forall_mem_support` for a monotone spec); fusion along a map between carriers (`wpFold_fusion`, `apply_wpFold_le_wpFold`, `wpFold_le_apply_wpFold`); the product spec `OpSpec.prod` and its fold (`wpFold_prod`); laws of the fold from laws of one call, by fusion: constants (`wpFold_const`, `wpFold_const_le`, `wpFold_const_add`), additivity (`wpFold_add`, `le_wpFold_add`, `wpFold_add_le`) and homogeneity (`wpFold_smul`); folding after substitution (`OpSpec.pullback`, `wpFold_liftM`, `OpSpec.pullback_pullback`); `OpSpec.toMAlgOrdered` (`toMAlgOrdered_μ_bind_pure`); the carrier lifted along `ULift` (`OpSpec.ulift`, `wpFold_ulift`); coherence of the demonic/angelic folds with the support judgments; the answer relation of a sum that allows every answer of the right summand (`PFunctor.allowsLeft`, `FreeM.wpFold_demonicUnder_allowsLeft`, `FreeM.reachableUnder_allowsLeft`) |
| `PolyFun/PFunctor/Free/Parallel/WP.lean` | `OpSpec.parallel Φ Ψ J` specifies left, right and joint calls of `FreeM.parallel oa ob` over `P ∥ Q`. Each marginal law (`FreeM.wpFold_parallel_fst`, `FreeM.wpFold_parallel_snd`) needs the matching marginal of `J` and preservation of constants by the other side. For countable discrete answers with probability measures, `PolyFun/PFunctor/Free/Measure/Parallel.lean` lifts joint answer couplings to a coupling of the output laws (`FreeM.isCoupling_measureFold_parallel`). For a measurable reward, the resulting fold gives a lower bound on `ExpectationWP.eRelWP` (`FreeM.wpFold_parallel_le_eRelWP`). The tests show that the inequality can be strict |
| `PolyFun/PFunctor/Free/WP/Selected.lean` | The game reading of a display, `Display.toOpSpec`: some configuration all of whose marked directions continue. Its fold holds exactly when a selected tree exists whose leaves satisfy the postcondition (`wpFold_toOpSpec_iff`, `wpFold_toOpSpec_iff_exists_forall_leaf`). A call holds exactly when the directions that continue contain a marked set (`toOpSpec_apply_iff`). `OpSpec.angelic`, `OpSpec.demonic` and their restricted forms are the displays with one mark and with every direction marked (`toOpSpec_single`, `toOpSpec_all`, `toOpSpec_ofMarks_subtype`, `toOpSpec_ofMarks_punit`) |
| `PolyFun/PFunctor/Free/WP/Context.lean` | The fold through a one-hole context: `Context.wpFold`, the value at the root as a function of the value at the hole, for every spec. The fold of a plugged program is the reading of the context at the fold of the program at the hole (`wpFold_plug`), and the fold of a program splits at any cursor (`Cursor.Spine.wpFold_toContext`). The reading composes along appended contexts (`Context.wpFold_append`) and is monotone under a monotone spec (`Context.wpFold_mono`). `Context.withHole` is the context as a program with `none` at the hole (`Context.plug_eq_withHole_bind`, `Context.wpFold_eq_wpFold_withHole`) |
| `PolyFun/PFunctor/Free/WP/Upstream.lean` | `OpSpec.toWPMonad` (the syntactic fold as a core `WPMonad`, built with `WP.ofApply` as `OpSpec.toWP`, and the interpretation of `OpSpec.toMAlgOrdered` by `toWPMonad_toMAlgOrdered`) and its upper-bound reading `OpSpec.toUpperWPMonad` over the order duals, `FreeM.wpMonadOfHandler` (transport along `liftMHom`), all exact when their source is; `FreeM.exactWPMonad_iff_trans_eq_liftM`, the universal property: an interpretation is exact exactly when it is `liftM` of the transformers of its single calls; the same classification by specs: the fold of an interpretation's own spec `OpSpec.ofHandler (Handler.id P)` is a lower bound for it (`FreeM.wpFold_ofHandler_id_le_wp`), with equality exactly when it is exact (`FreeM.exactWPMonad_iff_wp_eq_wpFold_ofHandler_id`), so the exact interpretations are the folds of specs, each of exactly one, which is monotone (`FreeM.exactWPMonad_iff_existsUnique_wpFold`, `OpSpec.eq_ofHandler_id_of_wp_eq_wpFold`, `OpSpec.monotone_of_wp_eq_wpFold`, `OpSpec.ofHandler_id_toWPMonad`); `wpFold_le_wp_liftM`, soundness of op-specs against any core `WPMonad`, and `wpFold_eq_wp_liftM` over an exact one; the spec of a handler under the interpretation of its target (`OpSpec.ofHandler`, monotone by `ofHandler_mono`), whose fold is a lower bound (`wpFold_ofHandler_le_wp_liftM`) and is exact over an exact target (`wpFold_ofHandler_eq_wp_liftM`), and the exact theorem for runs through a handler into `StateT σ m` (`wp_run_liftM_eq_wpFold`); `allOutputs_liftM_of_wpFold` / `allOutputs_liftM_of_allOutputs` for the support of the interpreted program |
| `PolyFun/PFunctor/Free/WP/Charge.lean` | The `ℕ∞` charge fold (`OpSpec.charge` and `handlerCost` live in `Free/Cost/Value.lean`): budgets as charge bounds (`isRollBound_iff_wpFold_charge`), simulation overhead (`wpFold_charge_liftM_le`); ranked simulation triples over any roll budget or charge bound (`triple_liftM_of_isRollBound`, `triple_liftM_of_isChargeBound`, with `triple_liftM_ranked` and `triple_liftM_ranked_total` for natural-number budgets) and the invariant rule `triple_liftM_invariant` |
| `PolyFun/PFunctor/Free/WP/Stopping.lean` | The fold at a stopping rule, for every spec: the fold of a program is the fold to the stopping point of the fold of what is left (`wpFold_takeUntil_residual`), and the fold over the paths splits at the cut (`wpFold_withPath_cut`). `wpFold_takeUntil_mono` compares two postconditions that are ordered at the cursors where the rule holds or the program has finished. `wpFold_forkUntil` and `wpFold_forkBy` are the folds of the two fork programs. `mem_support_takeUntil_iff` gives the cursors at which a run to a rule can end, and `some_mem_support_forkBy_iff` the possible outputs of `forkBy`. |
| `PolyFun/PFunctor/Free/WP/Budget.lean` | Charge bounds for `vcgen`: the budget reading `budgetWPMonad` with `isChargeBound_iff_triple` and the call rule `Spec.lift_budget`; instrumented calls as state updates (`Handler.withCharge_eq_modify`) and the completed-path reading of their triples (`Handler.triple_liftM_id_withCharge_iff`) |
| `PolyFun/PFunctor/Free/WP/StatefulFrame.lean` | Frame rules for `Handler.Stateful.sum`: `triple_sum_inl_frame` / `triple_sum_inr_frame` (a triple under one summand extends to the sum with a predicate on the other state component conjoined), the transport lemma `wp_run_frame_of_apply_map_eq`, and core `Std.WP.WP.Frames` laws `frames_sum_inl` / `frames_sum_inr` through the operators `frameFst` / `frameSnd` |
| `PolyFun/PFunctor/Handler/Stateful/Relational.lean` | Relational lifts of two stateful handlers with different state types, up to a bad event of the left state, in any `MAlgRelOrdered m₁ m₂ Prop`. `Handler.Stateful.relWP_run_until_bad` needs the per-query judgment only from related states whose left state is not bad. It takes the obligation after the bad step as the hypothesis `afterBad`. `relWP_run_pure_unit_of_absorbing`, `relWP_pure_unit_run` and `relWP_run_run_of_bad` derive `afterBad` from left absorption in bad states and right mass from every state. `relWP_run` is the plain lift (`bad` false). `relWP_run_until_bad_of_isRollBound` is the budgeted form: its state relation depends on a roll budget, it covers programs within that budget (`FreeM.IsRollBound`), and it needs `afterBad` only for programs within budget. `relWP_run_until_bad` is its case with a budget that admits every request. The coupling reading is in `PolyFun/PFunctor/Handler/Stateful/Relational/Measure.lean` (see [probability](probability.md)) |
| `PolyFun/PFunctor/Handler/Stateful/Relational/Context.lean` | Relational lifts past a shared part of two programs, in any `MAlgRelOrdered m₁ m₂ Prop`, from the per-query hypothesis of `relWP_run`. `Handler.Stateful.relWP_run_bind_congr` relates `p >>= f₁` and `p >>= f₂` from related continuations, under any postcondition. `relWP_run_plug` relates `ctx.plug r₁` and `ctx.plug r₂` for a one-hole context `ctx` from related holes. The coupling reading is `Handler.Stateful.prEvent_run_bind_le_add_prEvent_bad` in `Stateful/Relational/Measure.lean`, with `prEvent_run_bind_le_add_prEvent_bad_self` for one handler on both sides. Each has a form that bounds the right run, with `right` in its name |
| `PolyFun/ITree/WP/Basic.lean` | `OpSpec` readings on interaction trees: `ITree.wpTotal` (least fixed point, total correctness; silent divergence reads `⊥`) and `ITree.wpPartial` (greatest fixed point, partial correctness; divergence reads `⊤`), with their one-step equations, induction and coinduction, the sandwich `wpTotal_le_le_wpPartial` (every solution of the equations lies between them), and bounds along `corec` |
| `PolyFun/ITree/WP/Bind.lean` | Exact `bind` laws for both readings, `map`, loop rules for `ITree.iter` (a partial-correctness invariant rule, a total upper bound, a total variant rule), relabelling along a lens (`wpTotal_mapSpec`), and soundness of `ITree.simulate` for per-operation specs |
| `PolyFun/ITree/WP/Bisim.lean` | Both readings are invariant under `TauSteps` and weak bisimulation, in a relational form for trees with different return types |
| `PolyFun/ITree/WP/Support.lean` | Demonic partial correctness is `AllOutputs` (`wpPartial_demonic_iff_allOutputs`), and angelic total correctness is `SomeOutput` (`wpTotal_angelic_iff_someOutput`) |
| `PolyFun/ITree/WP/Models.lean` | One spec across models: on a finite program both readings are `FreeM.wpFold` (`wpTotal_toITree`, `wpPartial_toITree`); a continuous algebra's `ITree.denote` is its total reading (`denote_eq_wpTotal`, via `ContinuousAlgebra.toOpSpec`), and so is a resumption's denotation; a spec lifted along `ULift` reads as the lifted reading (`wpTotal_ulift`, `wpPartial_ulift`) |
| `PolyFun/ITree/WP/Upstream.lean` | The readings as exact core interpretations, `ITree.wpMonadTotal`/`wpMonadPartial` (through `MAlgOrdered`), with `_wp` value lemmas; the demonic support reading is the partial demonic interpretation and the angelic one the total angelic interpretation |
| `PolyFun/ITree/Do.lean` | Productive `while` for interaction trees: `forInLoop`, the scoped `ForIn` instance, and `forInLoop_weakBisim_of_invariant` — an invariant-scoped `WeakBisim` congruence because `iter` is lawful only up to weak bisimulation |
| `PolyFun/PFunctor/Free/Do.lean` | `vcgen` for free programs: scoped demonic and angelic `WPMonad` instances (`open scoped PFunctor.FreeM.DemonicWP` / `AngelicWP`, each `instWPMonad`), whose `Prop`-valued facts are the global instances of the support readings, the value lemmas `DemonicWP.wp_eq_allOutputs` and `AngelicWP.wp_eq_someOutput`, and the `@[spec]` lemmas that let `vcgen` decompose free programs with uninterpreted operations: `Spec.lift` and `Spec.liftBind` in the scope `DemonicWP`, `Spec.lift_angelic` in the scope `AngelicWP`, and the global `Spec.bind`, `Spec.lift_ofHandler`, `Spec.lift_lower` / `Spec.liftBind_lower` for the reading of any spec (registered at low priority, below rules for particular specs), and `Spec.lift_upper` / `Spec.liftBind_upper` for its upper-bound reading |
| `PolyFun/PFunctor/Free/Measure/WP.lean` | The measure companion of the free-program readings: the expectation reading `expectationWPMonad ν` (the fold of `OpSpec.lintegral ν`) and its dual `upperExpectationWPMonad ν`, both exact; the scoped readings under `PFunctor.AnswerMeasure` (`open scoped PFunctor.FreeM.Expectation` / `UpperExpectation`) with `wp_lift`, `wp_liftBind`, `wp_eq_wpFold` and `triple_iff`; their relation to `evalDist`; the pointwise rules `Spec.lift_expectation_iInf` / `Spec.liftBind_expectation_iInf`, registered in the scope `PFunctor.FreeM.Expectation.Pointwise` (see [Expectation readings of free programs](#expectation-readings-of-free-programs)) |
| `PolyFun/Control/Monad/ExactWP.lean` | `ExactWPMonad m Pred EPred`, the mixin that makes a core `WPMonad` exact, with its dual reading `ExactWPMonad.dual`, the equational `simp` set on core's `wp` (`wp_pure` to `wp_seqRight`, with the control-flow equations `Std.WP.wp_ite`, `wp_dite`, `wp_option_elim`, and `wp_sum_elim`, which hold for every `WP` interpretation), and the exactness instances for core's interpretations and transformer lifts (see [Exact interpretations](#exact-interpretations)) |
| `PolyFun/Control/Monad/WPInstance.lean` | `WP.ofApply`, the interpretation whose weakest precondition is a given monotone function, with its value lemma `WP.ofApply_wp` and `WP.ofApply_congr`; `WPMonad.ext`, equality of interpretations at every result type; core's soundness laws as the lemmas `WPMonad.le_wp_pure`, `WPMonad.wp_wp_le_wp_bind`, and `WPMonad.wp_le_wp_map`; and core's judgments at an interpretation given explicitly, for proofs about a construction that is not an instance: `WP.triple_iff` and `WP.triple_of_le_wp` for `Triple`, `WP.wpConjunctive_iff` for `WPConjunctive`, and `WPMonad.lawfulWPMonadAttach_iff` for `LawfulWPMonadAttach`, each stated through `inst.wp` (upstream candidates for core) |
| `PolyFun/Control/Monad/Algebra/WP.lean` | `MAlgOrdered.toWP` / `toWPMonad`: an ordered monad algebra as the core `Std.WP.WPMonad m l EStack⟨⟩` with `wp x post = μ (x >>= fun a => pure (post a))` (through the `ToCslib.Order.LeanOrder` bridge), exact (`instExactWPMonadToWPMonad`, from the equations `toWP_wp_pure` and `toWP_wp_bind`), the value lemmas `toWP_wp` and `toWPMonad_wp` (not `@[simp]`), `toWP_triple_iff`, and conjunctivity from meet preservation (`wpConjunctive_toWP`) |
| `ToCslib/Order/LeanOrder.lean` | Low-priority instances bridge Mathlib's partial orders and complete lattices to core's `Lean.Order`. Core's order reverses on `OrderDual`. On a bridged complete lattice, `simp` uses `LeanOrder.top_eq_top`, `bot_eq_bot`, `meet_eq_inf`, `join_eq_sup`, `iInf_eq_iInf`, and `iSup_eq_iSup`. See [Normalizing verification conditions](#normalizing-verification-conditions) for implication and embedded propositions. |
| `PolyFun/Control/Monad/Support/WP.lean` | `MonadAttach.toWPDemonic` / `toWPAngelic`: the always and sometimes judgments as core `WP` transformers from attachment alone; `toWPMonadDemonic` / `toWPMonadAngelic`: the demonic and angelic readings as `WPMonad m Prop EStack⟨⟩`, with value lemmas `toWPMonadDemonic_wp` and `toWPMonadAngelic_wp` (not `@[simp]`) and, over an `ExactMonadAttach`, the equations `toWPMonadDemonic_wp_pure` / `_wp_bind` and `toWPMonadAngelic_wp_pure` / `_wp_bind`; as global instances keyed on the readings, conjunctivity of the demonic reading (`instWPConjunctiveToWPMonadDemonic`), its soundness in the sense of core's `Std.WP.LawfulWPMonadAttach` (`instLawfulWPMonadAttachToWPMonadDemonic`), and exactness of both readings over an `ExactMonadAttach`; `support_subset_of_wp` / `allOutputs_of_wp` |
| `PolyFun/Control/Monad/Hom/WP.lean` | `MonadHom.transportWPOf` / `transportWPMonadOf` (along cslib's `IsMonadHom`) and the bundled `transportWP` / `transportWPMonad`: pulling a core `WPMonad` back along a monad morphism, preserving exactness, with value lemmas `transportWPOf_wp` and `transportWP_wp` (not `@[simp]`) |
| `PolyFun/Control/Monad/WriterT/WP.lean` | `WriterT.wpMonadOf`, the interpretation of `WriterT` with explicit empty and append operations on the log-indexed carrier `ω → Pred`, its multiplicative specialization, scoped under `WriterT.MonoidWP`, and its append-based specialization over core's `Std.Associative (· ++ ·)` and `Std.LawfulIdentity (· ++ ·) ∅`, scoped under `WriterT.AppendWP` with the writer's lawfulness (`WriterT.lawfulMonad_monad`); the equations `WriterT.wp_apply_eq`, `wp_mk_apply_eq`, and `wp_run_eq` and their `WriterT.AppendWP` counterparts; the `tell` and `monadLift` entailments behind the `@[spec]` rules; and exactness over an exact base, a global instance keyed on `WriterT.wpMonadOf` that holds under both scopes (`WriterT.instExactWPMonadWpMonadOf`); the `@[spec]` rules `Spec.tell_WriterT`, `Spec.monadLift_WriterT`, `Spec.mk_WriterT`, and `Spec.run_WriterT`, registered in the scope `WriterT.MonoidWP`, and their `_append` forms, registered in the scope `WriterT.AppendWP` |
| `PolyFun/Control/Monad/Hom/Loops.lean` | A monad morphism between lawful monads commutes with `forIn'`/`forIn`/`forM`/`foldlM`/`mapM` and with `forIn` over `PureForIn` containers (`@[simp, grind =]`), through `MonadHom.isMonadHom` and cslib's `IsMonadHom.map_list*` |
| `PolyFun/Control/Do/Spec.lean` | The `@[spec]` rules listed below for core's monads and transformers: list loops, `try … catch`, sequencing, `OptionT`, and the transformers' constructors, lifts, and runners, each an upstream candidate for core |
| `PolyFun/Control/Do/MOfFn.lean` | `Fin.Spec.mOfFn`, the `@[spec]` rule for `Fin.mOfFn` (`ToCslib/Data/Fin/MOfFn.lean`), with an invariant `Fin.MOfFnInvariant` over the results collected so far, indexed by their number |
| `PolyFun/Control/Do/Normalization.lean` | The simp set `wp_norm` (declared in `PolyFun/Control/Do/Normalization/Attr.lean`), which rewrites the assertion vocabulary that `vcgen` leaves into that of the carrier; see [Normalizing verification conditions](#normalizing-verification-conditions) |

`PolyFun/Control/Do/Spec.lean` adds these rules to core's `@[spec]` catalogue, in core's
namespace `Std.WP`. Each holds for every interpretation it mentions, is registered globally, and is
a candidate for core's `Std.WP.Triple.SpecLemmas`:

- `Spec.forM_list`, for the one list loop that core does not specify, and `Spec.mapM_list`,
  with an invariant over the elements consumed, the elements remaining, and the outputs so far.
- The registration of core's `Spec.tryCatch_MonadExcept`, the rule for
  `MonadExcept.tryCatch`, which `try … catch` elaborates to. Core states this rule but does not
  tag it.
- `Spec.seqLeft` and `Spec.seqRight`, for `<*` and `*>`.
- `Spec.failure_OptionT`, `Spec.lift_OptionT`, and `Spec.guard_OptionT_cases` for every assertion
  carrier. A guard generates one verification condition under a proof of its predicate and one
  under a proof of its negation.
- `Spec.mk_StateT`, `Spec.lift_StateT`, `Spec.run'_StateT`, `Spec.mk_OptionT`,
  `Spec.mk_ExceptT`, and `Spec.lift_ExceptT`, for the transformers' constructors, lifts, and
  runners that programs write. `Spec.run_OptionT_some_none` and `Spec.run_ExceptT_ok_error` run
  an `OptionT` or `ExceptT` computation into any postcondition of the returned option or result,
  which they read at `some` and `none` or at `ok` and `error`, and they take precedence over core's
  `Spec.run_OptionT` and `Spec.run_ExceptT`.

The rules for Mathlib's `WriterT` are stated for one writer interpretation each, so they live beside
it in `PolyFun/Control/Monad/WriterT/WP.lean`: `Spec.tell_WriterT`, `Spec.monadLift_WriterT`,
`Spec.mk_WriterT`, and `Spec.run_WriterT` for a multiplicative log, in the scope
`WriterT.MonoidWP`, and `Spec.tell_WriterT_append`, `Spec.monadLift_WriterT_append`,
`Spec.mk_WriterT_append`, and `Spec.run_WriterT_append` for an append-based log, in the scope
`WriterT.AppendWP`. The rule `Fin.Spec.mOfFn` for `Fin.mOfFn`, which is staged for Mathlib, is in
`PolyFun/Control/Do/MOfFn.lean`, in the namespace of the function.

Worked examples:

- `PolyFunTest/Control/MonadAttach.lean`: the judgments, their notation, and the `Iff.rfl`
  transfer contract.
- `PolyFunTest/Control/{SupportStructural,SupportLoops,MonadHomLoops}.lean`: the `do`-fragment
  rules and the loop rules, each applied by one tactic or one lemma, with no triple.
- Under `vcgen`: `PolyFunTest/Do/FreeM.lean` and `PolyFunTest/Do/Loops.lean` (free programs with
  uninterpreted operations, loops, branching, and `StateT`), `PolyFunTest/Do/Transport.lean` (a
  handler-relative interpretation), `PolyFunTest/Do/{Algebra,Support,Except}.lean` (an ordered
  algebra, the demonic reading of `SetM` with `for` and `forM` loops, and `try … catch` on
  `ExceptT`, each installed through a scope of the shared fixtures
  `PolyFunTest/Do/Fixtures.lean`), `PolyFunTest/Do/{OptionT,Transformers}.lean` (the `OptionT`
  rules and the transformers' constructors, lifts, and runners), and
  `PolyFunTest/Do/Expectation.lean` (the expectation readings of free programs, where `vcgen` stops
  under them, and `StateT` stacks over free programs), and `PolyFunTest/Do/LazyRandomOracle.lean`
  (one query to a stateful handler, and its rule folded into the expectation of a run).

## Relation to core `MonadAttach`

Continuation congruence needs only `WeaklyLawfulMonadAttach`: use
`MonadAttach.bind_congr_of_canReturn` or
`MonadAttach.bind_congr_of_forall_mem_support` to compare continuations on possible
returns. Both follow from core's `attach_bind_val`, without exact composition.

For polynomial free programs, `FreeM.support_map` permits independent result
universes and `support_liftObj` uses the public object projection. Nonempty answer
types give `support_nonempty`; finite answer types give `support_finite`, even when
some answer types are empty. Neither theorem requires an enumeration.

The support layer is a three-way split:

- **Core owns the data and canonicity.** `MonadAttach.CanReturn x a` is "`a` is a
  possible output of `x`", `attach` decorates results with proofs of it, and
  `LawfulMonadAttach` pins it down as the strongest postcondition.
- **PolyFun supplies optional exact composition laws.** `ExactMonadAttach` adds
  pure and bind introduction to core's elimination rules. It carries proofs over
  the existing attachment data. Lawful attachment already determines the return
  predicate; exactness adds equations needed for existential composition and
  support-based monad algebras. The constant monad `fun _ => PUnit` has lawful
  empty support because it forgets all results, so pure introduction does not
  hold for every lawful monad.
- **Soundness is the bridge.** For an interpretation that satisfies core's
  soundness class `Std.WP.LawfulWPMonadAttach`, `support_subset_of_wp` and
  `allOutputs_of_wp` turn a weakest-precondition proof into a support fact.

The demonic reading needs only `LawfulMonadAttach`, even when the monad is a
state or reader transformer. Its `pure` and `bind` laws are inequalities, and
core's elimination lemmas for return values prove them directly. The angelic
reading, and exactness of either reading, need exact composition. The weakly
lawful and lawful attachment instances of `WriterT` need the corresponding core
law on the base monad, and neither needs exactness.

`PolyFunTest/Do/Support.lean` checks that lawful `CanReturn` agrees with core's
`Std.Do.Internal.MayReturn`, that `AllOutputs` agrees with
`Std.Do.Internal.Ensures`, and that two lawful attachment instances have
equivalent return predicates. These internal predicates stay out of the public
API: core's public soundness class `Std.WP.LawfulWPMonadAttach` uses `CanReturn`
directly ([Lean #14801](https://github.com/leanprover/lean4/pull/14801)).

Core supplies the `MonadAttach` instances for `Id`, `Option`, `Except`,
`OptionT`, `ExceptT`, `StateT`, and `ReaderT`. PolyFun adds the instances for
`SetM`, Mathlib's `WriterT`, and `FreeM P`. It also adds a single-universe alias
for core's `ExceptT` instance, which core declares at `max`-joined universes and
which instance search therefore cannot find in a universe-polymorphic context.

## Operation-indexed reachability

`FreeM.reachableUnder allows program` restricts each operation's typed responses
using `allows : (a : P.A) → P.B a → Prop`. It is the angelic `wpFold`, and
`mem_reachableUnder_iff_exists_path` characterizes its outputs by a root-to-leaf
path satisfying `Path.AllowedUnder`. The pure and node equations for that path
predicate are public, so consumers do not need `import all` to reason about it.
Use the compositional bind and lift equations for ordinary programs and the
explicit constructor equation `Path.allowedUnder_liftBind` for node paths.
`wpFold_bind'` supports sequencing across independent result universes.
The bind and map laws support independent result universes; use
`reachableUnder_bind'` for the universe-polymorphic `FreeM.bind`.

`FreeM.reachable` admits every typed response and equals `MonadAttach.support`.
A response policy can exclude structurally possible leaves. An operation with
no admitted answers has no reachable output: its demonic `LeavesSatisfyUnder`
judgment is vacuous, while the angelic judgment is false. These are partial
correctness statements, with no termination or progress guarantee.

A free handler satisfying the source response policy cannot add reachable leaf
results (`reachableUnder_liftM_subset`). It can discard source responses, so the
law is an inclusion, not equality. `reachable_liftM_subset` specializes to the
all-response policy. This generic semantics assumes neither probabilities nor
`ExactMonadAttach`.

`PolyFunTest/ModuleAPI/Reachability.lean` checks this API through ordinary imports,
including dependent responses, empty response sets, independent result universes,
and a handler that strictly reduces the reachable results.

## Always / never judgments

For `[MonadAttach m]` and `x : m α` (`open scoped MonadAttach`):

- `x ⊨ₐ p` (`AllOutputs p x`): every possible output satisfies `p` —
  definitionally `∀ a, CanReturn x a → p a`, and equally
  `∀ a ∈ support x, p a`: the two spellings are interchangeable by `Iff.rfl`
  (`allOutputs_iff_forall_canReturn`, `allOutputs_iff_forall_support`).
- `x ⊨ₛ p` (`SomeOutput p x`): some possible output satisfies `p`.
- `x ⊭ p` (`NoOutput p x`): no possible output satisfies `p`.

These stay `Iff.rfl`-convertible both to their bounded-quantifier spellings and
to `CanReturn` — a contract pinned by tests — so downstream support-based
statements transfer without rewriting. `toWPMonadDemonic_triple_iff` identifies
`x ⊨ₐ p` with core's triple under the demonic reading, and on `FreeM` the
judgments recurse structurally (`allOutputs_liftBind` and friends) and agree with
the demonic/angelic `wpFold` (`wpFold_demonic_iff_allOutputs`).

For `NoOutput` on an option or sum eliminator, use `simp [noOutput_iff_allOutputs_not]`
to apply the `AllOutputs` branch rule. The same rewrite works for applicative sequencing
when the monad has exact support. For example, `x <* y` can return a value of `x` only
if `y` can return something. If `y` has empty support, every `NoOutput` judgment on
`x <* y` holds.

For a stateful computation `x`, `StateT.supportFrom s x` contains the reachable pairs
`(a, s')` of return value and final state. A value `a` belongs to ordinary support exactly when such a pair
occurs from some initial state (`StateT.mem_support_iff_exists_supportFrom`). For a reader,
`ReaderT.supportAt r x` already contains values, so taking the union over environments gives
ordinary support (`ReaderT.mem_support_iff_exists_supportAt`).

Use the indexed supports to compose runs. With exact support in a lawful base monad,
`StateT.supportFrom_bind` starts each continuation in the state the prefix produced, and
`ReaderT.supportAt_bind` uses the same environment twice. Ordinary support forgets those
indices, so separate membership proofs can describe incompatible runs. This prevents a general
`ExactMonadAttach` instance for either transformer. For a free program whose answers are
restricted by a per-operation predicate, use `PFunctor.FreeM.reachableUnder`.

The unary support readings, the relational `Prop` algebras, and the relational transformer
lifts are explicit named definitions, not unrestricted global instances. This keeps
support partial correctness distinct from other interpretations of the same monad and prevents
inequivalent left/right transformer instance paths. The demonic relational algebra quantifies
over every pair in the two supports; the angelic algebra asks for one witnessing pair. Both
satisfy `StrictBind` and are `Anchored` to the corresponding unary support reading.
Install the intended definitions and witnesses locally at each verification boundary.

```lean
local instance : WPMonad m₁ Prop EStack⟨⟩ := MonadAttach.toWPMonadDemonic
local instance : WPMonad m₂ Prop EStack⟨⟩ := MonadAttach.toWPMonadDemonic
local instance : MAlgRelOrdered m₁ m₂ Prop :=
  MonadAttach.mAlgRelOrderedPropDemonic
local instance : StrictBind m₁ m₂ Prop := MonadAttach.strictBind_mAlgRelOrderedPropDemonic
local instance : Anchored m₁ m₂ Prop := MonadAttach.anchored_mAlgRelOrderedPropDemonic
```

Use the `Angelic` definitions with the same pattern when existential support is
the intended observation. PolyFun's measure companions supply a coupling algebra,
`ExpectationWP.couplingAlgebra`, as another named definition to install the same way; see
[probability](probability.md). The two-sided relational lift for `ReaderT` takes an environment
for each computation, just as `supportAt` takes the environment for one run.

## Support: which interface is canonical

Use `MonadAttach` to state reachability. Core supplies its lawfulness hierarchy and
transformer instances. For an API that expects a lift into Mathlib's powerset monad,
`letI := MonadAttach.toMonadLiftT m` makes `liftM x : SetM α` compute `support x`.
Over a lawful monad with exact support, `MonadAttach.toLawfulMonadLiftT` supplies the
proof that this lift preserves `pure` and `bind`.

For an arbitrary lawful monad lift between monads with lawful attachment,
`MonadAttach.support_liftM_subset` gives inclusion in the source support. A proof that
every source output satisfies a predicate therefore applies to the lifted computation.
To transfer an existence claim in that direction, establish that the lift retains a
witness. For a free program the all-responses fold into `SetM` retains every output,
by `PFunctor.FreeM.support_eq_liftM_univ`.

## Transformer runs

Import `PolyFun.Control.Do.Run`. When the program in a weakest precondition is
`x.run s`, use `rw [StateT.wp_run_eq]` to expose the stateful program to `vcgen`.
The postcondition still sees the final state. Use `ReaderT.wp_run_eq` for a
read-only environment. The equations work with any interpretation of the run's type and
need no monad structure on the base.

`vcgen` has no rule for a run, because `x.run s` unfolds to the application `x s`, which it
cannot index. When a run is one step of a larger program, prove a triple about the run with
one of these equations and pass it to `vcgen`, as the
[examples](../../PolyFunTest/Do/Transformers.lean) do.

## Coverage of the `do` fragment

The table lists what `do`-notation elaborates to and where each construct has a rule. An entry
"free" means that core's `Spec.*` lemma applies through the `WPMonad` instances of the bridges,
with no PolyFun proof.

| Construct | core `wp` / `Triple` (`vcgen`) | `AllOutputs` / `SomeOutput` / `support` | exact core `wp` (`simp`) | `MonadHom` | `wpFold` |
|---|---|---|---|---|---|
| `pure`, `>>=`, `<$>`, `<*>` | free | `Support.lean`, `Support/Structural.lean` | `ExactWP.lean` | `Hom.lean` | `Free/WP.lean` |
| `FreeM.lift a`, `FreeM.liftBind a r`, `(FreeM.lift a).bind r` | `Spec.lift`/`Spec.liftBind`/`Spec.bind` (`Free/Do.lean`). Under the expectation readings, `Spec.lift_lower`/`Spec.liftBind_lower` and `Spec.lift_upper`/`Spec.liftBind_upper` state the integral against the answer measure, and `vcgen` stops at it ([expectation readings](#expectation-readings-of-free-programs)) | `Free/Support.lean` (`allOutputs_lift`, `allOutputs_bind`, `allOutputs_liftBind`) | via `OpSpec.toWPMonad`; `Expectation.wp_lift`/`wp_liftBind` and `UpperExpectation.wp_lift`/`wp_liftBind` (`Free/Measure/WP.lean`) | — | `wpFold_lift` / `wpFold_bind` / `wpFold_liftBind` |
| `<*`, `*>` | `Spec.seqLeft`/`Spec.seqRight` in `Do/Spec.lean` | `Support/Structural.lean` | `ExactWP.lean` (`wp_seqLeft`/`wp_seqRight`) | `Hom.lean` | `Free/WP.lean` |
| `if`, `if h :` | `vcgen` splits | `Support/Structural.lean` | `Std.WP.wp_ite`/`wp_dite`, for every interpretation | `mmap_ite`/`mmap_dite` | `wpFold_ite`/`wpFold_dite` |
| `match` on `Option`/`Sum`; `Option.elim`/`Sum.elim` | `vcgen` splits a `match`. For an eliminator, supply `Triple.option_elim`/`Triple.sum_elim` applied to the triples of the branches | `*_option_elim`/`*_sum_elim` | `Std.WP.wp_option_elim`/`wp_sum_elim`, for every interpretation | `mmap_option_elim`/`mmap_sum_elim` | `wpFold_option_elim`/`wpFold_sum_elim` |
| `for` over `List`/`Array`/ranges/`Option`/`Vector`/`ByteArray` | free (`Spec.forIn'_list`, `forIn_pure` + `PureForIn`) | `Support/Loops.lean`; in `Id`, `Support/IdLoops.lean` | via the instance | `Hom/Loops.lean` | via `OpSpec.toWPMonad` (`Free/WP/Upstream.lean`) |
| `forM`, `foldlM` | `Spec.foldlM_list` free, `Spec.forM_list` in `Do/Spec.lean` | `Support/Loops.lean` | via the instance | `Hom/Loops.lean` | — |
| `mapM` | `Spec.mapM_list` in `Do/Spec.lean`, with an invariant over the elements consumed, the elements remaining and the outputs so far | — | — | `Hom/Loops.lean` | — |
| `Fin.mOfFn` | `Fin.Spec.mOfFn` in `Do/MOfFn.lean`, with an invariant over the results collected so far | — | — | — | — |
| early `return`/`break`/`continue` | `Invariant.withEarlyReturnNewDo` (core) | via the instance; in `Id`, `Id.run_forIn_list_earlyReturn_of_inv` | — | — | — |
| `throw`/`tryCatch` on `ExceptT`/`OptionT` | core's lifted instances (`Spec.throw_MonadExcept`, `Spec.tryCatch_ExceptT`), plus `Spec.tryCatch_MonadExcept` registered in `Do/Spec.lean` for the `try … catch` elaboration | via the instance | core's lifts, exact over an exact base | `ExceptT.mapHom`/`OptionT.mapHom` | — |
| `get`/`set`/`read` | core's lifted instances | `Support/Indexed.lean` (`supportFrom`, `supportAt`) | core's lifts, exact over an exact base | `StateT.mapHom`/`ReaderT.mapHom` | — |
| `tell`/`WriterT.run` | `WriterT.MonoidWP.instWPMonad` or `WriterT.AppendWP.instWPMonad` (`WriterT/WP.lean`) with `Spec.tell_WriterT` / `monadLift_WriterT` / `mk_WriterT` / `run_WriterT` and their `_append` forms, registered in those scopes | `mem_support_writerT_iff`, with exact support over an exact base (`Support/Instances.lean`) | `WriterT.instExactWPMonadWpMonadOf` | `WriterT.mapHom` | — |
| `while`/`repeat` | `ITree` only (`ITree/Do.lean`); no rule on finite `FreeM`; core's `Spec.forIn_loop` in `Id` and other `MonadTail` monads | in `Id`, `Lean.Loop.idRun_forIn_of_measure` (`ToCslib/Control/Loop/While.lean`) | — | — | `ITree.wpTotal`/`wpPartial` loop rules (`ITree/WP/Bind.lean`) |

The table has no relational column: loop rules for `MAlgRelOrdered` would need an invariant
relating two programs, and PolyFun states none. The `OptionT` rules and the rules for the
transformers' constructors, lifts, and runners are listed under [Layers](#layers).

`try … catch` elaborates to `MonadExcept.tryCatch`. Core states its lifting rule as
`Spec.tryCatch_MonadExcept` but, unlike its twin `Spec.throw_MonadExcept`, does not tag it.
`Do/Spec.lean` registers it, and `PolyFunTest/Do/Except.lean` runs `vcgen` through a
`try … catch` on `ExceptT String SetM`.

`vcgen` splits a `match`, but it has no rule for `o.elim x f` or `s.elim f g` with an unknown
scrutinee, even when every branch has a triple. Give it `hx.option_elim hf`, where `hx` is a triple
for `x` and `hf a` is one for `f a`, or `Triple.sum_elim hf hg`. The precondition is the same
eliminator on the preconditions of the branches. Pass the rule applied to the triples: unapplied, it
can leave the precondition of a branch as an unassigned goal. In
[the context example](../../PolyFunTest/Do/FreeM.lean), `none` runs the program at the hole and
`some a` returns `a` immediately. The proof uses `FreeM.bind_eq_bind` to present the context's bind
to the standard bind rule before invoking `vcgen`.

### Opaque programs under the demonic reading

`vcgen` stops at a program whose implementation is unknown. Import `PolyFun.Control.Do.Support` and
pass `vcgen [MonadAttach.DemonicSpec.ofSupport x]` to continue past the program `x` by its support.
Select the demonic interpretation separately, with `open scoped PFunctor.FreeM.DemonicWP` for free
programs or `open scoped MonadAttach.DemonicWP` for any lawful monad with a support.

For `x >>= f`, the rule gives the continuation a value `a` and a hypothesis
`a ∈ MonadAttach.support x`. The rules `optionT` and `exceptT` split failures from successes and keep
the error value. The rules `stateT` and `readerT` give a hypothesis about `x.run s` at the current
state or environment. An opaque program under two or more transformers needs a specification of its
own.

Apply the rule to its program. It fits every program, so an unapplied rule also takes over the calls
that `vcgen` would unfold. For that reason none is registered. For a family of programs, pass
`fun n => ofSupport (x n)`. See the [examples](../../PolyFunTest/Do/DemonicSpec.lean).

## Normalizing verification conditions

`vcgen` leaves its verification conditions in the assertion vocabulary of core's `Std.WP`. That
vocabulary consists of the order `⊑`, core's lattice operations (`Lean.Order.meet`, `iInf`, …), and
the embedding `⌜p⌝`. It also has the postconditions `pushOption` and `pushExcept`, which the
`OptionT` and `ExceptT` interpretations push to the base monad, and `binderNameHint` markers around
continuations. The simp set `wp_norm` (`PolyFun/Control/Do/Normalization.lean`) rewrites them into
the vocabulary of the carrier. Run
`simp only [wp_norm]` on what `vcgen` leaves, and add the equations of the program's reading, such
as `ExactWPMonad.wp_bind` or a `_wp` value lemma.

The set contains these lemmas:

- `Lean.Order.rel_eq_le` rewrites core's order to Mathlib's `≤` on a bridged partial order.
  On a bridged complete lattice, `wp_norm` also rewrites bounds, meets, joins, indexed infima
  and indexed suprema. On a frame, such as a lattice of sets, `LeanOrder.himp_eq_himp` rewrites
  core's implication to `⇨`. For decidable `p`, `LeanOrder.ofProp_eq_ite` turns `⌜p⌝` into
  `if p then ⊤ else ⊥` on any bridged complete lattice.
- Core's lemmas for the carrier `Prop` (`Lean.Order.le_prop_eq_imp`, `ofProp_prop_eq`,
  `meet_prop_eq_and`, …). Core's lattice on `Prop` unifies with the bridge of Mathlib's, so they
  are registered at high priority, and the result is in `Prop`'s connectives.
- Core's pointwise lemmas for function carriers (`Lean.Order.meet_apply`, `top_apply`, …), such as
  the state-passing assertions of `StateT`.
- `Lean.Order.rel_orderDual` and Mathlib's `OrderDual.toDual_le_toDual`, `ofDual_toDual`, and
  `toDual_ofDual`, for the order duals of an upper-bound reading.
- Core's `pushOption` and `pushExcept` equations on constructors, and the unfolding of
  `binderNameHint`.

Each lemma is an unconditional equation whose right-hand side removes core vocabulary or moves it
to a smaller carrier, so rewriting with the set terminates. Most are also `simp` lemmas. The set
lets a proof normalize the residue without the whole `simp` set.
`PolyFunTest/Do/Normalization.lean` checks each group, and `PolyFunTest/Do/{Charge,FreeM}.lean`
apply the set to what `vcgen` leaves.

## Preparing goals and evaluating exact expectations

For an event bound, use `simp only [wp_goal]` to produce a triple before calling `vcgen`.
After generation, `simp only [wp_norm]` simplifies the assertion language.
For an equality of expectations, `simp only [wp_eval]` evaluates both sides using the
equations of an exact interpretation and ordinary control-flow equations.
Import `PolyFun.Control.Do.Normalization` for these sets and
`PolyFun.Control.Do.Expectation` for the [event rules](../../PolyFunTest/Do/Expectation.lean).

## Loops in `Id.run do` code

Executable code is often imperative: `Id.run do` blocks with `for` loops over `[a:b]` ranges,
lists, arrays and byte arrays, mutable arrays, cursors, and `return` inside the loop. Two routes
relate such code to a functional specification.

**Rewriting with the loop lemmas.** `ToCslib/Control/Loop/` stages them for cslib, and its
statements use core types only. `Basic.lean` turns a `[a:b]` loop into a loop over
`List.range' a (b - a)`, and a body that only yields into `List.foldl`. It also splits a pair state
into two folds and proves body congruence and concatenation. The `loop_norm` simp set performs
these rewrites. `Array.lean` identifies index-wise fills with `Array.ofFn` and push or append
builders with `List.flatMap`, and `While.lean` handles `while` loops with a decreasing measure.
`ToCslib/Data/{Array,ByteArray}.lean` add the missing reads after `set!` and `push`, and give
`ByteArray` its `Std.Internal.PureForIn` instance.

The invariant rules for loops that stop early or return early live in
`PolyFun/Control/Monad/Support/IdLoops.lean`. They specialize the support rules of `Support/Loops.lean`,
which are core's `Spec.forIn_list` and `Spec.forIn_pure` read through the demonic interpretation,
along `MonadAttach.Id.canReturn_iff`. `ToCslib` imports neither `Std.WP` nor PolyFun, so they cannot be
staged there. `Id.run_bind_forIn_of_pureForIn` and `Id.run_bind_forIn_earlyReturn_of_pureForIn`
conclude a postcondition of a loop followed by the rest of its block. A proof applies them to the
unfolded definition, so it never restates the elaborated loop body.

**Core's `vcgen`.** `Std.WP.Id.of_run_eq_wp` turns `Id.run prog = x` into a weakest precondition,
and `vcgen` with invariants produces the verification conditions.
`PolyFunTest/Do/LoopBridge.lean` proves three programs both ways: nested `[0:k]` and `[0:n]`
loops writing an array with a cursor, a decoder that returns `none` inside its loop, and a
`while` loop with a measure. At the pinned toolchain:

- legacy ranges go through `Spec.forIn_pure`. The conditions mention `ForIn.toList [a:b]`, which
  `simp` rewrites to `List.range'`, and a step at `pref ++ cur :: suff` needs
  `List.eq_add_mul_length_of_range'_eq_append_cons` to learn `cur = a + pref.length`;
- nested loops take one invariant each. The labelled form
  `invariants | inv1 => … | inv2 opref _ _ _ _ _ _ => …` binds the outer loop's prefix in the
  inner invariant, which the bulleted form cannot name;
- `return` inside a loop works with `Invariant.withEarlyReturnNewDo`, and `simp_all` reduces its
  lattice connectives to `∧`, `∨` and `∃`. An intrinsic `for … invariant` clause states nothing
  about the returned value, so the condition for a value returned early cannot be proved from it;
- a plain `while` loop takes a `WhileInvariant` (`inv1`) and a `Variant` (`inv2`), and the
  variant's universe must be given (`Variant.{0, 0, 0}`), or the declaration contains a universe
  metavariable. An intrinsic `decreasing` clause supplies the variant, and an intrinsic `invariant`
  clause supplies the invariant, whose `exit` binder says whether the loop has ended;
- `vcgen` unfolds `Array.getD` to its `dite` form in the conditions.

Use the lemmas when a loop is a fold, a fill or a builder, or when the specification is an
equation with a functional definition: `simp only [loop_norm]` and one lemma usually finish.
Use `vcgen` when the specification is a property that needs a real invariant, such as bounds or
a relation between the state and the consumed prefix. It handles nested loops and early return
without restating the body. For an early-return decoder on valid input, both routes work:
`Id.run_forIn_eq_foldl_of_pureForIn_of_inv` shows that the body only yields, and the loop is then
a fold.

## Interaction trees

A per-operation spec `Φ : OpSpec F l` is read on interaction trees as well as on free programs. An
interaction tree can run forever, so its reading is a fixed point of the one-step equations. A leaf
reads the postcondition, a silent step reads its continuation, and a query reads `Φ` of its
continuations.
- **Two fixed points.** `ITree.wpTotal` is the least: total correctness, where a silent loop reads
  `⊥`. `ITree.wpPartial` is the greatest: partial correctness, where it reads `⊤`.
- **The sandwich.** Every solution of the equations lies between the two, and that one statement
  places the other readings, such as the soundness of `ITree.simulate` for per-operation specs.
- **Support.** Interaction trees carry `MonadAttach`: a possible output is a value some finite run
  returns. Demonic partial correctness is the always judgment, and angelic total correctness is
  the sometimes judgment.
- **Across models.** On a finite program both readings are `FreeM.wpFold`, and a continuous
  algebra's `ITree.denote` is its total reading. As core interpretations they are
  `ITree.wpMonadTotal` and `ITree.wpMonadPartial`, exact, and like every reading here not global
  instances.
- **Monotonicity.** The definitions need no hypothesis on `Φ`; their equations, the `bind` laws and
  `wpTotal_le_wpPartial` need `Φ.Monotone`. `PolyFunTest/ITree/WPExamples.lean` shows a
  non-monotone spec whose total reading exceeds its partial one.

## Core program-logic rules

Four rules govern how PolyFun uses core's weakest-precondition framework. Together they keep every
reading replaceable: a downstream library chooses the interpretation of its monads, and importing
PolyFun does not choose it.

1. **No global interpretation instances.** No library declares a global instance of `WP`, `WPMonad`,
   `MAlgOrdered`, or `MAlgRelOrdered`. A global `WP` instance on `FreeM` would compete with
   downstream instances on its reducible unfoldings, such as VCVio's `OracleComp`. Every
   interpretation is a construction (`def`) or a `scoped` instance. The readings that users select
   by name are scoped instances: the free-monad readings under `PFunctor.FreeM.DemonicWP`,
   `AngelicWP`, `Expectation`, and `UpperExpectation`, and the writer readings under
   `WriterT.MonoidWP` and `WriterT.AppendWP`. The bridges of
   `PolyFun/Control/Monad/{Algebra,Support,Hom}/WP.lean`, `MAlgOrdered.restrictIic`, and
   `FreeM.wpMonadOfHandler` are installed `local` or `scoped` where they are intended. The global
   instances that the program-logic modules declare are `Prop`-valued facts about constructions:
   `ExactWPMonad`, `WPConjunctive`, and `LawfulWPMonadAttach` (see
   [Packaging a reading](#packaging-a-reading)).
2. **Imports.** Any module may import `Std.WP` and `Std.Tactic.Do`, except under `ToCslib/`. That
   library stages material for CSLib, which uses neither of core's frameworks, so it imports no
   module of `Std.WP`, `Std.Do`, or `Std.Tactic.Do` directly.
3. **The rules of a reading are scoped.** A `@[spec]` rule stated for one reading is registered with
   `scoped spec` in the scope of that reading, so `vcgen` uses it exactly where the reading is
   installed. `FreeM.Spec.lift` and `FreeM.Spec.liftBind` are registered under `DemonicWP`,
   `FreeM.Spec.lift_angelic` under `AngelicWP`, the `WriterT` rules of
   `PolyFun/Control/Monad/WriterT/WP.lean` under `WriterT.MonoidWP` and `WriterT.AppendWP`, and the
   pointwise expectation rules `FreeM.Spec.lift_expectation_iInf` and
   `FreeM.Spec.liftBind_expectation_iInf` under `PFunctor.FreeM.Expectation.Pointwise`. A rule is
   registered globally only if it holds for every interpretation it mentions, as the rules of
   `PolyFun/Control/Do/{Spec,MOfFn}.lean` do, or for all parameters of the construction it is stated
   against, as `FreeM.Spec.lift_ofHandler`, `lift_lower`, `liftBind_lower`, `lift_upper`, and
   `liftBind_upper` do. `specAllowlist` in
   `PolyFunTest/Policy/WP/Check.lean` lists the global rules. A rule that neither a scope nor the
   allowlist registers, such as the budget rule `FreeM.Spec.lift_budget`, is passed to `vcgen` or
   registered with `attribute [local spec]`.
4. **`vcgen` in tests only.** Core marks `vcgen` as experimental: each call prints a warning unless
   `set_option experimental.vcgen true` acknowledges that status. No proof in the libraries calls
   `vcgen` or the deprecated `mvcgen`. The calls are in `PolyFunTest/`, whose modules set the
   option, and `PolyFunTest/Do/Algebra.lean` pins the warning itself with `#guard_msgs`.

`scripts/check-modules.sh` checks rules 2 and 4. It reads every import modifier, and it ignores
comments and docstrings when it looks for `vcgen`. `PolyFunTest/Policy/WP.lean` imports the
libraries with no scope open and checks rules 1 and 3 against the instances and `@[spec]` rules
that each module registers, by a declaration attribute or by an `attribute` command.
`PolyFunTest/Policy/WP/Violations.lean` shows that the same checks report planted violations.

The writer interpretation also needs an explicit choice. Either `open scoped WriterT.MonoidWP`
for multiplicative logs, `open scoped WriterT.AppendWP` for logs combined by `++` from `∅`, or
install `WriterT.wpMonadOf` locally with the empty and append operations and the lawfulness
witness for the same `WriterT.monad`. The append-based choices support logs such as lists without
adding a `Monoid` instance or a competing writer monad. `WriterT.AppendWP` takes core's
`Std.Associative (· ++ ·)` and `Std.LawfulIdentity (· ++ ·) ∅` and also supplies the writer's
`LawfulMonad` instance. The identity of `Std.LawfulIdentity` is an `outParam`, which instance
search does not re-abstract in the hypotheses of an instance, so a log type needs its identity
instance at the spelling `∅`; the scope provides it for `List`, whose core instance is stated at
`[]`. `PolyFunTest/Do/WriterAppend.lean` checks ordered accumulation from a nonempty incoming log,
both with a local interpretation and through `vcgen` under `WriterT.AppendWP`.

### Packaging a reading

A reading is packaged in four parts, the last of them optional.

1. **A construction.** The interpretation is an `@[instance_reducible] def`, such as
   `MonadAttach.toWPMonadDemonic`, `MAlgOrdered.toWPMonad`, `OpSpec.toWPMonad`,
   `FreeM.budgetWPMonad`, or `WriterT.wpMonadOf`. Instance search unfolds it when it matches a
   fact keyed on the construction, and nothing installs it until a user does. A new
   interpretation is built with `WP.ofApply`, from the function computing each weakest
   precondition and its monotonicity in the shape of core's `PredTrans.apply_mono`. Its
   per-type construction, such as `MAlgOrdered.toWP` or `OpSpec.toWP`, is a named definition
   that takes the reading's parameters. `vcgen` matches a rule such as `Spec.lift_lower` by
   unifying that construction, and a parameter that occurs only inside a monotonicity proof
   cannot be recovered that way.
2. **A value lemma that is not `@[simp]`.** `toWPMonadDemonic_wp` and its siblings state the value
   of `wp` under the construction, through `WP.ofApply_wp` in the file that defines it or from
   another value lemma. Proofs elsewhere rewrite with the value lemma rather than unfolding the
   construction. Core's `wp` stays the `simp` normal form, as
   [Exact interpretations](#exact-interpretations) explains.
3. **Global `Prop`-valued facts keyed on the construction.** `ExactWPMonad`, `WPConjunctive`, and
   `LawfulWPMonadAttach` instances are stated against the construction itself, such as
   `MonadAttach.instExactWPMonadToWPMonadDemonic`, `MonadAttach.instWPConjunctiveToWPMonadDemonic`,
   and `WriterT.instExactWPMonadWpMonadOf`. They are allowed by rule 1, and they apply wherever the
   construction is installed: in its scope, under a downstream scope, or locally.
   An `ExactWPMonad` instance is built with `ExactWPMonad.of_eq` from the reading's `pure` and
   `bind` equations, each stated as its own lemma.
4. **An optional named scope.** A reading that users select by name has a scope `…WP` holding
   `scoped instance instWPMonad` and the `scoped spec` rules of the reading, such as
   `PFunctor.FreeM.DemonicWP`, `PFunctor.FreeM.AngelicWP`, `WriterT.MonoidWP`, and
   `WriterT.AppendWP`. The scope does not repeat the facts keyed on the construction.

A proof about a construction that is not installed states its judgments through the lemmas of
`PolyFun/Control/Monad/WPInstance.lean`, which take the interpretation explicitly.

## Core's two weakest-precondition frameworks

Core ships **two** complete weakest-precondition frameworks: the lattice-generic `Std.WP`, which
`vcgen` uses, and `Std.Do`, built on `SPred`, which `mvcgen` uses. PolyFun builds on `Std.WP`,
whose root module exports the tactic syntax and the standard `@[spec]` rules.

| | `Std/WP/` (canonical here) | `Std/Do/` (not used) |
|---|---|---|
| Assertions | any `Lean.Order.CompleteLattice` (`Assertion`) | `SPred` / `PostShape` |
| `WPMonad` bind law | inequational (`bind_le_wp_bind`); equational under PolyFun's `ExactWPMonad` | equational (`wp_bind : … = …`) |
| Conjunctivity | opt-in, per program (`WPConjunctive x`) | a **field of `PredTrans`**, bi-entailment |
| Exceptions | `EPred` postconditions (`EStack⟨⟩`, `EStack⟨ε → Pred, …⟩`) | `ExceptConds` inside `PostCond` |
| Tactic | `vcgen` (experimental) | `mvcgen` (deprecated in favour of `vcgen`) |

The inequational laws let *both* support readings be interpretations in `Std.WP`:
`MonadAttach.toWPMonadDemonic` (`wp x post = AllOutputs post x`) and `toWPMonadAngelic`
(`wp x post = SomeOutput post x`). Only the demonic reading is conjunctive. The angelic reading
distributes over `∧` in one direction only, which is why it has no `Std.Do.WP` and no
`WPConjunctive` instance (`PolyFunTest/Control/MonadAttach.lean` proves the counterexample).
`MAlgOrdered.toWPMonad` gives every carrier with a Mathlib complete lattice the same treatment
through the `ToCslib.Order.LeanOrder` bridge, and `MonadHom.transportWPMonad` pulls any of these
interpretations back along a monad morphism. None of them is a global instance. Install each
`local` or `scoped` where it is intended, as `PolyFunTest/Do/{Algebra,Support,Angelic}.lean` do
before running `vcgen` through each.

### From a support goal to a weakest precondition

For a goal `∀ a ∈ MonadAttach.support x, p a`, use
`rw [MonadAttach.forall_support_iff_wp]`. This fixes the demonic reading on the base monad.
Open `MonadAttach.DemonicWP` locally when `vcgen` needs to infer it again, for example
when stepping a bind under `OptionT` or `StateT`. The scope reads a stack through core's
lifts and its base monad demonically, in place of core's own interpretations of `Id`, `Option` and
`Except ε`. The [support examples](../../PolyFunTest/Do/Support.lean) step both transformers.

### What the angelic reading does and does not say

`wp x post` under `toWPAngelic` is may/existential reachability: some output of `x` satisfies
`post`. It is the right reading for reachability, search, synthesis, and witness-producing
nondeterminism, and `PolyFunTest/Do/Angelic.lean` runs `vcgen` through it on a free program. Its
limits are deliberate, not gaps:

- No `WPConjunctive` instance, so core's `Triple.and`, `Triple.mp`, and `Triple.observe` do not
  apply: on the support `{0, 1}`, `wp x (· = 0)` and `wp x (· = 1)` both hold while
  `wp x (fun a => a = 0 ∧ a = 1)` fails.
- No `LawfulWPMonadAttach` instance: `wp x (· = 0)` holds on the same support although `1` is
  reachable, so an angelic `wp` proof never bounds every output; `support_subset_of_wp` needs the
  demonic reading.
- Empty support makes the angelic `wp` false where the demonic one is vacuously true.
- Existential reachability is not a probability bound and is never a security claim. Under
  scheduler nondeterminism it says that some favourable schedule exists, nothing about a fixed,
  fair, random, or adversarial scheduler, which needs its own bridge downstream.

## Exact interpretations

Soundness, the inequational `pure` and `bind` laws, is what `vcgen` needs: it decomposes a lower
bound `pre ⊑ wp prog post epost` into lower bounds on the pieces. These are the laws of a lax
monad morphism into core's `PredTrans`. Three other uses need the reverse, oplax, inequalities: an
upper bound `wp prog post epost ⊑ c` through a `bind`, an exact value, and a rewriting normal form
for `simp`. `ExactWPMonad m Pred EPred` is the `Prop` mixin on a `WPMonad` that supplies them.

The oplax laws are the soundness laws read in the order dual, so an exact interpretation is one
that is sound on both `Pred` and `Predᵒᵈ`. Its dual reading `ExactWPMonad.dual` is the same
interpretation as a core `WPMonad m Predᵒᵈ EPredᵒᵈ`. The triples of the dual reading state upper
bounds, and `vcgen` decomposes them like any other (`PolyFunTest/Do/Dual.lean`). Conversely,
`ExactWPMonad.of_dual` recovers exactness from a sound interpretation on the duals that agrees
with the original, and `exactWPMonad_iff_dual` states both directions. The lax and oplax laws
together make `wp_pure` and `wp_bind` equations. Equivalently, the interpretation is a monad
morphism into `PredTrans` (`ExactWPMonad.isMonadHom`, `ExactWPMonad.of_isMonadHom`), and
`ExactWPMonad.of_eq` builds an instance from the two equations. For free programs whose values
lie in the universe of their answers, the free monad's universal property describes exactness by
single calls. Such an interpretation is exact exactly when it is `liftM` of the transformers of
the calls `FreeM.lift a` (`FreeM.exactWPMonad_iff_trans_eq_liftM`). Under
`OpSpec.toWPMonad Φ hΦ` the call at `a` applies `Φ a`, so the interpretation of a spec is `liftM`
of the spec. Its definition is the fold `wpFold Φ`, which gives the same interpretation for values
in every universe, including those where `liftM` does not apply. Read through specs, any
interpretation of these programs has a spec of its own, `OpSpec.ofHandler (Handler.id P)`, which
specifies the call at `a` by the weakest precondition of `FreeM.lift a`. The fold of that spec is
a lower bound for the interpretation (`FreeM.wpFold_ofHandler_id_le_wp`), and the two agree
exactly when the interpretation is exact (`FreeM.exactWPMonad_iff_wp_eq_wpFold_ofHandler_id`).
If the weakest preconditions of an interpretation are the fold of any spec, that spec is the
interpretation's own (`OpSpec.eq_ofHandler_id_of_wp_eq_wpFold`), and it is monotone
(`OpSpec.monotone_of_wp_eq_wpFold`). The exact interpretations at the empty exception stack are
therefore the folds of specs, each the fold of exactly one
(`FreeM.exactWPMonad_iff_existsUnique_wpFold`). In the other direction, a monotone spec with
assertions in the universe of the answers is the spec of its own interpretation
(`OpSpec.ofHandler_id_toWPMonad`). The statement is about weakest preconditions: two `WPMonad`
structures with the same weakest preconditions can still differ in core's `wpTrans` field.
`ToCslib.Order.LeanOrder` gives
`αᵒᵈ` the reverse of core's order on `α`. On a Mathlib lattice this order agrees, at instance
transparency, with the bridge of Mathlib's own dual order.

Every construction in this guide that can be exact is exact: `MAlgOrdered.toWPMonad`, both
support readings over an `ExactMonadAttach`, transport along a monad morphism,
`OpSpec.toWPMonad` and `OpSpec.toUpperWPMonad`, the expectation readings of free programs, `FreeM.wpMonadOfHandler` into an exact target, core's `Id`, `Option`,
`Except`, and `EStateM` interpretations, and core's transformer lifts and the `WriterT`
interpretation over an exact base. Exactness is a mixin rather than a stronger class, so each of
these remains a plain core `WPMonad`, installed in the usual way, and a separation-logic or
inexact support interpretation keeps the same interface.

Under `ExactWPMonad`, core's `wp` is the normal form: its `@[simp]` set drives `wp` inward
through `pure`, `>>=`, `<$>`, `<*>`, `<*`, `*>`, `if`, `if h :`, `Option.elim`, and `Sum.elim`,
with each rewrite shrinking the program argument. The value lemma of a reading is therefore not
`@[simp]`: `toWPMonad_wp` (and `toWP_wp`) of an algebra-built interpretation,
`toWPMonadDemonic_wp` and `toWPMonadAngelic_wp` (and `toWPDemonic_wp`, `toWPAngelic_wp`) of the
support readings, `transportWPOf_wp` and `transportWP_wp` of a transported one, and
`WriterT.wpInstOf_apply_eq` of the writer construction. `simp` keeps a goal stated against core's
`wp` on core's head rather than unfolding it to the value of the reading, and a proof that needs
the value rewrites with the lemma explicitly. `PolyFunTest/Do/Exact.lean` checks the instances and
that normalization stays on core's head, for an algebra and under the demonic readings of `SetM`
and of free programs.

Core's `Triple x pre post epost` is program-first; under an algebra-built interpretation
`toWP_triple_iff` unfolds it to Mathlib's order on the algebra (and `restrictIic_triple_iff`
relates a restricted carrier to its base).

Four practical rules for writing against `Std.WP`:

- Import the `Std.WP` **root** wherever a `vcgen` proof is expected: the `@[spec]`
  database (`Spec.bind`, `Spec.pure`, …) lives in `Std.WP.Triple.SpecLemmas`, and
  importing only `Std.WP.Basic` yields `No spec found for program …` on every `do` block.
  The bridge modules import the root for this reason.
- A structure with an instance-implicit parameter re-synthesizes that instance on projection
  and construction (`h.le_wp`, `⟨h⟩`, `refine ⟨…⟩` for `WPConjunctive`), so a proof about a
  non-instance interpretation goes through the lemmas of `PolyFun/Control/Monad/WPInstance.lean`,
  which take the interpretation explicitly: `WP.triple_iff _`, `WP.triple_of_le_wp _ h`,
  `(WP.wpConjunctive_iff _ x).mpr`, and `(WPMonad.lawfulWPMonadAttach_iff _).mpr`. To apply a
  lemma that expects the interpretation as an instance, install it with `letI`.
- Naming a theorem `Lean.Order.foo`, or placing it in a namespace below `Lean.Order`, elaborates
  it with `Lean.Order` open, activating core's scoped `⊤` / `⊓` / `⊔` and shadowing Mathlib's
  `le_top` / `le_inf`. State a lemma that mixes the two vocabularies outside `Lean.Order` and
  qualify core's names, as the transfer lemmas of the namespace `LeanOrder`
  (`ToCslib/Order/LeanOrder.lean`) do.

Core names in this guide are those of the pinned toolchain. Check them again whenever
`lean-toolchain` changes.

`MAlgOrdered` is a presentation, not a second program logic. It is how an exact interpretation
over a Mathlib lattice is written down, and everything proved about the interpretation is stated
on core's `wp`. VCVio presents its expectation reading this way, as an
`MAlgOrdered (OracleComp spec) ℝ≥0∞`.

The carrier of `MAlgOrdered m l` lies in the universe of the values of `m`. A reading over `Prop`
or `ℝ≥0∞` therefore gives an algebra only for programs with values in `Type`. The fold `wpFold`
has no such constraint. On free programs, `OpSpec.ulift` reads a spec over `ULift l`, and
`wpFold_ulift` computes its fold from the fold of the original spec. A monotone spec over a
lattice in `Type` therefore induces `Φ.ulift.toMAlgOrdered hΦ.ulift`, an algebra on programs with
values in any universe. `PolyFunTest/PFunctor/FreeWP.lean` lifts the demonic reading this way.

The expectation reading of free programs is such an algebra. PolyFun's measure companions define
the integration spec `OpSpec.lintegral ν`, which specifies a call by the integral
of its continuation under the answer measure `ν a`. Its algebra is `expectationAlgebra ν`, and
its lifted algebra `expectationAlgebraULift ν` applies to values in any universe. See
[probability](probability.md).

## Event bounds through core

Import `PolyFun.Control.Do.Expectation`. With a lawful measure semantics, use
`rw [ExpectationWP.Lower.le_prEvent_iff_triple]` on a lower bound or
`rw [ExpectationWP.Lower.prEvent_eq_one_iff_triple]` for certainty. The resulting triple is about
the expectation of the indicator, so mass lost to failure counts against the event. Open
`scoped ExpectationWP.Lower` when stepping programs in that reading.

The laws of this reading (`wp_add`, `wp_const_mul`, `wp_finsetSum`, `wp_iSup`) hold for every
postcondition, with no measurable space on the outputs. `wp_const` keeps the success mass of the
program. Under a lossless semantics `wp_const_of_lossless` drops it.

## Expectation readings of free programs

`PolyFun/PFunctor/Free/Measure/WP.lean` gives free programs two readings over `ℝ≥0∞`.
`expectationWPMonad ν` is the interpretation of `expectationAlgebra ν`: the weakest precondition of
a postcondition is the fold `wpFold (OpSpec.lintegral ν) x post`, its expectation under the answer
measures `ν`, taken one call at a time. Its triples state lower bounds. `upperExpectationWPMonad ν`
is its dual reading (`ExactWPMonad.dual`), whose triples state upper bounds. Both readings are
exact, and both are constructions. Under the answer measures of `PFunctor.AnswerMeasure`,
`open scoped PFunctor.FreeM.Expectation` installs the expectation reading, and
`open scoped PFunctor.FreeM.UpperExpectation` installs the dual. Open one of the two scopes at a
time: core's assertion types are output parameters, so instance search finds one reading of
`FreeM P` and never tries the other. The carrier `ℝ≥0∞` lies in `Type`, so the readings interpret
programs with values in `Type`. A call `FreeM.lift a` is such a program only when its answers lie
in `Type`. Over answers in another universe, write the call as `FreeM.liftBind`.

The readings write the integration spec out as the integral `fun a k => ∫⁻ b, k b ∂ν a`. The rules
of `Free/Do.lean` for the reading of any spec therefore state the precondition of a call as that
integral. `Spec.lift_lower` gives `∫⁻ b, Q b ∂ν a ⊑ wp (FreeM.lift a) Q`, and `Spec.lift_upper`
gives the same integral in the dual order. These rules are exact, and `Spec.liftBind_lower` and
`Spec.liftBind_upper` are their forms for the constructor spelling. `vcgen` does not descend under
the integral. After a call followed by more program, it leaves the condition
`pre ⊑ ∫⁻ b, wp (rest b) post ⊥ ∂ν a`. The exact equations finish it: `ExactWPMonad.wp_bind`,
`wp_pure` and `wp_ite`, core's `StateT` equations for a `StateT` stack, and the call equations
`Expectation.wp_lift` and `UpperExpectation.wp_lift`. On a concrete interface, name the interface
in the call equation, as in `Expectation.wp_lift (P := Coin)`, because its answer type has been
reduced.

Under probability answer measures, a lower bound at every answer holds in expectation.
`Spec.lift_expectation_iInf` and `Spec.liftBind_expectation_iInf` state that bound with core's
indexed infimum, which `vcgen` splits into one condition per answer, so `vcgen` descends through
every call. They lose the averaging over answers.
`open scoped PFunctor.FreeM.Expectation.Pointwise` registers them.

Under `PFunctor.AnswerMeasure`, the integral of a postcondition against the output measure
`evalDist` is at most its weakest precondition (`Expectation.lintegral_evalDist_le_wp`), so an
upper-bound triple bounds the integral (`UpperExpectation.lintegral_evalDist_le_of_triple`). Over
discrete answers, the weakest precondition of a measurable postcondition is the integral
(`Expectation.wp_eq_lintegral_evalDist`), and the expectation reading is the interpretation of the
expectation algebra of the measure semantics (`ExpectationWP.toWPMonad_algebra_freeM`). The mass
of a measurable event is then the weakest precondition of its indicator
(`Expectation.evalDist_apply_eq_wp`), and an event probability `prEvent x` is the weakest
precondition of the indicator of `{True}` (`Expectation.prEvent_eq_wp`). After that rewrite, and
after `Lean.Order.rel_eq_le` turns the bound into core's order, `vcgen` steps a lower bound on
`prEvent` with the rules of the scope.
`PolyFunTest/Do/Expectation.lean` checks the rules, pins the condition at which `vcgen` stops,
computes and steps an event's probability, and bounds one from above through the dual reading.

### Expectations through stateful handlers

`OpSpec.ofHandler s` (`PolyFun/PFunctor/Free/WP/Upstream.lean`) is the spec of a handler under the
interpretation of its target: a call at `a` is specified by `wp (s a) k Lean.Order.bot`. Over an
exact interpretation, `wpFold_ofHandler_eq_wp_liftM` states that its fold is the weakest
precondition of the interpreted program. A handler `h : Handler.Stateful m σ P` answers each call in
`StateT σ m`, which core reads over assertions `σ → l` through the interpretation of `m`. By core's
`StateT.wp_apply_eq`, `OpSpec.ofHandler h` specifies a call at `a` from state `s` by the weakest
precondition of `(h a).run s`, with the continuation read at the answer and the next state.
`ExactWPMonad.instStateT` makes core's reading exact when the interpretation of `m` is. Then
`wp_run_liftM_eq_wpFold` states that the weakest precondition of `(x.liftM h).run s` is the fold of
`OpSpec.ofHandler h` over `x`, at `s`.

The spec is a named definition rather than the lambda `fun a k => wp (h a) k Lean.Order.bot`,
because `OpSpec` is a plain definition. A bare lambda passed to `wpFold` type-checks only at default
transparency, so `rw` and `simp` cannot use a statement written with it.

Under the expectation reading of `m`, the spec of a call integrates the continuation against the
joint law of the answer and the next state, which may depend on the state. A lazily sampled random
oracle is such a handler: its state is a cache, and a query replays a cached answer or samples and
records a new one. The theorem reduces the expectation of a run to one rule per call, read at the
state before that call, followed by a fold over the source program. The
[LazyRandomOracle](../../Examples/Tutorials/LazyRandomOracle.lean) tutorial proves the rule for one
query from `OpSpec.ofHandler_apply`, `StateT.wp_apply_eq` and the exact equations. It then computes
the probability that two queries agree, which is 1 at the same point and 1/2 at different points.

`vcgen` stops at the integral of each sampled call, so it does not compute such a probability by
itself. It proves the rule for one query from the handler's body, splitting a cache hit from a
miss. `PolyFunTest/Do/LazyRandomOracle.lean` does so, and folds the rule through the theorem and
`ofHandler_mono` into a bound on the probability for a whole run.

The theorem relates to two others:

- `wpFold_run_liftM_le` (`PolyFun/PFunctor/Free/WP.lean`) is an inequality for a free base monad
  `FreeM Q` over any preorder. If a spec `Φ` bounds the fold of `Ψ` over each call's run from above,
  the fold of `Φ` over the program bounds the fold of `Ψ` over the run. Under the reading
  `OpSpec.toWPMonad Ψ` of the base, its hypothesis states `OpSpec.ofHandler h ≤ Φ`, and the exact
  theorem with `ofHandler_mono` gives its conclusion over a complete lattice.
- `wpFold_expectedCharge_run` (`PolyFun/PFunctor/Free/Measure/StatefulExpectedCharge.lean`) computes
  the same fold for the expected-charge reading of the base, and also rewrites each call's spec as
  its expected charge plus an integral against its joint law (`OpSpec.statefulExpectedCharge`). That
  rewriting holds for measurable continuations, so the theorem carries measurability hypotheses.

## Frame rules for sums of stateful handlers

`PolyFun/PFunctor/Free/WP/StatefulFrame.lean` proves that a program run on one summand of
`Handler.Stateful.sum f g` leaves the other state component alone, in the form of Hoare
triples over any core `WPMonad`. `triple_sum_inl_frame` turns `⦃A⦄ x.liftM f ⦃B⦄` into a
triple for the relabelled program under `sum f g`, with precondition `A s ∧ F t` and
postcondition `B a s' ∧ F t'` for any predicate `F` on the second component;
`triple_sum_inr_frame` is the mirror image. Both use only the lower laws of `WPMonad`, so
they hold without an exact or conjunctive interpretation. The engine is
`wp_run_frame_of_apply_map_eq`, which transports predicates along a family of state maps
that commutes with every request.

`frames_sum_inl` and `frames_sum_inr` state the same facts as core `Std.WP.WP.Frames` laws.
Both hold under every guard, with `⊤` as the default. The exception postcondition lives in the base
monad, so core’s `FrameOp.ignore` carries it through unchanged.
Core's frame laws need an operator on full-state assertions, so `frameFst` and `frameSnd`
first hide the spectator component of an assertion existentially and then conjoin the frame
on the current spectator. On assertions that do not mention the spectator component they
are plain conjunction (`frameFst_fst`, `frameSnd_snd`). On spectator-dependent assertions,
existential projection forgets the old spectator constraint, while the frame constrains the
current spectator; the resulting assertion need not imply or be implied by the original. The
frame closure of a weakest precondition built from them need not equal that weakest
precondition. For `StateT S (Except ε)` the error predicate sees only the exception. For
`ExceptT ε (StateM S)` it also sees the state where the exception was thrown, so the frame acts
pointwise on the error predicate.

## Sums over the cursors of a run

`PolyFun/PFunctor/Free/Cursor/Sum.lean` reads a charge on cursors, a value for every position that
a run may pass, by a specification. `FreeM.cursorSum Φ x c` is the charge at the root plus the
reading by `Φ` of the sums below each answer. The value of a program is the sum of the charge
that is the postcondition at the leaves (`cursorSum_leafCharge`), and a charge for each request
is `headCharge`. The charge at the cursor where a run stops is at most the sum along the run
(`wpFold_takeUntil_le_cursorSum`). For a monotone subadditive specification it is at most the
charge at the root plus the sum of what each cursor expects one step ahead
(`wpFold_takeUntil_le_add_cursorSum_ahead`): the union bound along a run.

Two specifications of one program differ by a sum over cursors, in which the run up to the cursor
is read by the first and the rest by the second (`wpFold_add_cursorSum_stepThen`); if the two
readings of the request at each cursor differ by at most `ε cursor`, the values differ by at most
the sum of `ε` (`wpFold_le_wpFold_add_cursorSum`). `cursorSumUntil` makes the same comparison for
two specifications that read a state, up to a rule on cursors and states. `OpSpec.statePullback`
(`Free/WP/StatePullback.lean`) reads a stateful handler as such a specification: folding it over
a program is folding the original specification over the handled run (`wpFold_run_liftM`). The
readings under answer measures are in the [probability guide](probability.md).

Two specifications that agree off a set `charged` of operations differ only at its calls
(`Free/Cursor/Calls.lean`). `wpFoldCut Φ₀ Ψ Φ₁ charged k x post` reads the run of `x` up to call
`k` of `charged` by `Φ₀`, that call by `Ψ` and the rest by `Φ₁`; it is a fold over the program cut
before the call (`cutAt`, with `cutAt_bind_id`). Reading the call by `Φ₁` reads the first `k`
calls by `Φ₀`, and reading it by `Φ₀` reads the first `k + 1`, so the cuts interpolate between the
two specifications and no counter in a state is needed. For a program with at most `q` calls of
`charged`, the two readings differ by a sum over `k < q` of the two readings of call `k`
(`wpFold_add_sum_wpFoldCut`). The calls of `charged` are counted in a trace
(`TraceList.occurrencesOf`), along a path (`Path.charge`), as a bound on every run
(`IsChargeBound`, and the subtractive `IsRollBound` that these sums take) and exactly
(`CallsExactly`); `Free/Cursor/Counts.lean` proves the equations between these counts.

## Charges and budgets

The cost API itself (charges, budgets, worst-case costs, and their transport through lenses and
handlers) is in [interaction cost](cost.md). This section covers its program-logic side.

`OpSpec.charge c` (`PolyFun/PFunctor/Free/Cost/Value.lean`) reads a call at `a` as costing `c a`,
followed by its worst continuation: `c a + ⨆ b, k b`. Its fold is the worst-case charge-to-go of
a program. Subtractive per-position budgets are exactly upper bounds on that fold in `ℕ∞`
(`isRollBound_iff_wpFold_charge`, with `isTotalRollBound_iff_wpFold_charge` for unit charges),
and no progress condition is needed. State-indexed programs carry the same budgets with charges
that read the state: `IPFunctor.IFreeM.IsChargeBound` (`PolyFun/IPFunctor/Free/Bound.lean`) is
the subtractive budget of the Σ-bundled erasure (`isRollBound_toSigmaFreeM_iff`), and it adds
under binds that change the universe of the leaf family.

Roll bounds (`PolyFun/PFunctor/Bound.lean`) add under `FreeM.bind` and under the binds of
`ExceptT ε (FreeM P)` and `OptionT (FreeM P)`. If `x.run` makes at most `a` calls and every
`(f v).run` at most `b`, then `(x >>= f).run` makes at most `a + b`
(`isTotalRollBound_exceptT_bind`, `isTotalRollBound_optionT_bind`; the `isRollBound_` forms
take a general budget). An error or failure is a leaf and makes no call, and lifting a free
program keeps its bound (`isTotalRollBound_exceptT_throw`, `isTotalRollBound_optionT_failure`,
`isTotalRollBound_exceptT_lift_iff`). `PolyFunTest/PFunctor/BoundTransformer.lean` bounds a
console form that may reject its input.

Handlers transport specifications. `OpSpec.pullback handler Φ` specifies a call by the fold of
`Φ` over its implementation, and folding over a substituted program is folding the pullback over
the original (`wpFold_liftM`, functorial by `OpSpec.pullback_pullback`). For charges this bounds
simulation overhead: a simulated program costs at most the original with each call charged its
handler's worst case (`wpFold_charge_liftM_le`, `handlerCost`).

Cuts before a call move through sequences and handlers (`Free/Cursor/Subst.lean`). The cut of
`y.bind f` falls in `y` or in `f`, with the calls of `y` taken off its index
(`wpFoldCut_bind`). If a handler makes one charged call for each charged operation of its source
and none for the others, call `k` of the handled program falls inside the handler's program for
call `k` of the source. The cut of the handled program is then the cut of the source program
under the pullbacks of the three specifications, with the call at the cut read by the cut of its
handler (`OpSpec.pullbackCut`, `wpFoldCut_liftM`; with a state, `OpSpec.statePullbackCut` and
`wpFoldCut_run_liftM`). `cutAt_liftM` and `cutAt_run_liftM` say the same of the program cut.

There are two ways to state such a bound as a core triple.

- **The upper-bound reading.** `OpSpec.toUpperWPMonad` reads any monotone spec in the order dual,
  by `ExactWPMonad.dual`. Under the charge's reading, `⦃ toDual t ⦄ x ⦃ post ⦄` states that the
  charge-to-go is at most `t`. `Spec.lift_upper` decomposes one call, but the continuation stays
  under the supremum, so `vcgen` stops after the first call. The rest closes by rewriting with
  `OpSpec.toUpperWPMonad_wp` and `simp` on the fold.
- **Ranked simulation triples.** `triple_liftM_of_isRollBound` carries the budget in the
  precondition instead: under a roll bound `IsRollBound x b canRoll cost`, every admitted call at
  `a` moves a rank family from `Φ b` to `Φ (cost a b)`. This is the shape that decomposes call by
  call. With ranks that hold a bad-event indicator plus the remaining budget, it is the union
  bound over the calls. `triple_liftM_ranked` is the subtractive natural-number budget, where a
  call at `a` moves the rank from `k + c a` to `k`, and `triple_liftM_ranked_total` its
  unit-charge case. `triple_liftM_of_isChargeBound` is the same over a charge bound in any cost
  type, with ranks indexed by the amount spent. `IsRollBound.prod` and `IsRollBound.pi` pair
  budgets or take a family of them, and `triple_liftM_invariant` is the unranked case: a handler
  that preserves an assertion preserves it through every simulated program.

`PolyFunTest/Do/Charge.lean` checks both forms on a coin interface. The ranked triple is
instantiated in the upper-bound reading, where it bounds a simulated program's charge, and over a
counting `StateT` handler with a budget that charges only one of two operations.

`PolyFun/PFunctor/Free/WP/Budget.lean` gives charge bounds two readings that `vcgen` steps through
call by call.

- **Instrumented runs.** `h.withCharge c` keeps the amount spent as `StateT` state, and
  `Handler.withCharge_eq_modify` exposes a call as `modify (· + c a)` followed by `h a`; pass it to
  `vcgen` or register it with `attribute [local spec]`. Core's `StateT` rules and loop
  `invariants` then apply unchanged, under any base reading.
  Under the demonic reading of `FreeM`, a triple about the instrumented run of the identity handler
  is a bound on the charge of every completed path (`Handler.triple_liftM_id_withCharge_iff`). To
  unfold `liftM` through a program, pass `FreeM.liftM_lift_bind'`, `FreeM.liftM_ite` and
  `FreeM.liftM_pure` (and `FreeM.liftM_dite` for dependent branches) to `vcgen` as rules rather
  than rewriting with `simp` first: on a concrete interface `simp` reduces the value type of each
  call, which the rules then no longer match. This is the recommended route.
- **The budget reading.** `FreeM.budgetWPMonad c B` reads `FreeM P` over predicates on the amount
  spent, and its triples are exactly charge bounds (`isChargeBound_iff_triple`). Its call rule
  `FreeM.Spec.lift_budget` is stated with the lattice connectives `⊓` and `⨅`, which `vcgen`
  splits; pass it to `vcgen` or register it with `attribute [local spec]`. The reading fixes `c`
  and `B`, so install it with `attribute [local instance]`. Neither rule is registered.

`PolyFunTest/Do/Budget.lean` checks both: the budget of a two-call program, the spend of a `for`
loop and of a branching program, and the conversion to completed-path bounds.

`OpSpec.charge` reads cost off the syntax of a free program: its fold is the worst case over
every branch, whether or not an interpretation reaches it. `MonadAttach.chargedFoldlM`
(`PolyFun/Control/Monad/Support/Charged.lean`) instead instruments an interpreted
`List.foldlM` with a per-event, state-dependent charge, and `chargedFoldlM_le` bounds the work
of every possible result by a potential: the support-level counterpart of
`triple_liftM_ranked`. Reactive networks instantiate it with `ReactiveNetwork.Charge`, a weight
per activation, and obtain potentials from `Conserving` certificates
([open systems](open-systems.md)).

## Support readings and expectation readings

On `FreeM`, attachment describes paths through the uninterpreted tree. The proof carried by an
attached value certifies that the value is a possible output. It records no runtime path and
fixes no probability distribution. One program can carry both support readings and an
expectation reading, each installed explicitly or locally. A `WPMonad` alone does not imply
`LawfulWPMonadAttach`: neither the angelic reading nor an expectation reading needs to
establish a property at every possible output.

A downstream handler can give probability zero to a branch of the free program. Possible
outputs, outputs of positive probability, and almost-sure properties are therefore related only
by explicit theorems, with the full-support, losslessness, and measurability hypotheses those
theorems need. An expectation reading does not change the attachment instance, and it satisfies
`LawfulWPMonadAttach` only where a theorem proves it.

## What lives elsewhere

Outside the `Measure` companions, the program-logic modules import no measure theory. Measure
interpretations of programs live in those companions (see [probability](probability.md)),
including the output measure `evalDist` of a monadic computation, which VCVio instantiates for
its oracle computations. VCVio keeps its oracle-specific readings and their notation: the `Prob`
carrier, couplings and pRHL/eRHL over oracle computations, concrete handler specifications, and
verification tactics specific to those readings. Any dependency on Loom2 or Iris/Bluebell stays
downstream. PolyFun supplies the generic definitions, the rule lemmas, and the `vcgen`
bridges and specifications described above.

### Names in VCVio

VCVio, which builds on PolyFun, has its own names for the readings of its oracle computations
(`OracleComp`) and for their output measure:

| This guide | VCVio |
|---|---|
| the demonic reading (`MonadAttach.toWPMonadDemonic`; on free programs, `PFunctor.FreeM.DemonicWP`) | the *necessary* reading (`OracleComp.Necessary`) |
| the angelic reading (`MonadAttach.toWPMonadAngelic`; on free programs, `PFunctor.FreeM.AngelicWP`) | the *possible* reading (`OracleComp.Possible`) |
| the expectation reading, whose triples state lower bounds (on free programs, `PFunctor.FreeM.Expectation`) | the *lower* reading (`OracleComp.Lower`) |
| the dual reading (`ExactWPMonad.dual`) of the expectation reading, whose triples state upper bounds (on free programs, `PFunctor.FreeM.UpperExpectation`) | the *upper* reading (`OracleComp.Upper`) |
| the output measure (`evalDist`) | the *successful-output measure* (PolyFun's `evalDist`) |
