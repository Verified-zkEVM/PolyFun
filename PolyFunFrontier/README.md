# PolyFunFrontier

PolyFunFrontier holds the parts of PolyFun that need
[cslib-frontier](https://github.com/cslib-community/cslib-frontier), the frontier library built on
[CSLib](https://github.com/leanprover/cslib). It is a separate Lake package inside the PolyFun
repository, so PolyFun itself keeps requiring only Mathlib and CSLib, and nothing that requires
PolyFun (VCVio, ArkLib, CatCrypt) ever resolves cslib-frontier.

```
   CSLib  ──────────▶  cslib-frontier
     │                     │
     ▼                     ▼
  PolyFun ──────────▶  PolyFunFrontier
```

cslib-frontier keeps each module at the path and namespace it would have in CSLib, so a module
moves upstream by changing its import prefix. PolyFunFrontier does the same one level up:

- A module sits at the path and namespace it would have in PolyFun.
  `PolyFunFrontier/PFunctor/Free/DecisionTree.lean` is the future
  `PolyFun/PFunctor/Free/DecisionTree.lean`.
- Each module records the cslib-frontier modules it waits on, in a comment after `module`:
  `-- frontier: CslibFrontier.Computability.DecisionTree.Parity`.
- When those modules reach CSLib, the module moves into `PolyFun/`: rename the file, replace
  `PolyFunFrontier.` by `PolyFun.` and `CslibFrontier.` by `Cslib.`, and leave a deprecated module
  in its place.
- Anything that needs no cslib-frontier module goes straight into PolyFun, not here.
- Additions to cslib-frontier itself are staged under `PolyFunFrontier/ToCslibFrontier/`, at the
  path they would have in cslib-frontier and in its namespace, as `ToCslib/` does for CSLib. They
  import only cslib-frontier, CSLib and Mathlib, never PolyFun or other PolyFunFrontier modules.
  Their `-- frontier:` comment names the cslib-frontier module they extend. Once the pin includes
  them, delete the staged declarations.

## What is here

| Module | Content |
|---|---|
| `PFunctor/Free/DecisionTree` | Boolean decision trees are the free programs of `monomial ι Bool`; evaluation is the fold that answers queries from the input, and depth is the total roll bound |
| `PFunctor/Free/DecisionTree/LowerBound` | cslib-frontier's decision-tree lower bounds for free programs: a program computing the parity of `n` bits has no total roll bound below `n`, and the sensitivity and restricted-parity bounds |
| `PFunctor/Free/Cost/QueryCount` | cslib-frontier's query budget `OracleComp.IsCostBounded` is PolyFun's natural-number charge bound on the same free programs (`OracleComp.isCostBounded_iff_isChargeBound`). A unit-cost budget is a total roll bound, a family of budgets is one vector charge bound, and `QueriesSatisfy` is `CallsIn`. An oracle PPT certificate bounds the external calls of its program as a charge bound, with polynomially long requests (`IsOraclePPTOn.exists_isChargeBound_and_callsIn`). [A regression](PolyFunFrontierTest/QueryCount.lean) proves cslib-frontier's demand laws from `Handler.isChargeBound_liftM_demand` and `_comp`. |
| `Realizability/MultiTape` | The `StepClass.multiTapePolyTime` representations are injective binary encodings. Frontier's deterministic polynomial-time functions supply its admissible maps, including pairing and both projections, sum injections and case analysis, case analysis that keeps a paired context (`IsDistributive`), and mapping, sequencing and wrapping of optional values. Sizes are encoding lengths, polynomial along admissible maps, in the components of a pair, and for the payload of a sum or optional value in the whole value (`StepClass.IsPolySize`). The identity lens is admissible once the position of an index can be read off in polynomial time (`Lens.isAdmissible_id_multiTapePolyTime`), which is the tag test of `PolyRun.call`. The same condition makes a represented interface tagged, an object of `RepresentedInterface multiTapePolyTime` (`InterfaceBoundary.isTagged_multiTapePolyTime`). |
| `Realizability/MultiTape/Loop` | Framed lists, unary numbers and binary numbers are list and count representations for the loops `PolyRun.foldlM`, `PolyRun.findSomeM?` and `PolyRun.iterateM` (`StepClass.isListRep_encList`, `StepClass.isNatRep_encUnary`, `StepClass.isNatRep_encNat`). Their case analyses come from Frontier's rules for the optional head and the tail of a framed list, for equality and subtraction of unary numbers, and for comparison and subtraction of binary numbers. A unary count is its own size (`StepClass.size_encUnary`), so its steps left are a rank of `PolyRun.iterateM`. The case analysis of an optional result that a search takes is admissible (`StepClass.optionCases_mem_multiTapePolyTime`). A counted loop of coin flips and a search through a framed list by coin flips, both certified by `PolyRun.isPPTOn`, are in [the loop regression](PolyFunFrontierTest/Loop.lean). |
| `Realizability/Adequacy` | A `PolyRun` on every input against a strict PPT handler is `IsPPTOn` for the handled program it implements (`PolyRun.isPPTOn`), and a `PolyRun` on a set of inputs is `IsPPTOn` on the subtype of that set (`PolyRun.isPPTOn_subtype`). The proof runs the machine as a bounded loop of one step against the handler, clocked by a polynomial bound on the rounds. The same handler hypothesis bounds the results of a call, which gives the hypothesis `out_le` of `PolyRun.call` (`PolyRun.exists_size_answer_le_of_isPPTOn`). A handler built from finitely many strict PPT procedures, selected by a polynomial-time tag on the position, satisfies that theorem's handler hypothesis (`Handler.isPPTOn_of_finite_cases`). |
| `Realizability/Adequacy/Derivation` | A derivation of `IsPolyRealizableOn` or `IsPolyRealizableWithSilentOn` on every input at `StepClass.multiTapePolyTime`, against a handler with the certificate of `PolyRun.isPPTOn`, gives `IsPPTOn` of the user's program handled by the user's handler (`IsPolyRealizableOn.isPPTOn`, `IsPolyRealizableWithSilentOn.isPPTOn`) and one machine realization of it (`IsPolyRealizableOn.machineRealization`, `IsPolyRealizableWithSilentOn.machineRealization`). `Boundary.withSilent` gives the encodings of the silent summand `p + y`. The map that reads the position of an answer index gives the tag test of `p + y` and the admissibility of `Lens.inl`. The certificate of the handler gives the certificate of `handler.sum Handler.silent` (`Handler.isPPTOn_sum_silent`). `IsPolyRealizableWithSilentOn.foldlM_multiTapePolyTime`, `findSomeM?_multiTapePolyTime` and `iterateM_multiTapePolyTime` are the loops with no calls of their own over framed lists and unary counts. `IsPolyRealizableWithSilentOn.sampleBits_multiTapePolyTime` derives a word of a unary number of bits, each drawn by a coin program. `IsPolyRealizableWithSilentOn.substitute_multiTapePolyTime` derives a program with a free handler substituted for its requests, from derivations of the program, without silent calls, and of the implementation family, through `IsPolyRealizableWithSilentOn.substitute`. A three-call program over an inductive type of requests, a search whose step makes one call and a counted loop of coin flips, all derived step by step, are in [the derivation regression](PolyFunFrontierTest/Derivation.lean). |
| `Realizability/Adequacy/Sigma` | Polynomial runs over an interface `P` presented by finitely many kinds of request: an equivalence `e` from the indexed sum of one monomial per kind to `P`, which is an inductive type of requests or the indexed sum itself through `PFunctor.Equiv.refl`. Over the indexed sum, `Handler.sigma` answers each kind with its procedure. Strict PPT procedures give its handler certificate of `PolyRun.isPPTOn` (`Handler.isPPTOn_sigma`) and the polynomial-time maps that calls use (`SigmaAccess.of_isPPTOn`), at the encodings that frame the kind before the payload and the request before the answer. `SigmaAccess.of_equiv` carries them to any handler of `P` that answers each request with the law of the procedure of its kind. A call of one kind needs only a polynomial-time payload map and a polynomial-time map on the input and the typed answer (`PolyRun.handledCall`, one round), and is a step of a derivation on every domain (`isPolyRealizableOn_handledCall`, `isPolyRealizableWithSilentOn_handledCall`). The answer map of a call of one kind on the answer indices of `P + y`, which a call rule over `P + y` takes, runs in polynomial time at the silent encoding (`SigmaAccess.exists_answer_silent`). |
| `Realizability/Adequacy/Oracle` | Adequacy over cslib-frontier's word oracle interface: a `PolyRun` on every input that draws fair bits and reads a bounded prefix of each reply is `IsOraclePPTOn` for the program it implements (`PolyRun.isOraclePPTOn`). Its step makes one bounded query per call, with a branch for each of the finitely many operations. |
| `Realizability/Adequacy/OracleDerivation` | Oracle adequacy along a lens. A `PolyRun` on every input over any interface, relabelled along a lens into the word oracle, is `IsOraclePPTOn` for the relabelled program when the lens is admissible into the standard boundary `wordBoundary`, pulls back only answers the run covers, reads a polynomial prefix of each reply (`Lens.ReadsReplyPrefix`), and makes the program's draws fair bits (`PolyRun.isOraclePPTOn_mapLens`). A derivation with silent calls gives the same certificate for the program as written (`IsPolyRealizableWithSilentOn.isOraclePPTOn_mapLens`): the silent calls become fair bits that the run discards, which change nothing against any oracle. A program over the word oracle under replies bounded by a polynomial-time function of their call is the case of the lens that cuts each reply to that bound (`IsPolyRealizableWithSilentOn.isOraclePPTOn_of_replyBounded`). A hash chain of a unary number of calls, derived by the counted loop rule, is in [the oracle derivation regression](PolyFunFrontierTest/OracleDerivation.lean). |
| `Realizability/Adequacy/OracleClock` | The clocked oracle interface `clockedOracle`: fair coins, and calls that name how many reply bits they read. The budget sits in the call because a clocked machine reads replies up to a clock that grows with the input. `clockLens` relabels a clocked program into the word oracle, a coin as the fair draw of `ProbComp.uniform Bool` and a reply cut to its call's budget. It has the four properties of oracle adequacy along a lens from the standard boundary `clockBoundary` under `clockAllows` (`clockLens_isAdmissible`, `clockLens_readsReplyPrefix`, `clockAllows_clockLens`, `clockLens_mem_fairPositions`). `coinCallLens` relabels into the word oracle with an operation `none` added instead, a coin as the request `(none, [])`, so the relabelled program draws no coins (`callsIn_mapLens_coinCallLens`). Against `coinOracle oracle`, which answers `none` with a fair bit, it runs as the program relabelled along `clockLens` against `oracle` (`runWith_coinOracle_mapLens_coinCallLens`). |
| `Realizability/Adequacy/OracleCodec` | Typed oracles through cslib-frontier codecs. `Lens.ofCodec c cap dec` sends a query to its request and decodes the first `cap q` bits of a reply; cslib-frontier's `OracleCodec.toWord` is the relabelling along it (`OracleCodec.toWord_eq_mapLens`). The lens is admissible from the typed boundary `typedBoundary` given the premises of cslib-frontier's `IsOraclePPTOn.queryWord`, so a program derived over its typed interface is `IsOraclePPTOn` once lowered (`IsPolyRealizableWithSilentOn.isOraclePPTOn_ofCodec`), with replies of any query-dependent type. Against the codec's word oracle the lowered program runs as the typed one (`runWith_wordOracle_mapLens_ofCodec`). A typed hash chain whose reply to a word is a word no longer than it is in [the codec regression](PolyFunFrontierTest/OracleCodec.lean). |
| `Realizability/Adequacy/OracleConverse` | The converse of oracle adequacy. cslib-frontier's clocked loop of finite steps (`finiteRunFrom_take_runOracle`), written over `clockedOracle`, is derived: one step on the configurations within the space bound (`isPolyRealizableOn_clockStep`), and the loop by the counted loop rule (`isPolyRealizableWithSilentOn_clockRun`). Relabelled along `clockLens` it is the machine's run (`mapLens_clockRun`). So every `IsOraclePPTOn` program has the interaction law of a derivation over the clocked interface (`exists_clockedDerivation_of_isOraclePPTOn`), and of a polynomial run with the premises of `PolyRun.isOraclePPTOn` (`exists_polyRun_of_isOraclePPTOn`). It also has an oracle PPT representative that asks the operation `none` for its coins (`exists_coinRequests_of_isOraclePPTOn`). [The converse regression](PolyFunFrontierTest/OracleConverse.lean) composes the converse with forward adequacy, and takes the representative of a hash chain. |
| `ToCslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Sigma` | Staged for cslib-frontier: under `encSigma`, pairing a value with a fixed index and reading the second component at a fixed index (`untag`) run in polynomial time. |
| `IPFunctor/Scoped/PolyTime` | Every fixed binary expression built from Boolean truth tables denotes a polynomial-time map on two encoded words. The one-time pad uses pointwise XOR and a nested expression that reuses the key. |
| `PFunctor/Free/Realization` | `MachineRealization.ofIsPPTOn` chooses one finite-control probabilistic machine whose output agrees with the handler fold and whose polynomial clock bounds every supported run on every input word. It takes any `IsPPTOn` proof of the handler fold, such as one from `PolyRun.isPPTOn` or from a derivation. Against a handler that answers the coin with a fair bit, PolyFun's word of bits `FreeM.sampleBits` is cslib-frontier's fair-word sampler (`FreeM.liftM_sampleBits`). The module docstring lists the lemmas that unfold a handled program into a plain cslib-frontier program, which `ppt` or cslib-frontier's certificates close, and says which programs need derivations instead. |
| `IPFunctor/Scoped/CostD/Realization` | A fixed first-order term of the cost language D, run through a handler that is strict PPT at the operations the term calls, is strict PPT when its primitives are computable in deterministic polynomial time, its cost over the answers the handler can give (the ticks plus the call charges) is polynomial, each count is at most the length of its encoding or a step costs at least one, its prices cover the length of what each primitive it applies produces, and its call charges cover the length of each answer the handler can give, up to constants (`isPPTOn_den_of_costUnder_le`). Primitives and calls take and return the data of first-order arities, encoded from the encodings of the ground codes by `encProd` and `encSum`, the product and sum of `StepClass.multiTapePolyTime`, and `encUnit`, the unit of the leaf representation (`encData`). The counter's encoding is any representation of counts. In unary the length of a count bounds the rounds of a loop; in binary only the step price does, and then, by an argument about the statement rather than a theorem, the result cannot depend on the counter, since `.nat` has no eliminator but `iter` and a loop over the counter costs at least the count. The proof is `Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` at `StepClass.multiTapePolyTime`, over the finitely many operations the term calls, whose per-operation handler certificates give the certificate of the restricted signature (`SigmaAccess.of_isPPTOn`). In [the compile regression](PolyFunFrontierTest/CostDCompile.lean), a copying loop with free steps, a loop that calls once in every round, handled by a fair coin, and a loop that appends to its state meet every hypothesis with unary counters, reversal of the input word meets them with binary counters, and a doubling loop shows that the price hypothesis is needed. In [the arithmetic regression](PolyFunFrontierTest/CostDArith.lean), addition, subtraction and multiplication from `num × num`, priced by the binary lengths of the two numbers, meet every hypothesis with binary counters: applied to the two numbers of the input pair, as an addition of a product and a difference computed in the term, and under a `case` on a test for zero into `unit + unit`. A loop of Fibonacci steps meets them with unary counters. Exponentiation with a unary exponent runs in polynomial time and meets the other hypotheses, but fails the price hypothesis at the lengths of its arguments. An arrow between ground codes admissible at a constant time (`TimeRealizer`, ported from CatCrypt-core) is strict PPT under the same hypotheses (`TimeRealizer.isPPTOn`, `TimeAdm.isPPTOn`): its term, weakened behind a counter it ignores, meets them with unary counters and the constant bound. A family of such arrows, one term for each value of a parameter as in CatCrypt-core's polynomial-time families, is non-uniform: each member that meets the hypotheses has its own machine, and one machine for the family needs one term that reads the parameter as its counter. [The time-admissibility regression](PolyFunFrontierTest/CostDTimeAdm.lean) certifies an arrow that applies a primitive and the composite that `TimeRealizer.bind` builds from it, and shows that the one loop `iter n (λ s. s) x` over its counter is strict PPT with unary counters. An arrow admissible at a grade in the size of its input (`GradedRealizer`, with data sized by the length of its encoding, `encSize`) is strict PPT under the same hypotheses when the time of its grade is polynomially bounded (`GradedRealizer.isPPTOn`, `GradedTimeAdm.isPPTOn`). Its results then grow with its input instead of being bounded by a constant. Composite grades of polynomial grades are polynomial (`SizeGrade.polynomiallyBounded_add_time`, `SizeGrade.polynomiallyBounded_add_size`), and encoded lengths meet the size condition of the coproduct law (`isSumSize_encSize`). [The graded regression](PolyFunFrontierTest/CostDGradedTimeAdm.lean) certifies doubling a word, whose results are not bounded by a constant, and doubling twice at the grade of the law of sequencing. |

Installing a handler can change how the same source branches. In the regression below, the source
asks for a bit and asks again only on true. On the tape `[false, true, false, true]`, a handler that
reads one bit per request returns false with three bits left. Installing a handler that reads two
bits and returns the second makes the same source return true with an empty tape.
`IsPolyRealizableWithSilentOn.substitute_multiTapePolyTime` derives the installed source from a
derivation of the source over the answers the installed handler can give and a derivation of the
installed handler, which makes two calls. Under fair coins, `consecutive_isPPTOn` concludes that the
complete branch is strict PPT, and `consecutiveMachine_output` identifies the machine’s output law
with the original program run through the composite handler. [Handler substitution
regressions](PolyFunFrontierTest/Realization.lean)

## Certifying a handled program

A family of handled programs `fun a => (program a).liftM handler` is shown strict PPT by one of two
routes. When the program only binds, maps and makes calls, and the handler answers each call with a
procedure that has an `IsPPTOn` certificate, unfold the handler's fold (`FreeM.liftM_bind`,
`FreeM.liftM_map`, `FreeM.liftM_pure`, `FreeM.liftM_lift'` and the handler's own equations) and the
program's definitions. The goal becomes a plain cslib-frontier program, which cslib-frontier's `ppt`
tactic or its own certificates close. The derivations of `IsPolyRealizableOn` and
`IsPolyRealizableWithSilentOn` cover programs that the unfolding does not reduce to a plain program
that `ppt` certifies, such as loops whose state an invariant bounds and searches whose step makes a
call, and give statements for any step class. `MachineRealization.ofIsPPTOn` chooses a machine from
the result of either route. The three-call program of [the derivation
regression](PolyFunFrontierTest/Derivation.lean) is certified both ways.

## Building

The package uses cslib-frontier's Lean toolchain and its CSLib and Mathlib commits. The PolyFun
modules it imports compile on those pins. Warnings are errors in PolyFunFrontier's own modules.

```bash
cd PolyFunFrontier
lake exe cache get                          # Mathlib's cache; CSLib and cslib-frontier build from source
python3 scripts/check-pins.py               # Python 3.11 or newer
lake build PolyFunFrontier PolyFunFrontierTest

# The test library is a glob. The sweep imports each test module by name.
tests=$(find PolyFunFrontierTest -name '*.lean') || exit 1
if [[ -z "$tests" ]]; then
  echo 'No Frontier test modules found' >&2
  exit 1
fi
roots=(--root PolyFunFrontier)
while IFS= read -r file; do
  module=${file%.lean}
  roots+=(--root "${module//\//.}")
done <<< "$tests"
lake exe polyfun-axiomsweep "${roots[@]}" --check
```

Work on this package in its own git worktree. Its path dependency on `..` builds PolyFun into the
repository's `.lake/build`, on cslib-frontier's toolchain. In one checkout, the root build and this
one would keep replacing each other's outputs. The dependency is inside
the repository, so a fresh clone still builds.

Do not use cslib-frontier's own `.olean` cache: Lean trusts downloaded `.olean` files without
re-checking them in the kernel.

## Moving the pins

cslib-frontier publishes no tags, so it is pinned by full commit, and the CSLib and Mathlib pins
must equal the ones that commit records. `scripts/bump.sh <commit>` moves all of them and the
toolchain together and updates only those packages. The pin check verifies the local PolyFun
parent and the source and revision of every Git dependency in cslib-frontier’s lockfile.

If a bump or a PolyFun change breaks this package, first look for a change that compiles on both
toolchains. Otherwise keep the last commit that builds until PolyFun's next toolchain bump.
