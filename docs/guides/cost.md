# Interaction cost

This guide covers how PolyFun accounts for the use of an interface: how many calls a program
makes, of which kinds, and at what price. It is about interaction with an interface, not about
the running time of a machine; [realizability](realizability.md) covers backend-relative time.
Pure Lean code between calls is free, so a cost is a function of the program's interaction tree,
and no statement needs the cost of a Lean function.

## Charges

A **charge** prices the calls of an interface `P` in a cost type `ω`: a call at position `a`
costs `c a`. A charge is a plain function `c : P.A → ω`, paid when the call is made, before the
answer arrives. Cost types are Mathlib's ordered additive monoids, so the same API covers:

- call counts in `ℕ`;
- per-kind counts in `K → ℕ` or `K →₀ ℕ`;
- weights in `ℕ∞`, `ℝ≥0∞` or `ℤ`;
- records of counters, ordered componentwise.

As a polynomial map, a charge is a lens into the constant polynomial `C ω`, namely `Lens.toConst c`
(`PolyFun/PFunctor/Charge.lean`). Pulling a charge back along a lens is lens composition, and the
charge on a sum of interfaces is the copairing `Sum.elim c d`. Intrinsic costs such as ticks need
no new construction: a tick is a call to `PFunctor.linear ω` charged by `id`. A charge read off
events, `e : P.Idx → ω`, prices a call together with its answer, and `TraceList.charge e` extends
it additively to event traces.

## Budgets on free programs

`x.IsChargeBound c B s` (`PolyFun/PFunctor/Free/Cost.lean`) says that, starting with `s` spent,
every call of `x : FreeM P α` keeps the amount spent at most `B`, and so does every leaf. It is
the fold of `OpSpec.budget c B`, whose carrier is a predicate on the amount spent, so a call at
`a` asks `s + c a ≤ B` and continues from `s + c a`. No subtraction or existential is involved,
and natural-number and vector budgets reduce to linear arithmetic. `simp` decides the budget of a
concrete `do` program.

A call whose answer type is empty is still charged. A run that reaches such a call never
completes, but the call is still made.

Indexed programs keep their natural-number `IsChargeBound` on what remains
(`PolyFun/IPFunctor/Free/Bound.lean`), the indexed counterpart of
`isChargeBound_iff_isRollBound_nat` below.

### Relation to roll bounds

`IsRollBound x b canRoll cost` (`PolyFun/PFunctor/Bound.lean`) is the general budget automaton:
an arbitrary state, an admission test and an update, read off each call position. It is also a
fold, of `OpSpec.roll canRoll cost` (`isRollBound_iff_wpFold`).

- A charge bound is the additive instance whose state is the amount spent, plus a check at each
  leaf (`isChargeBound_iff_isRollBound`, in canonically ordered monoids).
- With natural-number charges it is the subtractive budget on what remains, which VCVio's
  `IsQueryBound` family uses (`isChargeBound_iff_isRollBound_nat`).
  `isChargeBound_iff_isRollBound_orderedSub` is the same for vectors and pairs. cslib-frontier's
  query budget `OracleComp.IsCostBounded` is this budget on the same free programs; in
  [`PolyFunFrontier`](../../PolyFunFrontier/README.md), `OracleComp.isCostBounded_iff_isChargeBound`
  identifies the two.
- Unit charges give `IsTotalRollBound` (`isChargeBound_one_iff_isTotalRollBound`).

Roll bounds also express protocols that are not additive, such as "never call `b` after `a`".
Charge bounds trade that generality for the additive laws below. Sequencing and the relation to
roll bounds need a canonically ordered cost type, in which `a ≤ a + b`; the other laws need only an
ordered additive monoid.

### Restricted answers

A handler may return only some answers to a call, for example those in the support of a sampled
distribution. The continuations at the other answers never run, so they need no budget. Both
automata take a relation `allows : (a : P.A) → P.B a → Prop` for this, as `demonicUnder` restricts
the demonic reading:

- `IsRollBoundUnder` and `IsChargeBoundUnder` are the folds of `OpSpec.rollUnder` and
  `OpSpec.budgetUnder`, which constrain only the continuations at allowed answers.
- With every answer allowed they are `IsRollBound` and `IsChargeBound` (`isRollBoundUnder_true_iff`,
  `isChargeBoundUnder_true_iff`), and both hold under every restriction (`IsRollBound.under`,
  `IsChargeBound.under`). Allowing fewer answers keeps either bound (`mono_allows`).
- A restricted charge bound is a restricted roll bound whose state is the amount spent
  (`isChargeBoundUnder_iff_isRollBoundUnder`).
- Restriction is also a lens. `P.restrict allows` keeps only the allowed answers, and
  `x.restrict allows` relabels `x` along the inclusion (`PolyFun/PFunctor/Free/Restrict.lean`). A
  restricted bound is the plain bound of the restricted program (`isChargeBoundUnder_iff_restrict`,
  `isRollBoundUnder_iff_restrict`), through `wpFold_mapLens`, which reads any fold over a
  relabelled program as a fold over the original. `restrict_pure` and `restrict_bind` compute the
  restriction, and `support_restrict`, `canReturn_restrict_iff` and `allOutputs_restrict_iff` read
  the returns of the restricted program as the returns along allowed answers.
- Sequencing takes a demonic postcondition on the results the first program can return along
  allowed answers (`IsChargeBoundUnder.bind_of_le`). Conversely, in a canonically ordered cost type,
  a bound on `x >>= f` bounds `x` (`IsChargeBoundUnder.of_bind_left`), and `f a` at every result
  `a` in `x.reachableUnder allows` (`IsChargeBoundUnder.of_bind_right_of_mem_reachableUnder`), both
  in `PolyFun/PFunctor/Free/Cost/Support.lean`. In `PolyFun/PFunctor/Free/Cost/Demonic.lean`, the
  bound on `f a` at those results is a demonic postcondition on `x`
  (`IsChargeBoundUnder.wpFold_demonicUnder_bind`). Demonic postconditions combine by conjunction
  (`wpFold_demonicUnder_and`, in `PolyFun/PFunctor/Free/WP.lean`), so a budget threads a demonic
  postcondition through a sequence (`IsChargeBoundUnder.wpFold_demonicUnder_bind_of`). A free
  handler transfers a restricted bound when each implementation returns only allowed source answers
  along the target's allowed answers (`IsChargeBoundUnder.liftM`).

## Worst-case cost

`cost c x` (`PolyFun/PFunctor/Free/Cost/Value.lean`) is the worst-case cost of `x`: the fold of
`OpSpec.charge c`, which reads a call at `a` as `c a` followed by its worst continuation, with zero
leaves. It lives in a complete lattice such as `ℕ∞`, `ℝ≥0∞` or `ι → ℕ∞`. `costWith c x k` adds a
leaf cost `k`, which makes sequencing exact.

| Reading | Definition | Cost types |
|---|---|---|
| Budget | `x.IsChargeBound c B s` | any ordered additive monoid |
| Worst-case cost | `cost c x`, `costWith c x k` | complete lattices such as `ℕ∞` |

The two readings agree in canonically ordered monoids:

- `isChargeBound_of_cost_le` holds in general;
- `cost_le_of_isChargeBound` needs addition to distribute over nonempty suprema (`AddSupDistrib`,
  which holds for `ℕ∞` and pointwise, and for `ℝ≥0∞` once `ToCslib.Data.ENNReal.AddSupDistrib` is
  imported);
- `isChargeBound_iff_cost_natCast_le` reads a natural-number budget as a bound in `ℕ∞`, and
  `isChargeBoundUnder_iff_costUnder_natCast_le` reads one along allowed answers as a bound on
  `costUnder`.

A natural-number charge `χ` enters through its cast, `cost (fun a => (χ a : ℕ∞)) x`. Programs related
by the relational lift `FreeRel` have the same cost at any charge (`FreeRel.cost_eq`, in
`PolyFun/PFunctor/Free/WP/Cost.lean`).

Over restricted answers, `costUnder c allows x` is the fold of `OpSpec.chargeUnder c allows`,
which takes the worst continuation over the allowed answers only. It is `cost` when every answer
is allowed (`costUnder_true`) and at most `cost` in general (`costUnder_le_cost`). When addition
distributes over suprema, a restricted budget is a bound on `costUnder`
(`isChargeBoundUnder_iff_costUnder_le`). The restricted cost is the cost of the restricted program
(`costUnder_eq_cost_restrict`), and sequencing charges the continuation only at results satisfying
a demonic invariant (`costUnder_bind_le_of_wpFold`; `cost_bind_le_of_wpFold` and
`IsChargeBound.bind_of_wpFold` without restriction). Conversely, at every result the program can
return along allowed answers, the continuation costs at most the sequence
(`wpFold_demonicUnder_costUnder_le_bind`). Through a handler whose implementations
return only allowed source answers along the target's allowed answers, each call costs the
restricted worst case of its implementation (`costUnder_liftM_le`). Along a lens, the restricted
cost of the relabelled program is the restricted cost of the original with the charge pulled back
and, at each source call, the answers that come from an allowed target answer
(`costUnder_mapLens`).

## Completed paths

`Path.charge c x p` (`PolyFun/PFunctor/Free/Path/Charge.lean`) is the total charge along a
completed path `p` through `x`: the cost of one run, once every answer is fixed. It is the
additive valuation of the path's event trace (`charge_eq_traceList_charge`), and it generalizes
`Path.length` (`length_eq_charge_one`).

- A budget bounds every completed path (`charge_le_of_isChargeBound`), and so does the worst-case
  cost (`charge_le_cost`). When every reachable call has an answer and addition distributes over
  suprema (`AddSupDistrib`), the worst-case cost is the supremum of the path charges
  (`cost_eq_iSup_charge`).
- The converse needs every reachable call to have an answer (`isChargeBound_of_forall_charge_le`,
  under `ProgramProgress`): a call with no answers ends no completed path but is still charged.
- With signed weights the readings differ even then: a prefix may overspend a budget that every
  completed path respects. So the completed-path reading has its own calculus, valid in any
  ordered cost type.

A fixed oracle answers each occurrence of an operation the same way. In
`PolyFun.PFunctor.Free.Query`, `countQueries_toQueryProgram` identifies CSLib’s query count with
the length of the path selected by that oracle. `queryUpperBound_of_isTotalRollBound` turns a
monotone total roll bound for an input family into a CSLib query upper bound. The converse can
fail. A program that asks the same Boolean question twice and asks a third time if the answers
differ takes exactly two steps for every fixed oracle. Its tree admits a three-step path.

In a canonical order, each visited request costs at most the path charge
(`Path.le_charge_of_mem_positions`). If a run under a section `f` costs at most `b`, a second
section that agrees with `f` on every request priced at most `b` selects the same path
(`Path.ofHandler_eq_of_agree_of_charge_le`). For a lower bound, find requests where changing
just that answer changes the output. With commutative addition the run under `f` pays at least
the sum of their prices, counting each request once (`Path.sum_le_charge_of_sensitive`).
The [flag and number example](../../PolyFunTest/PFunctor/Free/Sections.lean) returns a number
when a flag is set and zero otherwise. If the flag is set and the number is nonzero, any correct
program must read both. Some run returning zero must also read both. Of the two first visits,
take the later one. Change only that reply, clearing the flag or setting the number to zero.
The program must still reach that request. This works for any nonempty set of visited requests
(`Path.exists_mem_preserving_visits`). `Path.sum_le_charge_of_subset_positions` adds the
prices of the requests that the second run must visit.

An odd count can force all the visits even when no single input is sensitive to every bit.
Assign each input bit a request. Changing that bit may change the answer to its request
alone. If acceptance depends only on the path and an odd number of bit strings are accepted,
some accepting run visits every assigned request
(`Path.exists_forall_mem_positions_of_odd_card`). Otherwise one could choose an unread bit
from each path and flip it to pair up the accepted strings. The path, hence the choice of bit,
would stay the same. For example, `x && (y || z)` accepts three inputs. Every program computing
it must read all three bits on some accepting run. See
[the three-bit example](../../PolyFunTest/PFunctor/Free/Parity.lean).

The calculus:

- `Path.splitBind` splits a path through `x >>= f` into a path through `x` and one through the
  continuation at its output, and `Path.joinBind` is its inverse (`splitBind_joinBind`,
  `joinBind_splitBind`). The charge adds (`charge_splitBind`, `charge_joinBind`).
  The path a fixed answer selector picks through `x >>= f` joins the paths it picks through `x`
  and through the continuation at that path's output (`Path.ofHandler_bind`).
- If every path through entry `i` costs `B i`, every path through `Vector.ofFnM f` costs
  `(List.ofFn B).sum` (`Path.charge_ofFnM`). This counts repeated requests in index order,
  even for noncommutative costs. For a vector of single reads, `Path.charge_lift` supplies
  the premise.
- Paths pull back along lenses and leaf maps (`charge_pullMapLens`, `charge_pullMap`); along a
  lens whose charges agree up to an additive map, the charge is that map applied
  (`charge_mapLens_eq_map`).
- A path through a program simulated by a free handler refines to a path through the source with
  the same output, when each implementation stays within its call's charge on every completed
  path (`exists_path_liftM`, `charge_liftM_le_of_forall`), also for bounds on the paths whose
  output satisfies a predicate such as success (`charge_liftM_le_of_forall_output`). Exactly, the
  paths through a simulated program are the source paths together with a path through each call's
  implementation returning the answer taken (`exists_path_liftM_iff`, with `Demand`).
- With subsingleton answers there is at most one completed path. An answer selector supplies
  one, so it suffices to bound its charge (`forall_charge_le_iff_ofHandler`).
- A program relabelled into a common interface, followed by relabelled continuations, has every
  path within the sum of the two path budgets (`charge_bind_mapLens_le`), over any presentation of
  the common interface. Each of its paths splits into a path through the program and one through
  the continuation at its output (`exists_charge_bind_mapLens`, `exists_output_bind_mapLens`), so
  the continuation's budget is needed only at reachable outputs
  (`charge_bind_mapLens_le_of_output`).
- Charges of sums and coordinates distribute (`charge_finsetSum`, `charge_apply`), and
  `withPathCharge c x` runs `x` and returns the charge of the path taken, generalizing
  `withPathLength`.

**Node weights.** A charge that depends on the node rather than the operation is a decoration:
`Path.chargeDec` sums the weights a `Decoration (fun _ => ω)` puts on the nodes along a path. It
generalizes `Path.charge` through `Decoration.ofCharge` (`chargeDec_ofCharge`), and node weights
at most `bound` (`Decoration.AllLE`) bound it by `length • bound` (`chargeDec_le_length_nsmul`).

**Non-additive valuations.** Some costs are not additive under sequencing.
`TraceList.freshCharge w K t` (`PolyFun/PFunctor/Charge.lean`) charges each position of `t`
outside `K` once, however often it is called. With commutative addition and a canonical preorder,
this charge is subadditive under concatenation (`freshCharge_mul_le`), at most the additive charge
(`freshCharge_le_charge`), and antitone in the set of known positions (`freshCharge_antitone`).

### Observing a budget

Suppose a program makes private calls, whose answers it draws itself, and public calls, which its
environment answers. `draw.scripted fallback` runs both: it draws the private answers and reads each
public answer from the next row of a script. A row is a full reply function, and each call uses up
one row, so a repeated request can receive a different reply. Once the script is empty, `fallback`
answers. The meter of `withCharge` ([lenses and handlers](#lenses-and-handlers)) records what the
program spends.

`FreeM.isChargeBoundUnder_iff_scripted` says that this meter determines the budget: the program
stays within `B` along the answers its draws can give exactly when every possible run, on every
script, ends with at most `B` spent. If the draws can give every answer, this is the full charge
bound (`FreeM.isChargeBound_iff_scripted`). Both laws need every private call the program reaches to
have an answer its draw can give, because a run that gets stuck returns no meter.
`FreeM.Path.exists_canReturn_scripted` gives a script for every completed path whose private answers
can be drawn.

Budgets therefore pass along observations. Suppose the first of two programs meets this condition
and each of its possible results, on every script, is a possible result of the second. Then the
first stays within every budget of the second, even when their private interfaces are unrelated
(`FreeM.IsChargeBoundUnder.of_scripted`, `FreeM.IsChargeBound.of_scripted`). The results compared
include the final meter. Agreement of the returned values alone does not bound the cost.

## Accounting boundary

A charge bound is a bound on interface use, relative to an accounting boundary. It charges the
calls a program makes and nothing else. At this layer the following are free:

- the code between calls, including any view or encoding of the input;
- the answers, and whatever handler, oracle or machine produces them;
- handler state, and the cost of reading or updating it.

Each free component is bounded one layer down: by a costed handler into the next interface,
by a machine that refines the program, or by a polynomial run, which bounds the rounds and the
space of a machine with admissible steps. A bound is useful only together with a statement of which layer picks up what this one
leaves free.

### Bounds as contracts

A bound presented as a resource contract needs more than the laws of this guide:

- **No refunds.** Adding a cost never decreases it. With negative prices, a program can be padded
  with refund calls to meet any budget. Signed prices belong inside potential and completed-path
  arguments, not in contracts.
- **Finitely many kinds.** With `K → ℕ` and infinite `K`, a pointwise budget does not bound total
  use: one call to each of many kinds meets a budget of `1` per kind. Use `K →₀ ℕ`, or `[Finite K]`.
- **The usual order and addition.** A reversed order, or a max-based addition, makes `≤ B` mean
  something else: under the reversed order every program meets the budget `0`, and with `max` as
  addition a budget bounds only the largest price (both tested in
  `PolyFunTest/PFunctor/Charge/Basic.lean`).
- **Availability stated separately.** A call with no answers can fit within its budget if the
  budget covers its charge. To require an answer at every reachable call, add `ProgramProgress`
  (`programProgress_of_nonempty`) or a separate availability predicate.

### Counting contracts

`CountCost ω` (`PolyFun/PFunctor/Free/Cost/Count.lean`) is a structure on the cost type that
excludes the hazards behind the first three requirements. It supplies an additive map `count`
from `ω` into finitely supported natural-number counts, one count per kind. The map preserves and
reflects the partial order of `ω`, so it is injective (`count_injective`). So `ω` has the addition
and the order of a submonoid of natural-number counts.

- Instances cover `ℕ`, `K →₀ ℕ` for any `K`, `K → ℕ` for finite `K`, and pairs of counting cost
  types, whose kinds are the kinds of both components. Pointwise counts are a counting cost type
  exactly over finitely many kinds (`nonempty_countCost_pi_iff`).
- In a counting cost type, adding a cost never decreases it (`CountCost.le_self_add`). A sum of
  two costs is `0` only when both costs are `0` (`CountCost.add_eq_zero`). These two
  properties are weaker than Mathlib's `CanonicallyOrderedAdd`, which also asks that `a ≤ b` give
  some `c` with `b = a + c`. Neither class contains the other. `ℕ∞` is canonically ordered but not
  a counting cost type. `{n : ℕ // n ≠ 1}` is a counting cost type but not canonically ordered.
  The standard orders on `ℕ`, `K →₀ ℕ`, `K → ℕ` and products of these types are canonical.
  Many charge-bound results require `[CanonicallyOrderedAdd ω]`, for example
  `IsChargeBound.bind`, `isChargeBound_of_forall_charge_le` and the graded-monad instance for
  `Budgeted`. Generic code using both APIs needs both instances.
  The total of a cost, `CountCost.total`, is the `Finsupp.degree` of its counts. It is monotone
  (`total_le_total`) and zero only at zero (`total_eq_zero_iff`). Different counting instances
  can assign different totals for the same cost type and order. Whether `CountAtMost` holds
  agrees with `CostAtMost` for every such instance (`countAtMost_iff_costAtMost`).
- No hazard above is a counting cost type. Under any partial order, `ℤ`, and so signed weights,
  fails `add_eq_zero`. The reversed order fails `le_self_add`. Some nonzero cost is its
  own double (`1` under `max` addition, `⊤` in `ℕ∞`), so its total is zero, under any partial
  order. Pointwise counts over infinitely many kinds are excluded by `nonempty_countCost_pi_iff`.
  `PolyFunTest/PFunctor/Charge/Basic.lean` proves the other rejections next to their hazards.
  `PolyFunTest/PFunctor/Charge/Count.lean` rejects `ℕ∞`.

`MeasuredProgram.CountAtMost B` is the contract form of `CostAtMost B`. On every completed path
of every view's program, the count of each kind is at most its count in `B`. In a counting cost
type it is equivalent to `CostAtMost B` (`countAtMost_iff_costAtMost`), so the laws of
`CostAtMost` still apply (`CountAtMost.mono`, `CountAtMost.comp`, `CountAtMost.contramap`,
`countAtMost_ofFun`). Addition in a counting cost type is monotone (`CountCost.addLeftMono`,
`CountCost.addRightMono`), so `CountAtMost.comp` needs no further hypothesis.

- Every completed path makes at most `total B` calls of nonzero price
  (`CountAtMost.charge_indicator_le_total`). When every price is nonzero, this bounds the number
  of calls (`CountAtMost.length_le_total`). The proof compares the charges call by call
  (`Path.charge_mono`). The same bounds hold for one path whose charge is at most `B`
  (`Path.charge_indicator_le_total`, `Path.length_le_total`). So they also apply to
  `CostAtMost`, to `BudgetedProgram` and to a bound on every path of one program.
- Each cost has finitely supported counts. The type of kinds may be infinite, as may the
  type of operations. For example, random-oracle queries can range over an infinite domain.
- For a family whose kinds depend on a parameter, each member's budget has a finite total. The
  totals can still grow without bound: `n` kinds at count `1` each have total `n`. A uniform bound
  on the totals of the budgets bounds the calls of nonzero price on every completed path of every
  member.
- A measured program needs no separate availability conjunct. Its function `answer` inhabits
  every answer type, so `programProgress_of_nonempty` gives `ProgramProgress` for the program of
  every view.
- The contract bounds only the charges of the program's declared operations. The view, the
  answering function and the code between calls are not charged, and an operation of price `0` is
  free. So `ofFun f` meets the contract `0` for every `f`.

A definition stated with `CostAtMost` does not use a `[CountCost ω]` binder, and the
`unusedArguments` linter flags the binder. `CountAtMost` uses the instance. So a contract that
requires a counting cost type is stated with `CountAtMost`.

`PolyFunTest/PFunctor/Charge/Count.lean` checks the instances, an oracle on `ℕ`, the transfer
laws on a composite, coarse orders, per-kind counts and the family bound.

## Laws

**Sequencing.** `isChargeBound_bind_iff` and `cost c (x >>= f) = costWith c x fun a => cost c
(f a)` are exact: the continuation starts from the amount spent at each leaf. A call whose answer is
ignored, such as a tick, merges into what follows when it has an answer
(`isChargeBound_liftBind_const_iff`). `IsChargeBound.bind` adds budgets, `cost_bind_le` adds costs,
and `IsChargeBound.bind_of_le` lets the continuation start from any amount within a bound.
Conversely, a bound on `x >>= f` bounds `x` (`IsChargeBound.of_bind_left`), and in a canonically
ordered cost type the amount spent stays within the budget (`IsChargeBound.spent_le`).

**Reachable results** (`PolyFun/PFunctor/Free/Cost/Support.lean`). The continuation's budget is
needed only where `x` can return: `IsChargeBound.bind_support` and `cost_bind_le_support` take it
on the support `support x`. Conversely, a bound on `x >>= f` bounds `f a` at each such `a`
(`IsChargeBound.of_bind_right_of_mem_support`).
`x.CallsIn S` says every call of `x` is in `S`; then charges and handlers matter only on `S`
(`IsChargeBound.congr_charge`, `costWith_congr_charge`, `liftM_congr_of_callsIn`).
`x.MayCall a` says a call at `a` occurs in the tree, and the calls that occur form the least such
`S` (`callsIn_iff_forall_mayCall`, `callsIn_setOf_mayCall`).

**Monotonicity.** `IsChargeBound.mono`, `.mono_charge` and `.mono_spent`, and the same three for
`IsChargeBoundUnder` along allowed answers; `cost_mono` is tagged `@[gcongr]`.

**Changing the cost type.**

- Bounds push forward along monotone additive maps (`IsChargeBound.map`). A per-kind vector bound
  weighted by a linear form is a weighted bound.
- Bounds transfer both ways along additive order embeddings, such as `ℕ ↪ ℕ∞` or `ℕ ↪ ℝ≥0∞`
  (`isChargeBound_comp_iff`, `isChargeBound_natCast_iff`, and `isChargeBoundUnder_natCast_iff`
  along allowed answers).
- Pairs and families split componentwise (`isChargeBound_prod_iff`, `isChargeBound_pi_iff`), a
  family sums to a total (`IsChargeBound.sum`), and a bound holds in every coordinate of a constant
  family (`IsChargeBound.const`). Bounds on two charges add (`IsChargeBound.add`) and scale
  (`IsChargeBound.nsmul`). Per-index unit budgets are the subtractive per-index roll bound
  (`isChargeBound_single_iff_isRollBound`).

**Loops** (`PolyFun/PFunctor/Free/Cost/Loops.lean`). `forM`, `mapM`, `foldlM` and `forIn` stay
within the sum of their per-iteration budgets, or `xs.length • B` for a uniform budget `B`.
`Fin.mOfFn` stays within the sum of its members' budgets (`isChargeBound_mOfFn`).
`cost_forM_le` and `cost_forIn_le` are the value forms.

## Lenses and handlers

**Lenses.** At a source call `a`, the lens sends the call to `l.toFunA a` and maps each target
answer back to a source answer with `l.toFunB a`. Thus a source bound with the pulled-back charge
also bounds the relabelled program (`IsChargeBound.mapLens`). A lens can omit a costly source
branch, so relabelling can lower the worst-case cost (`cost_mapLens_le`). If `l.toFunB a` is
surjective at every source call, the charge bounds are equivalent (`isChargeBound_mapLens_iff`)
and the costs agree (`cost_mapLens_of_surjective`). The same argument transports roll bounds
and, under surjectivity, reflects them (`IsRollBound.mapLens`, `isRollBound_mapLens_iff`).

**Free handlers.** `Handler.WithinCharge h d c` (`PolyFun/PFunctor/Handler/Charge.lean`) says
that each implementation `h a` stays within `c a` under the target charge `d`. Simulating a
program within budget through such a handler stays within the same budget
(`IsChargeBound.liftM`). With a uniform step bound `k`, a program of `n` calls is simulated within
`n • k` (`IsChargeBound.liftM_nsmul`). Certificates hold for identity, lens and sum handlers, and
they compose (`WithinCharge.comp`). In value form, a simulated program costs at most the original
with each call charged the worst case of its implementation, `handlerCost` (`cost_liftM_le`).

**Stateful handlers.** For handlers into `StateT σ (FreeM Q)`, a step bound that holds from every
state gives the same transfer (`IsChargeBound.run_liftM`). If the bound holds only from the states
of an invariant that every call keeps, or only along allowed answers, use
`IsChargeBoundUnder.run_liftM`. `wpFold_demonicUnder_run_liftM` then gives the invariant at the
final state. When the step's target charge depends on the state, a potential pays for it: `Path.exists_run_liftM_amortized` bounds the target charge
of every completed path by the source charge plus the growth of the potential. A cache whose size
is the potential makes at most as many target calls as it grows. A handler that may pause
(`runUntil`, returning the pending call and its continuation) has a budget form
(`IsChargeBound.runUntil`, in a cancellative cost type such as `ℕ`), and every paused
continuation stays within the interrupted program's budget (`IsChargeBound.runUntil_paused`).

The budget form's potential has the opposite sign. It is nonnegative and pays by decreasing, so the
program's budget plus the initial potential is a target budget. A budget must bound every prefix
before the run starts. A nonnegative potential that decreases does this, while a growing potential
bounds the charge only by its final value. In a cost type with negation, such as `ℤ`, negating the
potential turns one step condition into the other.

All three transfers require the step bound from every handler state. A handler that meets it only
on reachable states needs a state type that excludes the unreachable ones.

**Handlers into any monad.**

- `h.withCharge c` keeps the amount spent as `StateT` state, and forgetting it recovers the
  handler (`fst_map_run_liftM_withCharge`). `h.withChargeW c` logs it in a writer instead, as
  writer tracing of the charge (`withChargeW_eq_withTraceBefore`, `fst_map_run_liftM_writerT`,
  `run_liftM_withChargeW_id`, `support_run_liftM_id_withChargeW`).
- On every possible result of a run of a program within budget `B`, the amount spent is at most
  `B` (`IsChargeBound.le_of_canReturn_run_liftM_withCharge`).
- That is an instance of resource growth (`IsChargeBound.le_of_canReturn_run_liftM`): if each call
  at `a` raises a measure of the handler state by at most `c a`, a program within budget `B`
  raises it by at most `B`. Counters, logs, caches and tables are such measures.
- A run through a deterministic handler returns the output and the charge of the one path that
  handler picks (`run_liftM_withCharge_id`): the instrumentation measures that path, not the
  program's worst case.
- The meters agree (`PolyFun/PFunctor/Handler/Meter.lean`). From a running total `t`, the state
  meter ends at `t` plus the writer's log (`run_liftM_withCharge`). A passive counter beside a
  stateful handler's state, added with `Stateful.extend`, ends at its starting value plus the log
  (`Stateful.run_extend_eq_withChargeW`). Charges are added on the right, so the laws hold for
  noncommutative charges.
- Charging commutes with monad morphisms. Post-composing the handler by `φ` commutes with each
  meter (`mapHom_liftM_withChargeW`, `run_liftM_mapTarget_withCharge`). Mapping a log along an
  additive hom `f` is charging by `f ∘ c` (`mapOutputHom_liftM_withChargeW`). The two writer
  morphisms behind these laws, `WriterT.mapOutputHom` and `WriterT.toStateTHom`, are in
  `PolyFun/Control/Monad/Hom/Writer.lean`.
- `h.withBudget c B` refuses any call that would overspend, and `h.withBudgetOr c B fallback`
  answers it with a fallback. On a program within budget neither intervenes
  (`run_liftM_withBudget_of_isChargeBound`, `run_liftM_withBudgetOr_of_isChargeBound`).

The upper-bound readings share one transfer principle: if each implementation is observed below the
spec of its call, the simulated program is observed below the program (`wpFold_liftM_le`).
`costWith_liftM_le` is an instance. The budget reading is its dual, which is why its transfer
lemmas are proved directly. Readings of one program compare the same way: a spec below a monotone
spec at every call folds below it (`wpFold_le_wpFold_of_le`). A larger charge therefore gives a
larger cost (`costWith_mono_charge`), and the fold of any spec below `OpSpec.charge c` at every
call is at most `costWith c`.

### Expected cost through a stateful handler

A handler can cache a result in its private state. A cold call might issue one target request,
while a warm call can reuse the answer for free. To price an adaptive client,
`OpSpec.statefulExpectedCharge K c` charges `c a s` before sampling the answer and next state
jointly from `K a s`. A call still incurs its charge when its answer measure is zero.

Use `FreeM.wpFold_expectedCharge_run` to replace a finite handler run with a fold over the
client. The price of each call is the expected charge of its implementation from the current
state. The theorem requires measurability of that price, the joint terminal law and the
terminal observation in the private state. For discrete private state,
`FreeM.wpFold_expectedCharge_run_le_of_discrete` lifts a per-call bound to the whole client.
A bound averaged over a fixed distribution of states can fail when the client chooses its next
call from earlier answers. For a setup cost shared across calls, use
`FreeM.wpFold_statefulExpectedCharge_le_of_potential` with an invariant preserved almost surely
and a measurable potential. See also the [measure fold](probability.md). Over an exact reading of
the target, `FreeM.wp_run_liftM_eq_wpFold` is the same replacement without the split into
charge and law ([program logic](program-logic.md#expectations-through-stateful-handlers)).

### Computing finite expected costs

A client flips a fair coin and pays for a second flip only after heads. At one unit per flip,
its expected cost is `1 + 1/2 = 3/2`. Import `PolyFun.PFunctor.Free.Measure.FiniteKernel` and
use `simp only [expected_cost]` together with the definitions of the program, its prices, and
its coin kernel. The rules reduce each flip to its immediate charge and the weighted costs of
its two continuations. Adding `reduceIte` and `Bool.false_eq_true` selects the branch taken after
each answer, and `norm_num` finishes the arithmetic.

To prove an upper bound for the same program, select the charge's `OpSpec.toUpperWPMonad`
locally and run `vcgen`. Use `simp only [wp_norm]` for the order on assertions, then
`OpSpec.toUpperWPMonad_wp` and `expected_cost` to evaluate the remaining expectation.
The [fair-coin regression](../../PolyFunTest/Do/ExpectedCost.lean) gives both proofs.

For a symbolic kernel, `expected_cost` leaves the integral over the answer and next state.
When the chosen request's answers and the state are finite with measurable singletons, rewrite
with `OpSpec.statefulExpectedCharge_eq_sum` to expose a finite table. Each entry uses its
actual mass, so the calculation also applies when the total mass is less than one.

### Expected cost of an unbounded client

`Resumption.expectedCharge K c tree post` takes the supremum of the expected charges of finite
truncations. A prefix earns `post` if it returns and zero terminal credit if it stops at a pending
request. This distinguishes two prices for the same infinite sequence of requests. If only the
first request costs one, the total is one. If every request costs one, the total is infinite under
a handler that always answers.

With countable answer spaces having measurable singletons, measurable prices, and measurable
terminal observations in the private state, `Resumption.expectedCharge_bind` prices a prefix
using the expected charge of its continuation as the terminal payoff. For a prefix embedded from
a finite program, `Resumption.expectedCharge_toResumption` then reduces the calculation to
`FreeM.wpFold`. The almost-sure invariant and local potential inequality used for a finite client
also bound a resumption through `Resumption.expectedCharge_le_of_potential`.

### Expected cost of retrying

A service can remember previous attempts. Suppose that after each failed attempt its state
still satisfies an invariant almost surely. If every state in the invariant has success
probability at least `p > 0` and per-attempt price at most `C`, then the expected cost from
such a state is at most `C / p`. `Retry.expectedCharge_tree_le_div` proves this bound for a
subprobability kernel. If the kernel returns an answer with total mass one,
`Retry.expectedCharge_tree_success` proves that the client eventually succeeds with probability one.

A fresh fair coin at unit cost gives two attempts in expectation. A service that caches the
first coin can reach a state in which every retry fails. Its chance of ever succeeding is
one half, and its expected cost is infinite. The success form counts aborted mass as if it
retried. A service that can abort may retry with much less mass than one minus its success
mass: supply a bound of `1 - p` on the mass of the retry branch alone to
`Retry.expectedCharge_tree_le_div_of_retry_mass_le`, which assumes nothing about the total mass
of the kernel. The same `C / p` bound holds because the current request incurs its charge and
only returned failures incur the cost of another trial. The [retry module](../../PolyFun/PFunctor/Resumption/Measure/Retry.lean)
states these bounds, and its [regressions](../../PolyFunTest/Probability/Retry.lean) compute both
coin examples and the boundary cases.

For packages with private state, `Handler.Stateful.Counted.ofNatDemand` checks a
matrix one request and initial state at a time. The same certificate applies to
arbitrary programs by `isChargeBound_run`. Link two packages with `Counted.link`
and apply `isChargeBound_run_link` to multiply the matrices. A stateless package
enters either side of a link through `Counted.lift`.

## Layers and costed implementations

A cost argument usually spans layers. A specification is priced by its calls, an algorithm
implements each call by operations, and the operations run as instructions or gates. Each link
between two layers is a **costed implementation** (`PolyFun/PFunctor/Handler/Costed.lean`):

- an implementation of the upper interface `P` by programs over the lower interface `Q`;
- an **exchange** `E : ω →+o ω'` that converts prices, such as "one hash is two compressions";
- a certificate that each call at `a` is implemented within `E (c a)`.

`Handler.Costed P Q c d` packages the three. Bounds transfer along it: a program within `B` is
simulated within `E B` (`Costed.transfer`), and in value form a simulated program costs at most
`E` of the original's cost (`Costed.cost_liftM_le`). Costed implementations compose, and so
do their exchanges (`Costed.comp`), so a chain of layers gives a bound at the bottom by
composition, without unfolding the programs. A reduction runs a setup program, the source program
through a costed handler, and a finishing program, and the handler and the finishing program may
use what the setup returned. Its bound is affine in the source budget,
`setupCost + E B + finishCost` (`CostedReduction.run_isChargeBound`).

Charge bounds grade the Kleisli category of `FreeM P`, in the sense of
[cost gradings](../../PolyFun/Complexity/CostGrading/Basic.lean): an arrow has grade `B` when
each of its programs is within `B`, at unit and overhead `0` (`FreeM.chargeGrading`, in
`PolyFun/PFunctor/Handler/CostGrading.lean`). A costed handler is then a change of cost model
along substitution (`Costed.gradingHom`), with `Handler.substFunctor` as the functor and the
exchange as the map of grades. The exchange is additive, so the change of model is lax and oplax.

Charges with values in `ι → ω` count one resource per index
(`PolyFun/PFunctor/Handler/Demand.lean`). Worst-case vector costs are computed componentwise
(`cost_pi_apply`, `cost_le_pi_iff`). Pricing at nonnegative prices `p`, `u ↦ ∑ i, p i * u i`
(`priceHom`), turns a vector bound into a scalar one (`IsChargeBound.price`, `cost_price_le`).
Per-resource demands `d : ι → ι' → ω` give the exchange `u ↦ ∑ i, u i • d i` (`demandHom`): a
handler whose call at `a` uses at most `∑ i, c a i • d i` is certified by it
(`Costed.ofDemand`), a program with use vector `u` then runs with use vector `∑ i, u i • d i`
(`Handler.isChargeBound_liftM_demand`), and demands compose
(`demandHom_demandHom`, `Handler.isChargeBound_liftM_demand_comp`).

`Handler.CostedOn P Q c allowsP d allowsQ` is the form over allowed answers
(`PolyFun/PFunctor/Handler/CostedOn.lean`): each implementation stays within its exchanged
price along `allowsQ`, and every result it can return along `allowsQ` is allowed by `allowsP`. It
has `transfer` and `comp`, and with the demand exchange it gives
`Handler.isChargeBoundUnder_liftM_demand`. With unit domination at both layers, that certificate
also bounds the calls of the program with each answer followed by a call `tick`, which is what the
machine of `PolyRun.substitute` runs: at most `∑ j, vecMul u d j + ∑ i, u i`
(`Handler.isChargeBoundUnder_liftM_thenTick`, in `PolyFun/Realizability/Substitute/Counted.lean`).

Stateful packages have certificates in a single cost type
(`PolyFun/PFunctor/Handler/Stateful/Charge.lean`): `Stateful.WithinCharge` bounds each call from
every state. A stateless certificate lifts to it
(`Handler.WithinCharge.lift`), a change of cost type pushes it forward
(`Stateful.WithinCharge.map`), and certificates compose along `Stateful.link`
(`Stateful.WithinCharge.link`).

`Stateful.runReduction` is a reduction with a persistent state. The setup result selects the package
and its initial state. The final program receives both the client output and the last state. Its
bound is `Stateful.runReduction_isChargeBound`. Each call has to fit its exchanged charge from every
state, and the final budget has to cover every result and state.
`Stateful.runReduction_isChargeBoundUnder` asks for these bounds only along allowed answers, from
the states of an invariant that the setup establishes, and at outputs that satisfy a postcondition
of the client. For example, a client with time bound `T` and query bound `q` can use the exchange
`(T, q) ↦ T + q * (t + t + 2)` when each query costs two computations at most `t` each and two extra
steps. The two bounds combine by `FreeM.isChargeBound_prod_iff`.

## Measured and budgeted programs

`MeasuredProgram Input Result ω` (`PolyFun/PFunctor/Free/Cost/Measured.lean`) computes a function
by a free program whose interface depends on an uncharged view of the input, with deterministic
answers and a price per operation.

- `run` answers every call and returns the output of the one path the answers pick
  (`run_eq_output`).
- `Realizes f` says the run computes `f`.
- `CostAtMost B` bounds the charge of every completed path of every view's program, so signed
  prices are allowed.

`comp outer inner` runs `inner`, computes `outer`'s view from the actual intermediate result, and
runs `outer`, on the sum of the two interfaces, each operation tagged with the view it belongs to.
It realizes the composite (`run_comp`, `Realizes.comp`), and budgets add (`CostAtMost.comp`).
`contramap` precomposes an uncharged map, and `ofFun` is the program with no operations. `BudgetedProgram f ω` bundles a measured program realizing `f` with its budget, and
composes the same way. `ofFamily program answer cost` presents a family
`program : Input → FreeM p Result` over one interface, with the input as its view. Its answering
function must answer every position at every input, so it exists only when every answer type of `p`
is inhabited or there is no input.

Only the operations are charged: the view, the answering function and the code between calls are
free, so `ofFun f` realizes any `f` at cost `0`. A cost statement therefore names its measured
program instead of quantifying over one, and the uncharged parts are bounded one layer down. Prices
do not depend on the view; for a family of inputs, fix the size measure and the budget envelope
independently of the program, and prove growth separately.

**Sized contracts** (`PolyFun/PFunctor/Free/Cost/Sized.lean`). A fixed budget says nothing about
growth. A program whose completed paths have bounded cost meets some constant budget, and an
exhaustive search over a capped set of inputs is such a program. `CostWithin size envelope` bounds
every completed path of the program run on each input by the envelope at that input's size. The cost
of a path is the sum of the prices of the declared operations it calls. A cost contract therefore
bounds the total price of these calls and nothing else. `OutputWithin` bounds the size of results in
the same way. Growth is a separate statement, `Cslib.PolynomiallyBounded`, with its polynomial form,
closure under eventual domination and the fact that `2 ^ n` is not polynomially bounded, staged in
`ToCslib/Data/Nat/PolynomialBound.lean`. The lemmas that relate it to the sized contracts are in
`PolyFun/PFunctor/Free/Cost/Sized/Growth.lean`.

- The contracts quantify over inputs and run each input's own view, as `Realizes` does, while
  `CostAtMost` bounds every view. The size belongs to the input, which the contract fixes, and not
  to the view, which the program chooses: a program could choose a view of large size, which makes
  a monotone envelope easier to meet. Views that no input reaches are never run, so they need no
  budget. `contramap` keeps the views of the original program, so a per-view budget cannot use a
  restriction of the inputs, while the per-input contract can.
- `PolyCost size` asks for a natural-number polynomial envelope, and `polyCost_iff` splits it into
  an envelope of polynomial growth and a sized contract. `PolyOutput` is the same for result sizes,
  and `FamilyPolyCost` and `FamilyPolyOutput` ask for one polynomial for a parameter-indexed family.
  `PolyCost` and `FamilyPolyCost` bound the total price of the declared operations and do not bound
  machine time.
- Sized contracts compose when the inner program's results have an output-size envelope and the
  outer envelope is monotone (`CostWithin.comp`, `OutputWithin.comp`, `PolyCost.comp`,
  `PolyOutput.comp`, `FamilyPolyCost.comp`). They also survive `contramap`, and larger size measures
  when the envelope is monotone (`CostWithin.mono_size`), as every polynomial envelope is
  (`PolyCost.mono_size`).
- The paths range over every answer of every call, not only over the answers of `answer`.
  `CostWithinUnder allows` and `OutputWithinUnder allows` range over the program restricted to the
  answers `allows` admits (`FreeM.restrict`). Under `Answered`, only the path of the run remains, so
  the restricted contracts bound the run (`costWithinUnder_answered_iff`,
  `outputWithinUnder_answered_iff`). Under `Answered` the contract takes the program's own `answer`
  as given, and `answer` is uncharged, so it can do the work itself. Under `Answered`, the contract
  bounds only the declared operations of the run. The cost of `answer` needs its own bound.
  Admitting fewer answers keeps a restricted contract (`CostWithinUnder.mono_allows`), and under an
  `allows` that admits the answers of `answer`, the contract bounds the run
  (`CostWithinUnder.answered`). An `allows` that admits no answer leaves no completed path through a
  call, so the contract constrains only the paths that make no call. Admitting every answer gives
  the unrestricted contract (`costWithinUnder_true_iff`), so the unrestricted contracts imply the
  restricted ones (`CostWithinUnder.of_costWithin`). The restricted ones compose along `CompAllows`
  (`CostWithinUnder.comp`, `OutputWithinUnder.comp`), of which `Answered` is an instance
  (`answered_comp`).
- The polynomial classes have restricted forms, `PolyCostUnder`, `PolyOutputUnder`,
  `FamilyPolyCostUnder` and `FamilyPolyOutputUnder`. Admitting every answer gives the unrestricted
  class (`polyCostUnder_true_iff`, `polyOutputUnder_true_iff`, `familyPolyCostUnder_true_iff`),
  and the unrestricted classes imply the restricted ones (`PolyCostUnder.of_polyCost`,
  `PolyOutputUnder.of_polyOutput`). `PolyCostUnder` and `PolyOutputUnder` have `mono_allows` and
  `mono_size`, and all four compose along `CompAllows` (`PolyCostUnder.comp`,
  `PolyOutputUnder.comp`, `FamilyPolyCostUnder.comp`, `FamilyPolyOutputUnder.comp`).
  `polyCostUnder_iff` relates `PolyCostUnder` to polynomial growth. Over every answer, an inner
  program that returns a natural-number answer it receives, measured by its value, has no
  output-size envelope. The composite can then fail `PolyCost` while its run is cheap, and
  `PolyCost.comp` does not apply. Over `Answered`, `PolyCostUnder.comp` applies when the inner
  results have a polynomial size over the answers of `answer`.
- A per-kind count in `K → ℕ` is a contract for each kind (`costWithin_pi_iff`, through `mapCost`).
  Over a finite set of kinds, the per-kind envelopes add up to an envelope of the sum of the counts
  (`costWithin_finsetSum`).
- If, for every sufficiently large `n`, some input of size at most `n` has a qualifying completed
  path that costs at least `lower n`, a polynomial cost contract forces `lower` to be polynomially
  bounded
  (`PolyCost.polynomiallyBounded_of_le_charge`,
  `PolyCostUnder.polynomiallyBounded_of_le_charge`,
  `FamilyPolyCost.polynomiallyBounded_of_le_charge`). For a family, the witness also chooses a
  member. For `PolyCostUnder`, the path must be a path of the program restricted to the allowed
  answers. An expensive path through a disallowed answer says nothing about that contract. A
  super-polynomial lower bound therefore refutes the corresponding contract. Under `Answered`, the
  run provides the path (`PolyCostUnder.polynomiallyBounded_of_le_charge_answered`).
- A polynomial run that implements a family gives the unit-price `PolyCostUnder` of its
  `ofFamily`, on the subtype of the run's domain and in the encoded input size
  (`PolyRun.polyCostUnder`, in `PolyFun/Realizability/PolyRunSized.lean`). The converse,
  `isPolyRealizableOn_of_polyCostUnder`, also needs an admissible realization, polynomially sized
  reachable states, and progress of the restricted programs: a contract bounds only completed paths,
  so it ignores a call with no allowed answer and every call before it on its branch, while a run
  counts them. See [realizability](realizability.md#from-call-counts-to-machines).
- The generic contracts use the supplied prices, addition and order. Negative prices can cancel
  earlier charges. A reversed order, such as that of `ℕᵒᵈ`, can accept a sum above the stated
  budget in `ℕ`. Budgets can also hold for every kind over an infinite set of kinds while the
  number of charged calls is unbounded. With natural-number prices, a bound on total price bounds
  the number of calls priced at least one.
- A fixed budget is a constant polynomial (`PolyCost.of_costAtMost`), and over finitely many
  parameters every family with fixed budgets has polynomial cost (`FamilyPolyCost.of_finite`). One
  budget that bounds every member also provides a constant envelope for an infinite family.
  Member-specific budgets with no common bound give a uniform polynomial contract when one
  polynomial in the stated sizes bounds them (`CostAtMost.costWithin_of_le`). A size measure may
  read the parameter. If each member `M π` meets the budget `B π`, the family meets the identity
  envelope under the size `fun π _ => B π`, also for an infinite family. With these sizes, the
  contract says nothing about the growth of the budgets. Over capped parameters, a named envelope
  such as `fun n => n ^ 2` can fail where a constant polynomial holds.
- A program within a fixed budget meets every envelope that is at least that budget at the size of
  each input (`CostAtMost.costWithin_of_le`).

The contracts keep the accounting boundary of measured programs. A program that searches in its
view meets the zero envelope (`costWithin_ofFun`). For any function `f` and size measure `size`,
a program whose view is `f` and that returns its view witnesses
`∃ M, M.Realizes f ∧ M.PolyCost size`. When the input type lies in the universe of the result
type, `ofFun f` gives another witness. So the existential statement is no evidence of efficiency.

The prices are part of the program. Repricing the operations at `0` with `M.mapCost fun _ => 0`
preserves the run and gives a zero charge. A contract is informative only with stated prices, such
as a unit price for each call. The size measure is not checked. A search with one unit-price call
per candidate meets a linear envelope in the number of candidates, even when that number is
`2 ^ (encoding length)`. With a named program, stated prices, a stated size measure and a stated
envelope, the contract bounds the total price of the declared operations. It does not bound the
work of the uncharged parts.

`PolyFunTest/PFunctor/Charge/Sized.lean` checks a contract that holds on Horner evaluation. On
exhaustive search, it checks contracts that hold and contracts that fail. It also checks the search
done in the view and the search priced at `0`. It checks that fixed member budgets used as sizes
give the identity polynomial. It checks restricted composition on a countdown after a call that
returns its answer. With the answer `0`, the composite costs `1`. With the answer `2 ^ n`, the
composite has no polynomial cost.

`Budgeted c B α` is the subtype of free programs within budget `B`. Graded by `Multiplicative ω`,
it is a `GradedMonad`: `gbind` adds budgets.

## From charges to machine classes

A charge bound says how much a program spends on its requests, not that a machine runs it in
polynomial time: `fun a => pure (f a)` has charge `0` for every `f`. Membership in a machine class
needs a machine whose steps are admissible, whose runs take polynomially many rounds and whose state
stays polynomially small. That certificate is `PolyRun` (see
[realizability](realizability.md#polynomial-runs)). Its sizes come from `StepClass.HasSize`. The
laws of `StepClass.IsPolySize` make sizes polynomial along admissible maps and in the components of
a pair.

A machine that implements a program takes one round per request on the corresponding path. It
returns within `k` rounds along the answers that `allows` admits exactly when the unit-charge cost
`FreeM.costUnder (fun _ => 1) allows` of the program is at most `k`
(`DynComputation.Implements.resolvesInUnder_init_iff_costUnder_le`). A call with no allowed answer
still counts as one round. `PolyRun.ofImplements` takes such a cost bound as the rounds of a
polynomial run, and `PolyRun.ofChargeBound` a charge bound under `allows`.

Take a handler that does not distinguish continuations agreeing on the allowed answers
(`Handler.CongrUnder`). Run with at least as many queries as rounds, the machine gives the
handled program (`DynComputation.Implements.runWithInput_eq`). The same run is an iteration of one
step, `DynComputation.stutterStep`, with `Nat.iterateM`
(`DynComputation.Implements.map_some_liftM_eq_map_result?_iterateM_stutterStep`). In
[`PolyFunFrontier`](../../PolyFunFrontier/README.md), `PolyRun.isPPTOn` proves the machine-level
adequacy theorem from a `PolyRun` on every input to cslib-frontier's `IsPPTOn`.
`PolyRun.isOraclePPTOn` proves the oracle form, to `IsOraclePPTOn`, for runs that draw fair bits and
read a bounded prefix of each reply.

## Other models

The other models of computation reduce to free programs: resumptions, machines and interaction
trees through their finite truncations, indexed programs through their Σ-erasure, and `TypeTree`
by definition. Resumptions, machines and indexed programs also have a worst-case `cost`, the
supremum of the costs of the truncations or the cost of the erasure
(`Resumption.isChargeBound_iff_cost_le`).

| Model | Bound | Agreement |
|---|---|---|
| `Resumption p β` | `IsChargeBound`: every `truncate k r` within budget (safety reading) | `isChargeBound_toResumption_iff`, `isChargeBound_query_iff` |
| `DynComputation p α β` | every `unroll k state` within budget | `isChargeBound_iff_behavior`, `Implements.isChargeBound_init_iff` (any machine implementing a program has its bound), `isChargeBound_ofFreeM_iff`, `IsChargeBound.wrap`; `ImplementsWithinCharge` is bounded implementation with a charge |
| `ITree F α` | visible calls charged by `c`, silent steps by `tau` (default `0`) | `isChargeBound_step_iff` (free silent steps are invisible), `isChargeBound_step_iff_add`, `isChargeBound_iff_toDynComputation` |
| `IFreeM P X s` | the bound of the Σ-erasure | `isChargeBound_iff_toSigmaFreeM`: the natural-number `IsChargeBound` of indexed programs is the bound of the erasure |
| `TypeTree` | a `FreeM` over move types; a unit charge counts rounds | definitional |

The safety reading allows runs that never return: such a run is within budget when all of its
finite prefixes are.

## Proving bounds

- **Concrete programs.** `cost_bound [defs]` (`PolyFun/PFunctor/Free/Cost/Tactic.lean`) unfolds
  the definitions and runs `simp` with the cost equations and with finite-supremum unfolding
  (`Fin.iSup_succ`, `iSup_of_empty`, `iSup_bool_eq`, `iSup_option`, `iSup_sum`). Then `norm_num`
  and `omega` handle the arithmetic. It proves budgets and evaluates worst-case costs of concrete
  `do` programs over finite answer types, and returns any goal it cannot close in simplified
  form.
- **Loops with a symbolic number of iterations.** Use the loop lemmas.
- **Programs with symbolic structure, through `vcgen`.** Read a budget as a core `WPMonad`
  (`budgetWPMonad`), or keep the amount spent as `StateT` state (`withCharge`), and let `vcgen`
  step through the calls with loop invariants
  ([program logic](program-logic.md#charges-and-budgets)).
- **Universes of the interface.** State helper lemmas over an interface `P : PFunctor.{u, v}` with
  universe variables. A helper stated at `PFunctor.{0, 0}` does not match an interface whose answer
  universe is a variable, such as VCVio's `OracleSpec`, and `rw` then reports only that it found no
  occurrence of the pattern.
