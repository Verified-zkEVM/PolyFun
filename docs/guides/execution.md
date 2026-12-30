# Machines, handlers, and execution

A program describes requests and their continuations. A machine adds an
explicit representation of the state needed to perform that interaction.
A handler determines how the requests are answered. These choices can be
changed independently when the appropriate correspondence is proved.

## Start with a counter

[Machines.lean](../../Examples/Tutorials/Machines.lean) defines a `MooreMachine`
whose state and output are a running total. Feeding it `[1, 2, 3]` from `0`
ends at `6`. Feeding `[1, 2]` exposes the trace `[0, 1, 3]`. Its append theorem
proves that a second input list can be run from the first list's final state.

| Task | Principal interface | Import |
|---|---|---|
| Describe state exposure and update | `PFunctor.DynSystem` | `PolyFun.PFunctor.Dynamical.Basic` |
| Run a Moore machine on inputs | `MooreMachine.run`, `trace` | `PolyFun.PFunctor.Dynamical.Run` |
| Use CSLib's and Mathlib's automata theory | `MooreMachine.toFLTS`, `DeterministicAutomaton.toDA`, `toFinAcc`, `toDFA` | `PolyFun.PFunctor.Dynamical.Automata` |
| Use the book's named systems: memoryless machines, halting automata, graphs | `MooreMachine.memoryless`, `MooreMachine.toHalting`, `HaltingAutomaton.Accepts`, `PFunctor.emanation`, `DynSystem.ofGraph` | `PolyFun.PFunctor.Dynamical.Basic`, `PolyFun.PFunctor.Dynamical.Run` |
| Describe arbitrary prefixes and continuing runs | `DynSystem.Prefix`, `Run` | `PolyFun.PFunctor.Dynamical.Run` |
| Initialize a return-capable machine | `DynSystem.DynComputation` | `PolyFun.PFunctor.Dynamical.DynComputation` |
| Interpret a finite query budget | `DynComputation.runWith`, `ImplementsWithin` | `PolyFun.PFunctor.Dynamical.DynComputation.Bounded` |
| Run a finite query budget one step at a time | `DynComputation.stutterStep`, `result?`, `Nat.iterateM`, `map_result?_iterateM_stutterStep` | `PolyFun.PFunctor.Dynamical.DynComputation.Iterate` |
| Pause and resume a finite query budget | `Chunk`, `unrollChunk`, `runChunk`, `startChunk`, `continueChunk` | `PolyFun.PFunctor.Dynamical.DynComputation.Resumable` |
| Pause a bounded run where a rule holds, then resume or fork it | `runUntil`, `resume`, `forkUntil`, `runUntil_bind_resume` | `PolyFun.PFunctor.Dynamical.DynComputation.Pause` |
| Run successive chunks through Lean IO | `DynComputation.runIO` | `PolyFun.PFunctor.Dynamical.DynComputation.IO` |
| Prove safety or simulation | `SafetySpec`, `IsSimulation` | `PolyFun.PFunctor.Dynamical.Safety`, `PolyFun.PFunctor.Dynamical.Simulation` |
| Refine one system by another and translate its runs | `IsForwardSimulation`, `IsSafetyRefinement`, `ForwardSimulation.mapRun` | `PolyFun.PFunctor.Dynamical.Refinement` |

## Two kinds of state

The machine's state records control flow and its implementation's private data.
A `Handler (StateT σ m) P` separately threads runtime state through answered
requests. For example, a machine may track its current phase while a handler
maintains an external store or a log. A correctness theorem must say whether it
preserves just the returned value or also that retained handler state.

### Which state does a request see?

In `h.run x s` each answer determines which request the client makes next. The state paired
with that answer determines what the next invocation of the handler sees. This matters even
when the caller discards the final state and keeps only the returned value.

| Construction | State used to answer one request | Whole-program consequence |
|---|---|---|
| `Stateful.sum f g`, `Stateful.sigma f` | The tag or index selects one component. | Interleaved requests to the same component see its previous updates. |
| `Stateful.flatten h` | The outer action uses `S` and its base action uses `T`. | `run_flatten` regroups `((value, s), t)` into `(value, (s, t))`. |
| `Stateful.extend h aux` | Only the recorder sees the auxiliary component. | `run_extend_map_fst` drops its final value and recovers the base computation. |
| `Stateful.fixSnd h t₀` | Every request starts with `t₀` in the second component. | A later answer can change if it originally depended on an earlier write. |

In a sum, the two handlers still use the same base monad. For example, if that monad records
a log, requests to either summand can contribute entries in the order the client issues them.

Consider a handler with state `(n, d)` that answers `d / 2` and advances to
`(n + 1, d + 2)`. From `(3, 6)`, two requests get answers `3` and `4`. Dropping `d` at the
end keeps both answers. Fixing `d` at six gives `3` twice, although the final `n` is five in
both runs. [Checked two-request example](../../PolyFunTest/PFunctor/Handler/Stateful/Projection.lean)

### When can a caller forget or restore a component?

* **Bookkeeping.** A handler extended with a log can append to it on every call. Since its
  answers and base state updates cannot depend on the log, fixing the log at *any* value gives
  back the base handler (`fixSnd_extend`). For bookkeeping on the left, `run_extendLeft_map_snd`
  drops the log after a run. [Stateful combinators](../../PolyFun/PFunctor/Handler/Stateful/Combinators.lean)
* **A redundant field that the handler reads.** In the two-request example, `d = 2 * n` is an
  invariant. Projecting to `n` recovers a handler that answers `n` and increments it.
  `IsProjection` asks for equality of each projected step with the base step on invariant states,
  and for the invariant to hold at every successor in the step's support. `IsProjection.run_eq`
  then compares whole runs. If the step equality holds everywhere, use
  `run_map_eq_of_apply_map_eq` directly. [Projection laws](../../PolyFun/PFunctor/Handler/Stateful/Projection.lean)
* **A read-only parameter.** Suppose a handler reads a fixed quota to compute an answer or to
  reject a request. If every possible step starting with that quota returns it intact, the caller
  can supply it afresh and reattach it to the final state. `run_fixSnd_of_snd_invariant` recovers
  the full computation, including any failure. The hypothesis concerns only states with the
  chosen quota. [Checked quota example](../../PolyFunTest/PFunctor/Handler/Stateful/Projection.lean)

### Partial handlers

A partial handler `p : Handler Option P`, such as a cache read as an answer
function, *settles* a program `x` at `v` when `x.liftM p = some v`
([`Handler/Settled.lean`](../../PolyFun/PFunctor/Handler/Settled.lean)). A handler
that returns `p`'s answers purely runs a settled program as `pure v`, so a larger
partial handler settles it at the same value (`liftM_eq_some_of_le`). A stateful
handler that returns `p`'s answers at a state `s` without changing it runs the
program from `s` as `pure (v, s)` (`run_liftM_eq_pure_of_liftM_eq_some`), so the
run frames that state. Charging `p` in a writer logs the charge of the one path
the program follows, the path of any total choice of answers that extends `p`
(`run_liftM_withChargeW_eq_of_liftM_eq_some`).

Suppose several cache histories share one public hint. When can a caller use one cache for
that hint and still get the same answer on every read that previously succeeded? Consider a
caller that reads the key `false` and then uses the answer as its next key. Cache A contains
only `false ↦ true`. Cache B contains only `true ↦ false`. With A the second request misses.
With B the first request misses. A replacement that preserves both entries follows
`false → true → false` and returns `some false`.

```lean
import PolyFunTest.PFunctor.Handler.Hint
open PolyFunTest.HandlerHint

#eval adaptive.liftM (partialAnswer false)       -- none
#eval adaptive.liftM (partialAnswer true)        -- none
#eval adaptive.liftM (fun key => some (!key))    -- some false
```

The same reasoning applies to any family of partial handlers. One handler per hint
preserves every successful result of every adaptive program exactly when histories sharing
a hint agree on each request they both answer. A one-request program detects a conflicting
answer. For exact replay the replacement must also preserve misses, so A and B cannot share
an exact replacement. The theorem allows the response type to depend on the request.
[Handler replay theorem](../../PolyFun/PFunctor/Handler/Hint.lean) ·
[Proof that every common replacement returns `some false`](../../PolyFunTest/PFunctor/Handler/Hint.lean)

### Composing packages

`Handler.comp second first`
([`Handler/Free.lean`](../../PolyFun/PFunctor/Handler/Free.lean)) implements
each request of `P` as a free program over `Q` and runs that program through
`second : Handler m Q` in any monad `m`; `liftM_comp` factors a run through the
composite into the two interpretations. For free handlers this is functorial:
`Handler.substFunctor impl`
([`Handler/Kleisli.lean`](../../PolyFun/PFunctor/Handler/Kleisli.lean)) is substitution as a
functor `KleisliCat (FreeM P) ⥤ KleisliCat (FreeM Q)`, which sends `program : α → FreeM P β`
to `fun x => (program x).liftM impl`. The identity free handler gives the identity functor
(`substFunctor_id`), and `second.comp first` gives the functor of `first` followed by that
of `second` (`substFunctor_comp`). Mathlib's `KleisliCat` has the types of one universe as
objects, so the interfaces share their answer universe, as `Handler.comp` already requires.

A stateful handler `Stateful (FreeM M) S E` is also a *package* in the sense of
state-separating proofs: it exports `E`, keeps private state `S`, and answers
with programs over the imported `M`
([`Handler/Stateful/Link.lean`](../../PolyFun/PFunctor/Handler/Stateful/Link.lean)).
`link outer inner` runs each answer program of `outer` through `inner` in any
monad. `run_link` starts the outer program at `s` and runs its imports from `t`. The linked
run returns `(value, (s', t'))`, with the outer state first. Use `mapBase` when the handler
for the imports has no separate state to expose. Use `reindex` when the outer implementation
has no state of its own (`run_reindex`, `reindex_eq_link`).

`sumMap f g` places two packages side by side. A request on the left can call only left
imports and updates only the left private state. The right-hand case is symmetric. The
client can still alternate between the two sides and use one answer to choose the next request.

The product equivalences in the composition laws describe how to compare results.
`link_assoc` rebrackets three states, the unit laws remove a `PUnit` component, and the
interchange laws regroup four states by package (`sumMap_link_sum`, `sumMap_link_sumMap`).
`run_stateCongr` converts the starting and final states across such an equivalence while
retaining the value and base effects. [Linked package laws](../../PolyFun/PFunctor/Handler/Stateful/Link.lean)

A `StatefulLens` ([`Handler/StateLens.lean`](../../PolyFun/PFunctor/Handler/StateLens.lean))
is the stateful handler that answers every request with exactly one inner
request; its substitution is `Stateful.run` of its handler (`mapFreeM_eq_run`).
`DynComputation.wrapState` runs a machine against it as one product machine, which
resolves within the rounds of the source machine (`resolvesInUnder_wrapState`). On programs, the
substitution costs at most the source program with each call charged its worst forwarded request
(`StatefulLens.wpFold_charge_mapFreeM_le`).

## Bounds and continuing behavior

A `DynComputation` may run indefinitely. Its `denote` gives a `Resumption`;
qualitative implementation compares that behavior to the chosen specification.
`ImplementsWithin` additionally provides sufficient query fuel for a free
program. The bounded handler laws then recover the result, including effects
retained by a stateful target monad.

Fuel in this API bounds visible machine queries. It is not a general CPU-time
or allocation bound. Costs of answering a request, evaluating local functions,
and transporting data need their own accounting. See [realizability](realizability.md).

## Resumable execution

`unrollChunk` keeps the exact residual machine state when the query budget
runs out. `Chunk.done` carries the returned value; `Chunk.paused` carries
that state. A terminal observation consumes no fuel, including at budget zero.
`resumeChunk` continues a paused chunk and leaves a completed value alone.
`runChunk` interprets the finite program through `Handler m p`.

For interaction trees, import `PolyFun.ITree.Machine`: `ITree.toDynComputation` uses the
resumption-with-tau representation, and `ITree.withSilentSteps` lifts a visible-event handler
to it. Visible events and silent steps both consume the budget; a silent step never invokes
the visible handler.

The public laws connect this interface to bounded execution:

- `unrollChunk_result` and `runChunk_result` recover the bounded observation
  after forgetting residual state.
- `unrollChunk_add` and `runChunk_add` identify successive budgets with their sum.
- `runChunk_natural` transports interpretation along a monad homomorphism,
  preserving the handler's chosen value and effects.

Use `startChunk handler fuel input` to initialize a machine from its input and interpret the
first chunk, and `continueChunk handler fuel chunk` for the next chunk of either a paused or a
completed result. Neither requires reconstructing the machine's hidden state.

`runUntil stop fuel used state` pauses a bounded run where a rule holds of the number of queries
made and the state reached, and its `Chunk` keeps the state and the fuel left
([pausing a bounded machine](../../PolyFun/PFunctor/Dynamical/DynComputation/Pause.lean)).
Resuming from the pause is the bounded run (`runUntil_bind_resume`), so a fork that pauses and
resumes twice from the saved state has the forking bound of two completions of a shared program
(`sq_wpFold_lintegral_unroll_le_forkUntil`). Each cursor of `unroll fuel state` leaves the run
from a reachable state with the fuel left (`exists_residual_eq_unroll`), and cutting the program
at a depth with `FreeM.takeUntil` is pausing the machine after that many queries
(`map_residual_takeUntil_unroll`).
`startChunk_continueChunk` equates consecutive budgets with their sum, including the exact
residual, and `startChunk_zero` shows that zero fuel still observes a terminal state.

The syntax keeps state, input, result, position, and direction universes
independent. Its observation law uses the universe-polymorphic `FreeM.map`.
Monadic interpretation aligns the state, result, and response universes;
positions and initialization inputs remain independent.

`runIO` executes successive chunks of 128 queries. It retains machine state
across boundaries and propagates IO failures. It makes no termination or
physical-effect correctness claim. The
[driver regressions](../../PolyFunTest/PFunctor/Dynamical/Resumable.lean)
check dependent responses, zero fuel, exact residuals, 257 IO interactions,
and a handler failure immediately after a chunk boundary.

## Effects of an application

[`Examples/IO/`](../../Examples/IO/) holds small interfaces for the effects of an executable.
Each has a handler in `IO` and a handler in `StateM`, so a test runs the same program with no
terminal, clock or file.

| Interface | Requests | Handler in `IO` | Handler in `StateM` |
|---|---|---|---|
| `Console` | Read a line, write text | `consoleIOHandler` | `consoleMemoryHandler` |
| `Clock` | The current time | `clockIOHandler` | `clockMemoryHandler` |
| `AppendLog ε` | Append an entry, read every entry | `AppendLog.openFile` | `logMemoryHandler` |
| `Web` | An HTTP request, answered by a reply | Any `Handler IO Web`, run by `Web.serve` | Any `Handler (StateM σ) Web` |

A program that keeps its state as a log of entries asks `AppendLog` to append and to read.
An append answers `Except String Unit`, so the program can acknowledge an entry only after the
log accepted it. `AppendLog.openFile` rejects a nonempty file without a final newline.
Otherwise, appending `2` after a bare `1` would turn two records into `12`. Before writing,
the handler uses `DecidableEq` to check that decoding the JSON recovers the entry. For example,
`some none` and `none` both encode as `null` for `Option (Option Nat)`.

The handler holds a mutex for the whole of each request. It flushes each JSON line, which
does not prove durability after a loss of power. After a failed append it checks the file
against the entries in memory. If it cannot confirm that they agree, it refuses further
appends until the file is checked and reopened. `logMemoryHandler` uses the `refusing` flag
of `LogMemory` to let a test exercise the same refusal.
[Log and clock regressions](../../PolyFunTest/IO/AppendLog.lean)

`Web` is the interface of a web server: a position is a request and its direction is the
reply. A website over an interface `p` is a `Handler (FreeM p) Web`, which answers each request
with a program over `p` that returns the reply. `Handler.comp` composes the website with a
handler of `p`. With a handler in `IO`, `Web.serve` answers HTTP/1.1 requests on a socket with
the composite. With a handler in `StateM`, the composite is a function from requests to replies
that a test calls with no socket. The server has no TLS, so a deployment puts it behind a proxy
that terminates TLS. [Web regressions](../../PolyFunTest/IO/Web.lean)

## Deterministic language transitions

`Control.Transition S R` describes a next-state function returning either a result
or a residual state. `run_add` preserves exact residuals across chunks; `Executes`
is equivalent to successful finite fuel and has a unique result. Here each call
to the transition function consumes one tick, including a terminal transition.

`PolyFun.ITree.Transition` supplies a pure ITree and a `DynComputation` over the
unit interface. The machine stores `R ⊕ S`, so it performs a tick to discover a
terminal result and then observes that result without further fuel.
`runChunk_toMachine` proves agreement at every budget, including zero. This
explicit convention reconciles transition fuel with the existing machine API.
Frontend error results stay results; a paused state is not a proof of divergence.

The [interop guide](interop.md) gives the strict scoped-language example and the
relationship to frontend adequacy and resource certificates.

## Typed execution networks

General network runtimes live in `Interaction.Execution`, above the shared
[interface and boundary vocabulary](../../PolyFun/Interaction/Interface.lean).

| Runtime | What it exposes | Entry point |
|---|---|---|
| Reactive processes | Receive, send, local effects, work ticks, and yielding control | [ReactiveProcess](../../PolyFun/Interaction/Execution/ReactiveProcess.lean) |
| Reactive networks | Typed components, routing, a selected environment, and explicit activation schedules | [ReactiveNetwork](../../PolyFun/Interaction/Execution/ReactiveNetwork.lean) |
| Request/reply networks | Stable clients, FIFO delivery, and tickets matching replies to waiting clients | [RequestNetwork](../../PolyFun/Interaction/Execution/RequestNetwork.lean) |
| Open assembly | Compile open composition syntax into finite executable components | [Assembly](../../PolyFun/Interaction/Execution/ReactiveNetwork/Assembly.lean) |

Finite execution does not assume fairness or guarantee eventual delivery.
Requests and physical effects must also be distinguished: a handler's law is
about its mathematical interpretation, while external IO behavior needs its
own contract. Reactive assembly depends on `Interaction.Open.OpenSyntax`;
the elementary process and routing interfaces do not depend on that syntax.

`RequestNetwork.State.initial` starts every client ready, with no traffic and a fresh ticket
counter. `ClientState.result` observes only a returned client and leaves the network's queue
and transcript in place. The [versioned-cell example](../../Examples/Tutorials/VersionedRequests.lean)
demonstrates two read-then-update clients under an explicit schedule.

`HandledDiagram.initial`, `runToken` and `runFIFO` execute a diagram with its intrinsic
handlers and return complete residual states. Their `runToken_add` and `runFIFO_append` laws
preserve local state, inboxes, pending traffic, outputs and elapsed activations across a split,
for every lawful ambient monad, so a caller can pause after an effect without repeating it.
They delegate to the network runners rather than introducing a second interpreter;
`tokenObservation_eq` and `fifoObservation_eq` identify the terminal observations with these
runners from `initial`. `ReactiveNetwork.State.ext` compares all retained fields.

The [open-systems guide](open-systems.md) explains composition and observation.
The [Parliament application](../../Examples/Parliament/README.md) uses the
resumable driver with both a memory backend and terminal/filesystem IO. Its
[runtime contract](../../Examples/Parliament/Docs/runtime.md) separates certified
history extension from the backend's physical behavior.

The [proved walkthrough](../../Examples/Parliament/Docs/walkthrough.md) connects
certified meeting paths to generic prefixes, proves safety for arbitrary legal
inputs, and relates finite execution to resumption and interaction-tree semantics.
It also uses `Handler.withTraceAppend` and `WriterT.eraseHom` to instrument the
same application and prove that erasing its log preserves the result and memory.

## Composing effects and inspecting alternatives

Use `simp only [handler_nf]` to run a state or writer handler through a conditional.
It simplifies reads, updates, lifts, maps and sequencing, including pure results in a lawful
base monad. For a computation defined by pattern matching, split on the scrutinee first.

`Handler.sum` interprets dependent responses from either side of a coproduct. `Lens.inl` and
`Lens.inr` embed a component program; `Handler.liftM_sum_mapLens_inl` and its right-side
counterpart show that interpreting the embedding uses only the corresponding handler.
`Handler.mapTarget_sum` preserves this separation when changing target monads.

For one-or-both interfaces, `Handler.parallelSeq` executes a joint request left first. This is
an explicit interpretation order, not OS parallelism or a commutativity guarantee. Compare the
request traces in [parallel reports](../../Examples/Tutorials/ParallelReports.lean). Arbitrary
free-handler composition can change which requests synchronize, so unrestricted interchange is
not promised.

`Occurrence.completeWith answer` supplies the selected query's answer and executes its suffix.
`Cursor.forkAtWith` executes a shared prefix once, then supplies two answers and retains both
typed completions. It does not ask the handler for either selected answer. **Both suffixes
still execute their effects independently**: this is not rollback or automatic state
isolation, so speculative callers should fork over a read-only interface.

### Stopping a run at a rule

A stopping rule is a function `stop : Cursor program → Bool` on the prefixes of a run. It may
read the whole prefix and the residual program. `FreeM.takeUntil program stop` runs the program to
the first prefix at which the rule holds, or to its end, and returns that cursor.
`mem_support_takeUntil_iff` says which cursors it can return.
`Path.cut program stop path` is the same point on a complete path, with the rest of the path.
The two agree: running to the end and cutting the path is running to the stopping point and then
running `cursor.residual` (`withPath_bind_cut`). A complete run is therefore a run to the stopping
point, a run of what is left, and the plug (`withPath_eq_takeUntil_bind`). Rerunning what is left
after the cut runs the prefix once and the rest twice (`withPath_bind_rerun_cut`), and the second
run executes its effects again. `Cursor.atCall target n` is the rule that stops before call `n` of
one operation, and `Cursor.atCallOf charged n` stops before call `n` of a set of operations
([calls](../../PolyFun/PFunctor/Free/Cursor/Calls.lean)). The first is the second for the set that
holds only `target` (`Cursor.atCall_eq_atCallOf`). A rule decides from the prefix alone.

For a completed path, `Path.cutAtCallOf charged program n path` counts down as it walks the
path. `Path.cutAtCallOf_eq_cut` identifies both the stopping cursor and the remaining path
with the generic cut. At a missing call the residual is a leaf. `Path.Forked.exists_of_map`
pulls both paths back through a result map, preserving the prefix and the next request.

`FreeM.runUntil` is a different operation: it runs a program through a handler that may decline
a call, with the handler's state
([pausing runs](../../PolyFun/PFunctor/Handler/Charge.lean)). The definitions and laws are in
[stopping rules](../../PolyFun/PFunctor/Free/Cursor/Stopping.lean), and
[closed examples](../../PolyFunTest/PFunctor/FreeCursorStoppingExamples.lean) evaluate them.
