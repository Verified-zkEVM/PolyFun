# Open systems and contextual emulation

An open system interacts through a typed boundary. `Interaction.Open` supplies
composition operations, concrete process models, and judgments that compare
systems after closing their boundaries with contexts. Start with
[OpenTheory](../../PolyFun/Interaction/Open/OpenTheory.lean) for the algebra,
[OpenProcess](../../PolyFun/Interaction/Open/OpenProcess.lean) for a process
model, and [Emulates](../../PolyFun/Interaction/Open/Emulates.lean) for the
observer-relative judgment. [Execution](execution.md) covers executable networks.

This guide records exactly which observations the composition laws preserve.
Its paper comparison uses Farshim, Karvonen, Knispel, Kohlweiss, and Wadler,
*UC, Categorically: Rigorous Diagrammatic Proofs*, cited in
[the bibliography](../../REFERENCES.md). See [PolyFun and VCVio](polyfun-and-vcvio.md)
for the distinction from instantiated cryptographic UC security.

## Scope And Dependency Boundary

PolyFun owns typed boundaries, open systems, structural composition,
contextual equivalence, corruption-event vocabularies, and classes of allowed
systems. These judgments take the observation and the allowed classes as
parameters. Distinguishing advantage, negligibility, and cryptographic security
games are VCVio instantiations; a distributional observation that needs no
security notion can come from PolyFun's measure companions. Generic resource bounds and optional
complexity certificates are covered by [realizability](realizability.md).

The current comparison target is the paper's static/simple UC fragment.
Dynamic party or session creation, adaptive topology, and a full translation
to Canetti ITMs are not claimed by the present layer.

## Three Relations That Must Remain Distinct

1. `OpenProcessActivationEquiv` compares coarse activation structure. It
   hides internal scheduler steps and forgets packet/action identity and
   sampler effects.
2. Boundary or execution equivalence preserves whatever a chosen admissible
   observer exposes. A downstream semantics must prove its own invariance
   under scheduler reassociation and structural factorization.
3. Asymptotic computational indistinguishability relates security-parameter
   families when their distinguishing distance is negligible.

There is no general implication from (1) to (2), or from (2) to a particular
computational execution, without a named adequacy theorem. In particular,
the activation-equivalence factorization theorems in
`OpenProcessFactorization.lean` are not UC security observations.

## Paper-To-Code Ledger

| Paper surface | PolyFun surface | Status |
| --- | --- | --- |
| symmetric monoidal category `C` of interactive systems | `OpenTheory`, with `par`, `wire`, and a granular lawfulness ladder | Candidate model of the stated boundary equations; no Mathlib categorical equivalence is asserted. The free syntax models satisfy the strict laws, while `openTheory` is only `IsLawful` strictly and satisfies the monoidal, traced, and compact-closed laws up to `OpenProcessActivationEquiv`. `HasPlugFactorization` isolates the five factorization equalities the composition theorems consume without requiring unit or identity-wire operations. No strict or sampler-aware factorization instance for the process model follows from activation equivalence. The quotient by activation equivalence satisfies the strict `HasPlugWireFactor` class; this is equality of coarse activation classes, with no additional observation adequacy claim. The sampler-coherence layer proves `par_assoc`, `par_comm`, `wire_comm`, and the plug laws under explicit scheduler-transport hypotheses |
| backdoor category `C_bd` | adversarial ports can be represented by ordinary typed boundary components | Representation strategy only. The construction and its quotient are formalized over a monoidal category in the categorical-core rows below; no translation between them and open systems is proved |
| nested `D_real ⊆ D_bd` | ordered `SubTheory` values | Structural carrier plus `realizableSubTheory` / `generatedRealizableSubTheory`; corruption and concrete efficiency still require explicit instances |
| corruption restriction defining `D_real` | `CorruptionModel`, `MomentaryCorruption` | Vocabulary only; no bridge to `SubTheory.mem` |
| resources/states | open objects closed against contexts | Conceptual correspondence; no translation theorem to the paper's state category |
| Definition III.3 equivalence closed by composition | `Observation` plus `RespectsPlugComm` and `RespectsFactorization`; graded form `Indist` with `Indist.IsMapClosed`, `IsParClosed` and `IsWireClosed` | Structural interface implemented; in-repo constructors are equality, coarse activation equivalence, and conditional sampled-path equivalence. A packet/action-aware or execution-distribution security observation remains open. `Indist` grades the relation: reflexive at `0`, symmetric, grades adding along chains, and closure keeping the grade; `Indist.par_compose` and `Indist.wire_compose` give the paper's two-sided form. `Indist.ofObservation` makes contextual emulation at any observation that respects factorization an instance. PolyFun proves no graded instance from a semantics; the counting test `distIndist` checks that a distance bound fits the structure |
| Definition III.4 secure emulation | `ConvEmulates`, `ConvEmulatesVia`, `SecureEmulation`; context-transformer forms `UCSecure`, `UCSecureWithin`, `SecurelyEmulates`, `SecurelyEmulatesWithin` | Converter formulation implemented between two resources: the simulator is an open system wired onto the ideal backdoor, and `SecureEmulation` has the paper's order, for every adversary some simulator. It is stated for two systems rather than for a protocol morphism between resources, and no equivalence with the paper's backdoor category is proved. At an observation that respects factorization, converter emulation with equal backdoors is `UCSecure` over the converter simulator space (`convEmulates_ofObservation_iff_ucSecure`) and implies `SecurelyEmulates`; the converse fails (see [converter emulation](#converter-emulation)). `Emulates` is the stronger symmetric special case with the identity transformer |
| Theorems III.11--III.12 composition | `ConvEmulatesVia.{trans,wire_context}`; `Emulates{,Within}.{par,wire,plug}_compose` | Sequential composition is proved for converter emulation: `ConvEmulatesVia.wire_context` keeps the converter when a context is wired onto the honest boundary (Theorem III.12 for a protocol whose own backdoor stays on its honest side), and `ConvEmulatesVia.trans` composes converters with grades adding. Parallel composition of converter emulations, and moving a protocol's own backdoor into the adversary boundary, use equations that move a boundary map mixing the two outer sides of a `wire` inside it (an interchange law between `par` and `wire`, and an associator law). The ladder does not state them, so both remain open; [Converter](../../PolyFun/Interaction/Open/Converter.lean) records the equations. `Emulates` composes in parallel and by wiring. Over a monoidal category, Theorem III.12 is proved in the categorical-core rows below |
| Theorem III.7 and Lemma IV.3 dummy/mux | `ConvEmulatesVia.wire_adversary`, `ConvEmulatesVia.of_dummy`, `convEmulates_iff_secureEmulation` | Theorem III.7 is proved for converter emulation: the converter `S` gives the simulator `T.wire S A` in an `IsTraced` theory with a wire-closed `Indist`. The converse, through the dummy adversary `idWire B`, needs `IsCompactClosed`, so the two judgments coincide in compact closed theories. A test shows that wire closure is needed. Lemma IV.3 is open: there is no concrete mux/demux. Over a monoidal category, Theorem III.7 is also proved in the categorical-core rows below |
| Theorem III.14 global subroutines | `ConvEmulatesWithGlobal`, `ConvEmulatesWithGlobal.wire_outer`; `OpenTheory.withGlobal`, `SecurelyEmulatesWithGlobal`, `EmulatesWithGlobal{,Within}` | The shape of the theorem is proved for converter emulation. The global resource, with the routing that keeps the protocol's honest face exposed, is a context on the honest boundary; an outer protocol on its world-facing boundary keeps the converter. Building that context from a bare resource needs `par` with an identity wire and is not provided. For the context-transformer judgment, outer composition is proved only for the stronger symmetric `EmulatesWithGlobal` premise |
| Section IV-C efficient networks | `OpenProcess.StructuralBoundary`, `IsRealizabilityClosed` (four lens certificates), and realizability sub-theories | Structural bridge implemented with composite closure derived generically through the product-state combinator; concrete PPT certificates and network-collapse theorems remain open |
| Theorem IV.6 ITM translation | generic `Party`; no identity frontend | Open; identities are a translation surface, not part of core `OpenTheory` semantics, so no `(sid, pid)` addressing is built in |
| Appendix A emulation preorder and Grothendieck SMC | `ConvEmulates.{refl,trans}`; `SecurelyEmulates`, `securelyEmulatesPreorder`, `SecurelyEmulatesWithin` | Converters are the structural simulator morphisms. Converter emulation is reflexive at grade `0` (converter `idWire B`) and transitive with grades adding (converter `T.wire S₂ S₁`), across systems with different backdoors; a preorder is also proved for the context-transformer judgment. `par` monotonicity, the resource translation, and Grothendieck packaging remain open |
| Categorical core: `C_bd` and the identification (III.1) | `Categorical.BdHom`, `BdHom.Equiv`, `CoParaCell`, `BdCat` in [`Categorical/Backdoor.lean`](../../PolyFun/Interaction/Open/Categorical/Backdoor.lean) | Implemented over any Mathlib monoidal category: composition with backdoor `g.bd ⊗ f.bd`, the quotient category `BdCat`, coPara 2-cells with horizontal composition, and `BdHom.equiv_iff_nonempty_iso` (equivalence is an invertible 2-cell). The monoidal product on `C_bd`, which needs a braiding, is not formalized |
| Categorical core: Definitions III.2–III.4 | `Categorical.StateIndist`, `SecureEmulation`, `IsSimulator`, `IsDummySimulator` in [`Categorical/SecureEmulation.lean`](../../PolyFun/Interaction/Open/Categorical/SecureEmulation.lean) | Implemented over any Mathlib monoidal category. The monoidal-product axiom of III.3 is derived (`StateIndist.rel_tensor`). Protocols range over every backdoored morphism; the `D_real ⊆ D_bd` restriction is left to the consumer |
| Categorical core: Proposition III.6, Theorem III.7, Corollary III.9 | `IsSimulator.congr`, `SecureEmulation.congr`, `BdCat.SecureEmulation`, `IsDummySimulator.isSimulator`, `IsSimulator.isDummySimulator`, `IsDummySimulator.of_retraction` | Proved, with the transported and dummy simulators named in the statements |
| Categorical core: Theorems III.11–III.12 | `IsDummySimulator.comp`, `isDummySimulator_id`, `IsDummySimulator.uc_composition`, `SecureEmulation.uc_composition` | Theorem III.12 and the sequential half of III.11 are proved. The parallel half of III.11, the symmetric monoidal category of resources, and Theorem III.14 remain open; they need the braiding |

`Leakage` is deliberately absent from the `C_bd` row: snapshot leakage and an
explicit adversarial output interface are not interchangeable constructions.

The categorical-core rows state Section III over an arbitrary Mathlib monoidal category, separately
from `OpenTheory`. No translation between open systems and backdoored morphisms is proved. A
`StateIndist` instance for a concrete execution model is left to the consumer. In `Type` with
equality, a simulator sees the state, so `StateIndist.eq` cannot express hiding
([examples](../../PolyFunTest/Interaction/Open/Categorical/SecureEmulationExamples.lean)).

## Contexts Of Open Systems

A frame of an open theory is one composition step around a hole: adapting the boundary of the
hole, or placing or wiring a fixed system beside it (`OpenTheory.Frame`). A context is a path of
frames from the boundary of the hole to the boundary of the whole, a `Quiver.Path` in the quiver
whose vertices are the boundaries (`OpenTheory.Hole`) and whose arrows are the frames
(`OpenTheory.Context`, in
[`OpenTheory/Context.lean`](../../PolyFun/Interaction/Open/OpenTheory/Context.lean)).
`Context.fill` puts a system in the hole, and `Context.residual` turns an environment of the
whole into an environment of the hole through the residual context formers. Contexts compose by
`Quiver.Path.comp` (`Context.fill_comp`, `Context.residual_comp`). In a theory with plug
factorization, closing a filled context is closing the system in the hole against the residual
environment (`Context.close_fill`), and the same holds up to an observation that respects
factorization (`Context.rel_close_fill`). So contextual emulation is preserved by filling any
context (`Emulates.fill`), and its congruences under `map`, `par` and `wire` are contexts of one
frame. A context adds proof obligations, not environments: the environment during a run is not
modelled.

## Converter Emulation

[Converter](../../PolyFun/Interaction/Open/Converter.lean) states secure emulation with the
simulator as an open system. A system `real : T.Obj (tensor Δ B)` exposes an honest boundary
`Δ` and a backdoor `B`; an ideal system exposes `tensor Δ B'`. A converter
`S : T.Obj (tensor (swap B') B)` is wired onto the ideal backdoor, and `ConvEmulates I ε real
ideal` asks for one converter with `real` and `T.wire ideal S` related at grade `ε` by an
[`Indist`](../../PolyFun/Interaction/Open/Indist.lean). The converter never sees `Δ`. This is
also the shape of a construction in the constructive cryptography of
[Maurer and Renner](../../REFERENCES.md#mr11--maurer-and-renner-abstract-cryptography).

The context-transformer judgment `SecurelyEmulates` lets its simulator rewrite the whole
closing context, so the simulator may depend on the environment. At an observation that
respects factorization a converter `S` acts on contexts as `T.wireContextLeft S`, so
converter emulation implies `SecurelyEmulates`. The converse fails.
`SecurelyEmulates.of_forall_exists_rel` shows that every system securely emulates `ideal`
once contexts can reproduce every closed system against `ideal`. The
[converter examples](../../PolyFunTest/Interaction/Open/ConverterExamples.lean) take the counting
theory, in which systems are numbers of atoms and every composition adds counts. It satisfies
the whole strict ladder through `HasPlugWireFactor`. They observe counts only through whether
they are at most one. There `0` securely emulates `1`: the simulator replaces a context `K`
by `0` when `K` is at most one and keeps it otherwise. But `0` does not converter-emulate `1`
at any grade. Under the context `1`, the real side closes to one atom and the ideal side,
whatever the converter, to at least two. The observation is not a
congruence for addition. Were it one, the context transformer's choice for the empty context
would already be a converter that works for every context.

In this model the separation comes from the simulator's dependence on the context, not from
its access to `Δ`, because the counting theory ignores boundaries. The type of `S` rules out
access to `Δ`; the free-model examples in the same file instantiate that type in `Expr.theory`.

## Corruption Bookkeeping And Observation

`MomentaryCorruption` uses an abstract identity type `M : Type`; pair identities
are supplied as `M := Sid × Pid`. Decidable equality is needed by the updates
and canonical reaction, while the alphabet, state, and process types do not
require it.

`compromise m` marks the current epoch and sets a current corruption flag.
`refresh m` clears that flag and advances the counter, preserving every recorded
compromise flag. Arbitrary `State M` values may already mark future epochs;
properties of event histories need an invariant from `State.init`.

`EnvOpenProcess` pairs a process with a reaction on a separate state. Its
consumer connects those reactions to execution. `CorruptionModel.Process`
fixes the event and state types, while each value still supplies its own
reaction; `OpenProcess.withMomentaryCorruption` supplies the canonical one.

`SnapshotLeakable` provides only a per-party projection. Consumers choose when
to evaluate it and prove any relationship between observations, compromise
flags, or simulator behavior. Neither it nor the bookkeeping updates establish
leakage adequacy, key refresh, or post-compromise security. These are explicit
downstream obligations in a concrete semantics, as illustrated by
[CJSV22](../../REFERENCES.md#cjsv22--canetti-jain-swanberg-varia-end-to-end-secure-messaging).

Ordinary-import examples in
[`MomentaryCorruption.lean`](../../PolyFunTest/Interaction/Open/MomentaryCorruption.lean)
check identity renaming, empty and pair identities, and the bookkeeping and
projection contracts.

## Family Construction

`OpenTheory.pi` packages `T : ι → OpenTheory` pointwise. It lets a downstream
cryptographic development put one equivalence relation on closed-system
families while keeping the index semantically opaque in PolyFun. Every tier of
the strict lawfulness hierarchy lifts pointwise. `SubTheory.pi` lifts
pointwise membership, but polynomial-time membership will normally be a
custom family-level predicate because one witness and one bound must control
all security parameters.

## Quotient Theories

`OpenTheory.quotient T E` quotients a theory by a congruence
`E : OpenTheory.Congruence T` (a setoid on each boundary's objects preserved by
the operations). A theory whose coherence laws hold only up to `E` satisfies the
laws modulo `E` (`IsLawfulMod E`, …, `HasPlugWireFactorMod E`,
`HasPlugFactorizationMod E`), and each of those lifts to the strict class on
the quotient; a strict theory satisfies every law modulo any congruence. The
free syntax model is exactly this construction: `Expr.theory` is the quotient
of `Raw.theory` by `Raw.congruence`, whose laws modulo the congruence are the
constructors of `Raw.Equiv`. Its `Expr` facade keeps the reducible carrier,
map/par/wire operations, and named law instances. `Expr.theory_plug` identifies
the lifted plug with the derived `Expr.plug` operation propositionally.

Observations cross the quotient by `Observation.comap` and
`Observation.descend`; equality of classes pulls back to the congruence at the
empty boundary (`Observation.comap_eq_rel`), and `Emulates.quotient_iff`
identifies emulation of classes with emulation of representatives. This does
not identify contextual emulation with equality of classes: closing contexts
may forget distinctions. `Observation.descend` requires the congruence to
imply the observation; equality of representatives generally cannot descend
through a nontrivial congruence. Because `RespectsFactorization` pulls back
along `comap`, a theory whose laws hold
modulo `E` gets the whole `Emulates` composition suite at any observation that
factors through its quotient, without carrying coherence hypotheses through
every client. `OpenProcessQuotient` does this for the process models: the
activation quotient `openTheory ⧸ activationCongruence` is a strict
`HasPlugWireFactor` theory, the sampler quotient satisfies
`HasPlugFactorization` under the three scheduler-transport facts, and the
mass-aware sampler quotient (whose congruence also fixes scheduler mass)
satisfies it under `BinaryScheduler.IsCoherent`. Both sampler congruences
require a lawful monad and a bind-congruent relation family (`R.IsBindCongr`).
`Observation.activation` and `Observation.sampler` are the pull-backs of
equality on the respective quotients. On the scheduled quotient, equality also retains mass; its pull-back
is `Observation.ofCongruence`, while `Observation.scheduledSampler` forgets
mass and can relate distinct classes. These quotients add no probabilistic
or cryptographic adequacy claim.

## Quantitative Emulation At A Test Boundary

[`EmulatesObs`](../../PolyFun/Interaction/Open/EmulatesObs.lean) grades emulation by a distance
and observes at a boundary `Ω` rather than on closed systems. A test of a system on `Δ` is a
system on `Δ.swap ⊗ Ω`; the run is `T.seq W K`, and an observation map with an extended
pseudometric `ObsDist` compares runs. `EmulatesObs D obs ε real ideal` bounds that distance by
`ε` for every test. It is reflexive at `0`, symmetric, satisfies the triangle inequality with
the bounds added, and is closed under sequential composition in every traced theory. Closure
under `map`, `par` and `wire` takes `OpenTheory.TestFactorization T Ω`, and the composition
theorems add the bounds.

Observing at a boundary matters when closed systems carry no information. In an open theory
whose closed systems form a single element, which can happen for an open theory built from the
Int construction on a traced category, every `Observation` identifies all systems, so `Emulates`
holds for every pair. A one-bit test
boundary still separates them; `PolyFunTest/Interaction/Open/EmulatesObsExamples.lean` checks
this on a small theory.

The module is ported from CatCrypt-core (`CatCryptCore/Crypto/OpenTheoryObs.lean`), with its MIT
notice in `LICENSES/CatCrypt-MIT.txt`.

[`Indist.ofEmulatesObs`](../../PolyFun/Interaction/Open/EmulatesObsIndist.lean) reads test-boundary
emulation as an `Indist T ℝ≥0∞`. It is map-closed under `TestFactorization`, and par- and
wire-closed in monoidal and traced theories, so the theorems of
[converter emulation](#converter-emulation) apply to it at a grade `ε`.

## Reactive Execution And Exact Behavior

[`ReactiveProcess`](../../PolyFun/Interaction/Execution/ReactiveProcess.lean) expresses local effects,
receiving, sending, local work, and yielding as one polynomial. Receiving has typed incoming
packets as directions, so actual input selects the continuation. `Process` is a
`DynComputation`; `Behavior` is a `Resumption`. `boundaryLens` reuses the established
input/output variance, and `denote_mapBoundary` identifies its resumption semantics.

[`ReactiveNetwork`](../../PolyFun/Interaction/Execution/ReactiveNetwork.lean) assigns stable identities
separate effect and packet interfaces, routes sends into typed mailboxes or the external
boundary, and threads one shared service state. Its token and FIFO runners retain residual
machines, pending traffic, terminal abort/return outcomes, the control holder, and elapsed
activations. Every tick, yield, delivery, or blocked activation consumes fuel. An atomic
handler's internal cost remains a separate obligation. External input enters through an
explicit ingress map; the security layer must constrain who may inject which input.

[`Transport`](../../PolyFun/Interaction/Execution/ReactiveNetwork/Transport.lean) proves that a
bijection of identities transports actual execution under both policies. The dependent
packets, initialization, schedules, token holder, and effects move together. This supplies
renaming and regrouping of an existing flat diagram. `runToken_reindex_cast` and
`runFIFO_reindex_cast` consume a proved graph equality to transport complete residual
configurations through factorization. These results do not resample a scheduler.

[`Diagram`](../../PolyFun/Interaction/Execution/ReactiveNetwork/Diagram.lean) separates typed
components and routes from selection of the global environment. Its `map`, `par`, `wire`,
and derived `plug` preserve component machines. The
[factorization laws](../../PolyFun/Interaction/Execution/ReactiveNetwork/Factorization.lean) and
[right-component laws](../../PolyFun/Interaction/Execution/ReactiveNetwork/Factorization/Right.lean)
prove plug symmetry, boundary-map transport, and all four parallel/wired closure
factorizations as graph equalities after explicit component bijections. The `Network`
versions retain the environment selected in the closing context. These are direct routing
theorems, independent of the activation quotient of `OpenProcess` and its scheduler
hypotheses.

[`Assembly`](../../PolyFun/Interaction/Execution/ReactiveNetwork/Assembly.lean) bundles a finite
diagram and compiles `OpenSyntax.Raw` using its existing universal interpretation.
`idWire` is a persistent receive/send forwarding machine. The
[assembly regressions](../../PolyFunTest/Interaction/Execution/ReactiveAssembly.lean) distinguish
its charged eight-step echo from a direct four-step exchange. No timed snake equation
is assumed. The [factorization consumer](../../PolyFunTest/Interaction/Execution/ReactiveFactorization.lean)
transports every token prefix and arbitrary FIFO schedules for a context communicating with
two separate machines. The echo tests refute retaining the old schedule after node relabeling.

[`HandledDiagram`](../../PolyFun/Interaction/Execution/ReactiveNetwork/HandledDiagram.lean) and
[`HandledAssembly`](../../PolyFun/Interaction/Execution/ReactiveNetwork/HandledAssembly.lean) carry
each component's actual polynomial-operation interpreter as intrinsic data. Raw compilation,
parallel composition, wiring, and all four closure factorizations preserve those interpreters.
The public token and FIFO observation equations use the actual runners; FIFO schedules follow
the component bijections. `atom_plug_atom` normalizes direct two-machine communication without
adding relay nodes. The [handler tests](../../PolyFunTest/Interaction/Execution/ReactiveHandlers.lean)
show that identical unhandled diagrams can return different values and distinguish a failed
interpreter from a successfully executed unfinished prefix. The explicit monad determines
ambient capabilities: a stateless sampler grants no shared-state access, whereas choosing a
shared-state monad grants that capability. Interpreter work still needs separate resource bounds.

[`Behavior`](../../PolyFun/Interaction/Execution/ReactiveNetwork/Behavior.lean) proves exact adequacy:
`runFIFO_behavior` and `runToken_behavior` commute execution with the map from private states
to cofree behavior, in any lawful effect monad. Initialization and terminal observations
also commute. This hides **state representation**, while retaining every effect operation,
packet, delay, and fuel unit. It is not a theorem identifying arbitrary effectful handlers
with pure cofree matter, and it does not make the behavior network into a lawful
monoidal/traced `OpenTheory` automatically.

[`Serial`](../../PolyFun/Interaction/Execution/ReactiveNetwork/Serial.lean) gives a deliberately
restricted policy comparison: from an empty pending queue, `runSerial_eq_runToken` identifies
every finite serial FIFO prefix with the corresponding token prefix, retaining one extra
delivery activation per round in the complete residual state. The proof works in any lawful
monad, including failure, without assuming effect normalization. Arbitrary FIFO schedules can
behave differently. The
[echo regressions](../../PolyFunTest/Interaction/Execution/ReactiveNetwork.lean) exercise actual
input-dependent output, missing delivery, short prefixes, and explicit abort.

The `OpenProcess` model has activation/output episodes but no intrinsic reaction to
incoming packets. It cannot be adapted into a general reactive process without supplying
that behavior. Its activation and sampler quotients retain their documented scope; neither
is upgraded to this reactive semantics by a definitional alias.

[`Budget`](../../PolyFun/Interaction/Execution/ReactiveNetwork/Budget.lean) proves exact elapsed counts
for every successful token/FIFO prefix. Its `TokenBudgetCertificate` combines an invariant,
a decreasing global rank while the environment is unfinished, and explicit nonempty progress.
`runToken_terminal` proves that every successful result after sufficient fuel has a terminal
environment; `runToken_nonempty` rules out obtaining that claim solely through an interpreter
with no possible result. Progress does not assert that all effect branches return. Atomic
interpreter work and runtime implementation costs still require their own witnesses.
The [budget tests](../../PolyFunTest/Interaction/Execution/ReactiveBudget.lean) admit a countdown,
reject an everywhere-failing interpreter, and execute arbitrarily many productive ping-pong
rounds between two actors with two-operation local reactions. That feedback network cannot
have a global certificate, despite its bounded local reactions.

[`Conserving`](../../PolyFun/Interaction/Execution/ReactiveNetwork/Conserving.lean) bounds weighted
work, and through it termination, from per-node certificates.

- **Charges.** A [`Charge`](../../PolyFun/Interaction/Execution/ReactiveNetwork/Charge.lean) weighs
  each activation at the state where it fires. `runTokenCharged` and `runFIFOCharged` execute
  exactly the activations of the unweighted runners and return the work. `runTokenOpen`
  interleaves external inputs with token activations.
- **Credit.** A [`CreditModel`](../../PolyFun/Interaction/Execution/ReactiveNetwork/Credit.lean)
  attaches credit to packets. Senders pay `outbound`, receivers release `inbound`, routing never
  creates credit (`route_le`), and the caller funds each external input.
- **Certificates.** A `Conserving` certificate gives each node a potential on its own local states,
  with the local obligation `pot' + charge + emitted ≤ pot + consumed`.
- **Bounds.** `work_le_initial` bounds the work of every open token execution from the initial
  state by the initial potentials plus the funded ingress credit, at every fuel.
  `work_runFIFO_le` adds an exogenous allowance per delivery.
- **The unit charge.** Conservation makes administrative activations free (finished no-ops and
  blocked receives). The activation count of `elapsed` is therefore not certifiable, and
  `Charge.productive` is the unit charge that is.
- **Termination.** Given charges positive at unfinished focus activations and progress,
  `Conserving.toTokenBudget` returns a `TokenBudgetCertificate` whose rank is twice the network
  total, plus one while a finished non-environment node holds the focus.

The [conservation tests](../../PolyFunTest/Interaction/Execution/ReactiveConservation.lean)
recover the countdown's budget. They also bound a terminating counter/echo feedback loop by its
initial credit, and prove that ping-pong admits no conserving certificate for any positive
charge, credit model, or token invariant (an invariant preserved by token activation) that
contains the initial state.

Three constructions relate conservation to other certificates.

- **Process certificates.** A
  [`ProcessConserving`](../../PolyFun/Interaction/Execution/ReactiveProcess/Conserving.lean)
  certificate mentions one process, its handler, a charge on its states, and credits on its own
  ports, with no network in sight. Placed at the nodes of a network whose credit model agrees,
  process certificates form a conserving certificate for both disciplines under the charge
  `Charge.ofLocal` ([`Local`](../../PolyFun/Interaction/Execution/ReactiveNetwork/Local.lean)).
  Diagram operations preserve components, so the certificates are reused unchanged. Wiring only
  has to respect `route_le`.
- **Import ledgers.**
  [`ImportBounded T`](../../PolyFun/Interaction/Execution/ReactiveNetwork/Import.lean) is a
  ledger shape of the import-bounded runtime of universal composability (`Can20`), with packet
  credit standing in for import and no security parameter. It composes for monotone
  superadditive `T`, which forces `T 0 = 0`. For any monotone `T`, `work_runTokenOpen_le_card`
  bounds the work by the number of nodes times `T` of the import. For `T = id` it is a
  conserving certificate.
- **Input-relative certificates.** An
  [`InputRelative`](../../PolyFun/Interaction/Execution/ReactiveNetwork/InputRelative.lean)
  certificate pays a node's charge from its potential and consumed credit, without constraining
  what it emits (`HUM13`). Such certificates compose only through exchange rates: under the gain
  law `SmallGain` they are conserving in re-denominated credit. Uniform rate 2 and acyclic
  networks (`Acyclic.smallGain`) are instances. The ping-pong nodes are input-relatively
  certified, yet no rates satisfy the law.

The probability-independent
[`RequestNetwork`](../../PolyFun/Interaction/Execution/RequestNetwork.lean) is a separate finite
request/reply specialization: well-founded clients, one outstanding ticket per client, and
an atomic shared handler. Its [serial theorem](../../PolyFun/Interaction/Execution/RequestNetwork/Serial.lean)
preserves result, service state, and transcript for every bounded adaptive client. Trace
erasure is an application of the universal fold's naturality through `WriterT.eraseHom`.
VCVio specializes this API to `OracleSpec`; this extraction alone is not a reactive-network
embedding theorem.

## Equation Surfaces Across The VCVio Seam

Cross-repository proofs should end in named structural or semantic laws. If a
chain of rewrites still needs a final `rfl`, reduction is supplying part of the
contract without naming it. Add the missing equation to the layer that owns
the representation, then consume that equation downstream. Reducer-stable
constructors explicitly documented as such are the exception.

This matters especially for bundled monad instances, dependent function
updates, pointwise theory families, and the passage from a closed structural
system to its observed distribution. The contract should survive changes in
module exposure and instance elaboration without asking VCVio to unfold
PolyFun internals.

The program-logic seam follows the same rule. VCVio presents its expectation reading as an
`MAlgOrdered (OracleComp spec) ℝ≥0∞`, and everything it needs from core's
weakest-precondition framework is a named PolyFun export rather than an unfolding:
`MAlgOrdered.toWPMonad` (with its value `toWPMonad_wp` by `rfl` and its exactness
instance), `ExactWPMonad.dual` for upper bounds, the probabilistic carrier `Set.Iic 1`
through `MAlgOrdered.restrictIic` (with `wp_restrictIic_val` and `restrictIic_triple_iff` as
the contract), `WriterT.MonoidWP.instWPMonad` for its logging layers (`WriterT.wp_apply_eq`),
and the transports of `PolyFun/Control/Monad/Hom/WP.lean` for handler-relative
interpretations. See [`program-logic.md`](program-logic.md).

## Instantiation Gates

The process model supports a computational UC claim only after all of the
following have named proofs. The scheduler obstruction and the conditional
structural implications are named PolyFun lemmas over the abstract
relation family `MonadRelFamily`
(`OpenProcessSamplerEquiv`, `OpenProcessSamplerFactorization`,
`SamplerObservation`); what remains downstream per gate is stated explicitly:

1. **Scheduler transport.** Reassociation does *not* preserve per-step
   scheduling distributions (the source and factored composites select
   `(first, second, context)` with genuinely different coin encodings —
   `sourceSchedule` vs `leftSchedule`/`rightSchedule`), so the sampler-aware
   coherence laws `openTheory_plug_{comm,par_left,par_right,wire_left,
   wire_right}_sampler_equiv` are **conditional** on the transport facts
   `R.rel (sourceDraw σ) (leftDraw σ)`, `R.rel (sourceDraw σ) (rightDraw σ)`,
   and `R`-fairness `R.rel σ (schedulerFlip <$> σ)`. Downstream either proves
   these for its relation family or carries them as standing hypotheses;
   `MonadRelFamily.top` discharges them trivially at the cost of forgetting
   sampler effects. `MonadRelFamily.eq` does not generally discharge them;
   even a deterministic identity-monad scheduler cannot satisfy both
   reassociation facts. Equality of distributional denotations therefore
   needs redesigned scheduler semantics or a deliberately coarser relation.
   `PNat` frontier masses, `BinaryScheduler.IsFlat`, and `scheduledOpenTheory`
   provide the generic redesign boundary: compositions carry the total mass of
   their atomic frontier, binary nodes receive both subtree masses, and a
   downstream scheduler proves that all hierarchical three-way draws denote
   one flat choice. Probability and the concrete proportional scheduler remain
   VCVio responsibilities. For the mass-aware theory `scheduledOpenTheory`,
   `BinaryScheduler.IsCoherent` is the whole obligation:
   `scheduledOpenTheory_plug_{comm,par_left,par_right,wire_left,wire_right}_sampler_equiv`
   and `Observation.respectsFactorization_scheduledSampler` take coherence and
   nothing else. Both theories' laws are instances of the sampler-level shapes
   in `OpenProcessSamplerCoherence`, whose only transport hypothesis is that
   the two nested scheduler draws of a regrouping are `R`-related; sampler
   equivalence is moreover a congruence for the shared-sampler `openTheory`
   operations. Its binary operations require right-continuation congruence
   (`MonadRelFamily.IsBindCongr`); boundary mapping does not. These are laws
   for a fixed scheduler draw. The scheduled observation compares underlying
   processes and does not require equal masses; substitution under a
   mass-sensitive scheduler needs matching masses or an additional transport
   proof. `SamplerCoherenceExamples` instantiates coherence at exact equality
   in Mathlib's `SetM`, where every branch is possible. No identity-monad
   scheduler satisfies exact coherence, as `not_isCoherent_eq_id` shows.
2. **Initial-state correspondence.** The totality fields of
   `OpenProcessSamplerEquiv` guarantee related states in both directions; they
   do not specify a chosen initial state. The regrouping proofs use component
   permutations, which a downstream pointed model can use to establish its
   initial-state correspondence.
3. **Observer adequacy.** The `hInv` premise of
   `Observation.respectsFactorization_of_samplerInvariant`: the downstream
   observation must be invariant under sampler equivalence at its relation
   family. This is the downstream adequacy theorem and is not provable in
   PolyFun by design.
4. **Packet and action adequacy.** `IsSamplerBisimulation` preserves silence
   and external boundary traces for open processes, but `Observation` relates
   closed processes, where those boundary traces are empty. Any claim about
   internal packet/action identity must be proved as part of the downstream
   `hInv` adequacy theorem.
5. **`RespectsFactorization`.** Supplied generically by
   `Observation.respectsFactorization_of_samplerInvariant` from gates 1 and 3;
   `Observation.sampler` is the canonical sampled-path observation obtained
   this way, and `Observation.activation` the unconditional monad-free
   coarsening. Neither is itself a cryptographic security observation.

Efficiency is a separate gate. `StepClass` membership constrains which step
functions are admissible but carries no bound on a whole run.
Allowed PPT contexts require a family-level machine witness, canonical or
provably translatable boundary encodings, state-size accounting, and closure
under the structural compositions consumed by `SubTheory`.

For returning computations, a polynomial run uses the canonical
partial `update?`, not the junk-state convention `updateFlat`, so sequential
bind remains expressible. General dynamical systems instead carry an admissible
partial extension with an enabled-step correctness law; this avoids assuming
decidable equality on decorated type-tree positions. State growth must either be charged
additively or be restricted by an explicit cap whose completeness cost is
documented. Boundary encodings additionally need polynomial translation
invariance and a word-level coding retraction; injectivity alone is not a
complexity-invariant interface. The generic certificates are
`StepClass.PolyTranslatable`, `Boundary.PolyTranslatable`, and
`StepClass.PolyCodable`; a step class of polynomial time must prove their
admissibility fields.

See [realizability](realizability.md) for available certificates and their
remaining downstream obligations.

## Related-Model Lessons

- EasyUC (CSV19) made general structural induction over EasyCrypt modules
  unavailable and required extensive routing loops; its later DSL uses types
  to reject malformed addresses and coroutine violations. Boundaries and
  control transfer therefore remain explicit data here.
- IITM (KTR20) isolates dummy forwarding and replacement of a machine network by one
  efficient machine as real model properties. PolyFun does not assume either
  silently.
- SSProve (HARM+23) demonstrates the value of proving package algebra once;
  Nominal SSProve (LS25-N) demonstrates the modularity cost of global, non-renamable state
  names. PolyFun consequently keeps machine identities out of the structural
  core: `Party` is an abstract type and no addressing scheme is built in.
- Robust-compilation accounts (PKWC24) derive UC composition and dummy results from
  explicit interface axioms. PolyFun follows the same audit discipline:
  abstractions are added when a theorem consumes them, and failed axioms get
  regression counterexamples rather than permissive defaults.
