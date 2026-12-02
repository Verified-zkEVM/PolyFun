/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Execution.ReactiveNetwork.Credit

/-!
# Local conservation certificates on reactive networks

A `Conserving` certificate gives every node a potential on its *own* local states. Its
obligation at each activation the discipline can perform (`Schedulable`) mentions only the acting
node's potential, its charge, the credit it attaches to a sent packet (`emitted`), and the credit
of the packet it consumes (`consumed`):

  `pot id next + charge + emitted ≤ pot id before + consumed`.

Credit moves with packets and routing never creates it. The network total, node potentials plus
credit held by packets, therefore pays for every charge. Deliveries and inputs only move or add
credit. Soundness follows by the potential method `MonadAttach.chargedFoldlM_le`.

Conservation forces activations of finished nodes and blocked receives to be free on invariant
states where those nodes are schedulable. If either kind of activation can occur there, the
unit charge cannot have a certificate. `Charge.productive` assigns zero to these activations
and to FIFO deliveries.

## Main definitions

* `Interaction.Execution.ReactiveNetwork.Schedulable`: the activations a discipline can perform.
* `Interaction.Execution.ReactiveNetwork.Conserving`: per-node potentials with the local
  conservation obligation above.
* `Interaction.Execution.ReactiveNetwork.Conserving.total`: the network total, node potentials plus
  credit held by packets.
* `Interaction.Execution.ReactiveNetwork.Conserving.toTokenBudget`: the global
  `Interaction.Execution.ReactiveNetwork.TokenBudgetCertificate` derived from a certificate with
  an invariant preserved by token steps, positive charges at unfinished focus activations and
  progress. Its rank is twice the total, plus
  one while a finished non-environment node holds the focus: that node's no-op hands control back
  for free.
* `Interaction.Execution.ReactiveNetwork.Conserving.toTokenBudgetOfFocusReady`: under the same
  conditions, if an invariant state's focus is unfinished whenever it is outside the environment,
  the rank is the total itself.

## Main statements

* `Interaction.Execution.ReactiveNetwork.Conserving.total_activate`: on an invariant state,
  a returned activation of a schedulable node decreases the total by at least its charge.
* `Interaction.Execution.ReactiveNetwork.Conserving.total_deliver`: a FIFO delivery leaves the
  network total unchanged.
* `Interaction.Execution.ReactiveNetwork.Conserving.total_input`: input adds its ingress credit to
  the network total.
* `Interaction.Execution.ReactiveNetwork.Conserving.charge_eq_zero_of_finished`: activating a
  schedulable finished node in an invariant state has zero charge.
* `Interaction.Execution.ReactiveNetwork.Conserving.charge_eq_zero_of_blocked`: activating a
  schedulable receive with an empty mailbox in an invariant state has zero charge.
* `Interaction.Execution.ReactiveNetwork.isEmpty_conserving_one_of_finished`: the unit charge has no
  certificate once an invariant state lets the discipline activate a finished node.

For the work bounds, assume the starting state satisfies the invariant and the scheduled
operations preserve it. Each bound is for a result that the runner can return.

* `Interaction.Execution.ReactiveNetwork.Conserving.work_runToken_le`: token work plus the final
  total is at most the starting total for any fuel.
* `Interaction.Execution.ReactiveNetwork.Conserving.work_runFIFO_le`: FIFO work plus the final
  total is at most the starting total plus an allowance for each delivery activation.
* `Interaction.Execution.ReactiveNetwork.Conserving.work_runTokenOpen_le`: work plus the final
  total is at most the starting total plus funded ingress credit.
* `Interaction.Execution.ReactiveNetwork.Conserving.work_le_initial`: from the network's initial
  state, work is at most the sum of its initial node potentials plus funded ingress credit.
* `Interaction.Execution.ReactiveNetwork.Conserving.runToken_terminal`: under the hypotheses of
  `Conserving.toTokenBudget`, from an invariant state, a fuel of at least `2 * total + 1` gives a
  terminal environment in every returned result.
-/

public section

namespace Interaction.Execution.ReactiveNetwork

open PFunctor ReactiveProcess MonadAttach

variable {Node result S : Type} {boundary : PortBoundary}
  {network : Network Node boundary result} [DecidableEq Node]
  {m : Type → Type} [Monad m] [MonadAttach m]

attribute [local implicit_reducible] signature Response

/-- The activations a discipline can perform: token passing activates only the focus. -/
@[expose] def Schedulable (discipline : Discipline) (id : Node) (state : State network S) : Prop :=
  match discipline with
  | .token => id = state.focus
  | .fifo => True

/-- **Local conservation.** Each node's potential, on its own local states, pays for its charge
and for the credit it attaches to a sent packet, out of its decrease plus the credit of the packet
it consumes. -/
structure Conserving (impl : (id : Node) → Handler (StateT S m) (network.effect id))
    (discipline : Discipline) (charge : Charge network S) (credit : CreditModel network)
    (invariant : State network S → Prop) where
  /-- Each node's potential on its own local states. -/
  pot : (id : Node) → (network.component id).State → ℕ
  /-- The local obligation at every activation the discipline can perform. -/
  step : ∀ id state next, invariant state → Schedulable discipline id state →
    CanReturn (activate impl discipline id state) next →
      pot id (next.localState id) + charge (.node id) state + credit.emitted id state ≤
        pot id (state.localState id) + credit.consumed id state

namespace Conserving

variable {impl : (id : Node) → Handler (StateT S m) (network.effect id)}
  {discipline : Discipline} {charge : Charge network S} {credit : CreditModel network}
  {invariant : State network S → Prop}

/-- The network potential: node potentials plus credit held by packets. -/
@[expose] def total [Fintype Node] (c : Conserving impl discipline charge credit invariant)
    (state : State network S) : ℕ :=
  (∑ id, c.pot id (state.localState id)) + credit.held state

/-- **One activation.** The network potential pays the acting node's charge. -/
theorem total_activate [LawfulMonad m] [ExactMonadAttach m] [Fintype Node]
    (c : Conserving impl discipline charge credit invariant) {id : Node}
    {state next : State network S} (hinv : invariant state)
    (hsched : Schedulable discipline id state)
    (h : CanReturn (activate impl discipline id state) next) :
    c.total next + charge (.node id) state ≤ c.total state := by
  have hstep := c.step id state next hinv hsched h
  have hheld := credit.held_activate impl discipline id state next h
  have hframe := sum_frame (fun i s => c.pot i s) state.localState next.localState id
    (fun i hi => localState_activate_of_ne impl discipline id i state next h hi)
  simp only [total]
  omega

/-- An external input raises the network potential by exactly the credit it is funded with. -/
theorem total_input [Fintype Node] (c : Conserving impl discipline charge credit invariant)
    (packet : Interface.Packet boundary.In) (state : State network S) :
    c.total (input packet state) = c.total state + credit.ingress packet := by
  have hloc : (input packet state).localState = state.localState := by
    simp only [input, dispatch]
  simp only [total, hloc, credit.held_input]
  omega

/-- A FIFO delivery moves credit without changing the network potential. -/
theorem total_deliver [Fintype Node] (c : Conserving impl discipline charge credit invariant)
    (state : State network S) : c.total (deliver state) = c.total state := by
  have hloc : (deliver state).localState = state.localState := by
    unfold deliver
    cases state.pending with
    | nil => rfl
    | cons destination rest => cases destination <;> rfl
  simp only [total, hloc, credit.held_deliver]

/-- The initial network potential is the sum of the initial node potentials. -/
theorem total_initial [Fintype Node] (c : Conserving impl discipline charge credit invariant)
    (service : S) :
    c.total (initial network service) = ∑ id, c.pot id ((network.component id).init ()) := by
  simp only [total, credit.held_initial, add_zero]
  rfl

/-! ## Administrative activations are free -/

/-- Conservation forces activations of finished nodes to be free. -/
theorem charge_eq_zero_of_finished [ExactMonadAttach m]
    (c : Conserving impl discipline charge credit invariant)
    {id : Node} {state : State network S} {value : Outcome result}
    (hinv : invariant state) (hsched : Schedulable discipline id state)
    (hout : outcome id state = some value) : charge (.node id) state = 0 := by
  unfold outcome at hout
  rcases hv : (network.component id).view (state.localState id) with result | ⟨action, cont⟩
  · have h : CanReturn (activate impl discipline id state)
        { state with elapsed := state.elapsed + 1, focus := network.environment } := by
      simp only [activate, hv]
      exact ExactMonadAttach.canReturn_pure _
    have hstep := c.step id state _ hinv hsched h
    simp only [CreditModel.emitted, CreditModel.consumed, hv] at hstep
    omega
  · simp [hv] at hout

/-- Conservation forces blocked receives, which change nothing, to be free. -/
theorem charge_eq_zero_of_blocked [ExactMonadAttach m]
    (c : Conserving impl discipline charge credit invariant)
    {id : Node} {state : State network S}
    {cont : Interface.Packet (network.ports id).In → (network.component id).State}
    (hinv : invariant state) (hsched : Schedulable discipline id state)
    (hv : (network.component id).view (state.localState id) = .inr ⟨.receive, cont⟩)
    (hq : state.inbox id = []) : charge (.node id) state = 0 := by
  have h : CanReturn (activate impl discipline id state)
      { state with elapsed := state.elapsed + 1 } := by
    simp only [activate, hv, hq]
    exact ExactMonadAttach.canReturn_pure _
  have hstep := c.step id state _ hinv hsched h
  simp only [CreditModel.emitted, CreditModel.consumed, hv, hq] at hstep
  omega

end Conserving

/-- The unit charge counted by `State.elapsed` is not conservation-certifiable once an invariant
state lets the discipline activate a finished node: conservation makes that activation free. -/
theorem isEmpty_conserving_one_of_finished [ExactMonadAttach m]
    {impl : (id : Node) → Handler (StateT S m) (network.effect id)} {discipline : Discipline}
    {credit : CreditModel network} {invariant : State network S → Prop} {id : Node}
    {state : State network S} {value : Outcome result} (hinv : invariant state)
    (hsched : Schedulable discipline id state) (hout : outcome id state = some value) :
    IsEmpty (Conserving impl discipline Charge.one credit invariant) :=
  ⟨fun c => by simpa [Charge.one] using c.charge_eq_zero_of_finished hinv hsched hout⟩

/-! ## Executions -/

section Executions

/-- Token passing keeps the invariant. -/
@[expose] def TokenInvariant (impl : (id : Node) → Handler (StateT S m) (network.effect id))
    (invariant : State network S → Prop) : Prop :=
  ∀ state next, invariant state →
    CanReturn (activate impl .token state.focus state) next → invariant next

/-- FIFO execution keeps the invariant. -/
@[expose] def FIFOInvariant (impl : (id : Node) → Handler (StateT S m) (network.effect id))
    (invariant : State network S → Prop) : Prop :=
  ∀ activation state next, invariant state →
    CanReturn (fifoStep impl activation state) next → invariant next

/-- The exogenous allowance of a FIFO activation: deliveries are paid by the scheduler. -/
private def deliveryAllowance (δ : ℕ) : Activation Node → ℕ
  | .node _ => 0
  | .deliver => δ

private theorem sum_deliveryAllowance (δ : ℕ) (schedule : List (Activation Node)) :
    (schedule.map (deliveryAllowance δ)).sum = δ * schedule.count .deliver := by
  induction schedule with
  | nil => simp
  | cons activation rest ih =>
    cases activation with
    | node id => simp [deliveryAllowance, ih]
    | deliver =>
      simp only [List.map_cons, deliveryAllowance, List.sum_cons, ih, List.count_cons_self,
        Nat.mul_succ]
      omega

end Executions

/-! ## Soundness along executions -/

namespace Conserving

variable [LawfulMonad m] [ExactMonadAttach m]
  {impl : (id : Node) → Handler (StateT S m) (network.effect id)}
  {charge : Charge network S} {credit : CreditModel network}
  {invariant : State network S → Prop} [Fintype Node]

/-- **Token soundness.** The weighted work of every token result, plus the final network
potential, is at most the initial network potential, whatever the fuel. -/
theorem work_runToken_le (c : Conserving impl .token charge credit invariant)
    (preserves : TokenInvariant impl invariant) {fuel : ℕ} {state next : State network S}
    {work : ℕ} (hinv : invariant state)
    (h : CanReturn (runTokenCharged impl charge fuel state) (next, work)) :
    work + c.total next ≤ c.total state := by
  have := chargedFoldlM_le invariant c.total (fun _ => 0)
    (fun _ s s' hs hstep => ⟨preserves s s' hs hstep, by
      simpa using c.total_activate hs rfl hstep⟩) _ state next work hinv h
  simpa using this.2

/-- For a returned FIFO run from an invariant state, work plus the final total is at most the
starting total plus a bound for each delivery activation. FIFO steps must preserve the
invariant, and the allowance must bound the charge of every delivery from an invariant state.
Node activations decrease the total by at least their charge. Deliveries preserve the total,
and the allowance covers their charges. -/
theorem work_runFIFO_le (c : Conserving impl .fifo charge credit invariant)
    (preserves : FIFOInvariant impl invariant) (δ : ℕ)
    (hdeliver : ∀ state, invariant state → charge .deliver state ≤ δ)
    {schedule : List (Activation Node)} {state next : State network S} {work : ℕ}
    (hinv : invariant state)
    (h : CanReturn (runFIFOCharged impl charge schedule state) (next, work)) :
    work + c.total next ≤ c.total state + δ * schedule.count .deliver := by
  have := chargedFoldlM_le invariant c.total (deliveryAllowance δ)
    (fun activation s s' hs hstep => ⟨preserves activation s s' hs hstep, by
      cases activation with
      | node id => simpa [deliveryAllowance] using c.total_activate hs trivial hstep
      | deliver =>
        have heq : s' = deliver s := canReturn_pure_iff.mp hstep
        subst heq
        rw [c.total_deliver]
        simpa [deliveryAllowance] using hdeliver s hs⟩) _ state next work hinv h
  rw [← sum_deliveryAllowance]
  exact this.2

/-- **Open soundness.** Along any interleaving of inputs and token activations, work plus the
final network potential is at most the initial potential plus the funded ingress credit. -/
theorem work_runTokenOpen_le (c : Conserving impl .token charge credit invariant)
    (preserves : TokenInvariant impl invariant)
    (preserves_input : ∀ packet state, invariant state → invariant (input packet state))
    {events : List (TokenEvent boundary)} {state next : State network S} {work : ℕ}
    (hinv : invariant state)
    (h : CanReturn (runTokenOpen impl charge events state) (next, work)) :
    work + c.total next ≤ c.total state + (events.map credit.funded).sum := by
  refine (chargedFoldlM_le invariant c.total credit.funded
    (fun event s s' hs hstep => ?_) _ state next work hinv h).2
  cases event with
  | input packet =>
    have heq : s' = input packet s := canReturn_pure_iff.mp hstep
    subst heq
    refine ⟨preserves_input packet s hs, ?_⟩
    simp [tokenEventCharge, CreditModel.funded, c.total_input]
  | step =>
    exact ⟨preserves s s' hs hstep, by
      simpa [tokenEventCharge, CreditModel.funded] using c.total_activate hs rfl hstep⟩

/-- **The headline bound.** From the initial state, the total weighted work of any open token
execution is at most the sum of the nodes' initial potentials plus the funded ingress credit. -/
theorem work_le_initial (c : Conserving impl .token charge credit invariant)
    (preserves : TokenInvariant impl invariant)
    (preserves_input : ∀ packet state, invariant state → invariant (input packet state))
    {service : S} (hinit : invariant (initial network service))
    {events : List (TokenEvent boundary)} {next : State network S} {work : ℕ}
    (h : CanReturn (runTokenOpen impl charge events (initial network service)) (next, work)) :
    work ≤ (∑ id, c.pot id ((network.component id).init ())) +
      (events.map credit.funded).sum := by
  have := c.work_runTokenOpen_le preserves preserves_input hinit h
  rw [c.total_initial] at this
  omega

/-! ## The global certificate as a corollary -/

/-- A conserving certificate with positive charges at unfinished focus activations, and progress,
yields a global token budget. The rank is twice the network potential, plus one while a finished
non-environment node holds the focus: its no-op activation is free under conservation, and the
extra unit pays for handing control back. -/
@[expose] def toTokenBudget (c : Conserving impl .token charge credit invariant)
    (preserves : TokenInvariant impl invariant)
    (positive : ∀ state, invariant state → outcome state.focus state = none →
      1 ≤ charge (.node state.focus) state)
    (progress : ∀ state, invariant state →
      ∃ next, CanReturn (activate impl .token state.focus state) next) :
    TokenBudgetCertificate impl invariant where
  rank state := 2 * c.total state +
    if state.focus ≠ network.environment ∧ (outcome state.focus state).isSome then 1 else 0
  zero state hinv hz := by
    cases henv : outcome network.environment state with
    | some value => exact ⟨value, rfl⟩
    | none =>
      exfalso
      have hf : outcome state.focus state = none := by
        by_cases heq : state.focus = network.environment
        · rw [heq]
          exact henv
        · cases hfo : outcome state.focus state with
          | none => rfl
          | some value =>
            rw [hfo] at hz
            simp [heq] at hz
      obtain ⟨next, h⟩ := progress state hinv
      have htot := c.total_activate hinv rfl h
      have hpos := positive state hinv hf
      have hbonus : (if state.focus ≠ network.environment ∧ (outcome state.focus state).isSome
          then 1 else 0) = 0 := by simp [hf]
      omega
  preserves := preserves
  decreases state next hinv henv h := by
    have hle : (if next.focus ≠ network.environment ∧ (outcome next.focus next).isSome
        then 1 else 0) ≤ 1 := by split_ifs <;> omega
    obtain hf | ⟨value, hf⟩ : outcome state.focus state = none ∨
        ∃ value, outcome state.focus state = some value := by
      cases outcome state.focus state
      · exact .inl rfl
      · exact .inr ⟨_, rfl⟩
    · have htot := c.total_activate hinv rfl h
      have hpos := positive state hinv hf
      have hbonus : (if state.focus ≠ network.environment ∧ (outcome state.focus state).isSome
          then 1 else 0) = 0 := by simp [hf]
      omega
    · have hne : state.focus ≠ network.environment := by
        intro heq
        rw [heq, henv] at hf
        cases hf
      obtain ⟨hfocus, hloc, hinbox, hpend, hout⟩ :=
        activate_of_finished impl .token state.focus state next value hf h
      have htot : c.total next = c.total state := by
        simp only [total, hloc, credit.held_congr hinbox hpend hout]
      have hbonus : (if state.focus ≠ network.environment ∧ (outcome state.focus state).isSome
          then 1 else 0) = 1 := by simp [hf, hne]
      have hbonus' : (if next.focus ≠ network.environment ∧ (outcome next.focus next).isSome
          then 1 else 0) = 0 := by simp [hfocus]
      omega
  progress := progress

/-- When only the environment can hold the focus while finished, the network potential itself is
a global token rank. -/
@[expose] def toTokenBudgetOfFocusReady (c : Conserving impl .token charge credit invariant)
    (preserves : TokenInvariant impl invariant)
    (positive : ∀ state, invariant state → outcome state.focus state = none →
      1 ≤ charge (.node state.focus) state)
    (ready : ∀ state, invariant state → state.focus ≠ network.environment →
      outcome state.focus state = none)
    (progress : ∀ state, invariant state →
      ∃ next, CanReturn (activate impl .token state.focus state) next) :
    TokenBudgetCertificate impl invariant where
  rank := c.total
  zero state hinv hz := by
    cases henv : outcome network.environment state with
    | some value => exact ⟨value, rfl⟩
    | none =>
      exfalso
      have hf : outcome state.focus state = none := by
        by_cases heq : state.focus = network.environment
        · rw [heq]
          exact henv
        · exact ready state hinv heq
      obtain ⟨next, h⟩ := progress state hinv
      have htot := c.total_activate hinv rfl h
      have hpos := positive state hinv hf
      omega
  preserves := preserves
  decreases state next hinv henv h := by
    have hf : outcome state.focus state = none := by
      by_cases heq : state.focus = network.environment
      · rw [heq]
        exact henv
      · exact ready state hinv heq
    have htot := c.total_activate hinv rfl h
    have hpos := positive state hinv hf
    omega
  progress := progress

/-- Conservation with positive charges and progress proves completion within
`2 · total + 1` token activations. -/
theorem runToken_terminal (c : Conserving impl .token charge credit invariant)
    (preserves : TokenInvariant impl invariant)
    (positive : ∀ state, invariant state → outcome state.focus state = none →
      1 ≤ charge (.node state.focus) state)
    (progress : ∀ state, invariant state →
      ∃ next, CanReturn (activate impl .token state.focus state) next)
    {fuel : ℕ} {state next : State network S} (hinv : invariant state)
    (hfuel : 2 * c.total state + 1 ≤ fuel) (h : CanReturn (runToken impl fuel state) next) :
    ∃ value, outcome network.environment next = some value := by
  refine (c.toTokenBudget preserves positive progress).runToken_terminal fuel state next hinv
    ?_ h
  change 2 * c.total state + _ ≤ fuel
  split_ifs <;> omega

end Conserving

end Interaction.Execution.ReactiveNetwork
