/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cost.Value
public import PolyFun.PFunctor.Free.Path.Charge
public import PolyFun.PFunctor.Handler.Free
public import PolyFun.PFunctor.Handler.Instrumentation.Free
public import PolyFun.PFunctor.Handler.Sum
public import Mathlib.Control.Monad.Writer

/-!
# Charges through handlers

A handler implements the calls of an interface `P`. This module relates the charge bounds and
costs of `PolyFun.PFunctor.Free.Cost` to the runs of programs through handlers.

## Handlers implemented by free programs

`h.WithinCharge d c` says that the implementation `h a` of each call at `a` stays within `c a`
under the target charge `d`. Simulating a program within budget through such a handler stays
within the same budget (`FreeM.IsChargeBound.liftM`). The identity handler is within `d` under
`d`, the handler of a lens `l` is within `d ∘ l.toFunA` under `d`, a sum of handlers is within
the `Sum.elim` of their charges, and certificates compose (`WithinCharge.comp`). In value form,
`handlerCost d h` is the worst-case cost of each implementation, with equations for identity, lens
and sum handlers and the bound `handlerCost_comp_le` for composites.

## Stateful handlers

For a handler into `StateT σ (FreeM Q)` whose step bound holds from every state, the same transfer
holds (`FreeM.IsChargeBound.run_liftM`). `FreeM.IsChargeBoundUnder.run_liftM` asks for the step
bound only from the states of an invariant and along allowed answers, and
`FreeM.wpFold_demonicUnder_run_liftM` carries the invariant to the final state. When the step's
target charge depends on the state, a potential pays for it: `Path.exists_run_liftM_amortized`
bounds the target charge of every completed path by the source charge plus the growth of the
potential. The other step conditions in this module are required from every handler state.

## Pausing runs

`FreeM.runUntil h x state` runs `x` through a handler that may decline a call, returning either the
output or the pending call with its continuation. `FreeM.IsChargeBound.runUntil` is the budget form
of the amortized transfer, with the opposite sign: a nonnegative potential whose decrease pays for
each step gives the run a target budget. Every paused continuation stays within the budget of the
program it interrupts (`FreeM.IsChargeBound.runUntil_paused`).

## Running in any monad

`h.withCharge c` runs `h` while keeping the amount spent as state: a call at `a` adds `c a`
before it runs. Forgetting the state recovers the handler (`fst_map_run_liftM_withCharge`), and on
every possible result of a run of a program within budget `B`, the amount spent is at most `B`
(`FreeM.IsChargeBound.le_of_canReturn_run_liftM_withCharge`). This is an instance of resource
growth (`FreeM.IsChargeBound.le_of_canReturn_run_liftM`): if each call at `a` raises a measure `f`
of the handler state by at most `c a`, then a program within budget `B` raises it by at most `B`.
`h.withChargeW c` logs the charges in a writer instead; it is writer tracing of the charge
(`withChargeW_eq_withTraceBefore`).

`run_liftM_withCharge_id` evaluates a run through a deterministic handler: it returns the output
and the charge of the one path that handler picks.

`h.withBudget c B` refuses a call that would spend more than `B`, and `h.withBudgetOr c B fallback`
answers it with a fallback instead. On a program within budget neither intervenes
(`run_liftM_withBudget_of_isChargeBound`, `run_liftM_withBudgetOr_of_isChargeBound`).

## Main definitions

* `PFunctor.Handler.WithinCharge`: the implementation of each call of a free handler is within
  budget under a target charge.
* `PFunctor.Handler.withCharge`: run a handler while keeping the amount spent as state.
* `PFunctor.Handler.withChargeW`: run a handler while logging the charges in a writer.
* `PFunctor.Handler.withBudget`, `PFunctor.Handler.withBudgetOr`: run a handler that refuses, or
  answers with a fallback, any call that would exceed a budget.
* `PFunctor.FreeM.runUntil`: run a program through a handler that may pause at a call.

## Main statements

* `PFunctor.Handler.WithinCharge.comp`: charge certificates compose.
* `PFunctor.Handler.handlerCost_comp_le`: the cost of a composite handler is at most the cost of
  its first stage under the cost of the second.
* `PFunctor.FreeM.IsChargeBound.run_liftM`: charge bounds transfer through a stateful handler
  implemented by free programs.
* `PFunctor.FreeM.IsChargeBoundUnder.run_liftM` and `PFunctor.FreeM.wpFold_demonicUnder_run_liftM`:
  charge bounds and postconditions along allowed answers transfer through a stateful handler that
  keeps an invariant of its states.
* `PFunctor.FreeM.Path.exists_run_liftM_amortized`: amortized transfer with a potential on the
  handler state.
* `PFunctor.FreeM.IsChargeBound.runUntil`: a target budget for a pausing run, paid by a potential.
* `PFunctor.FreeM.IsChargeBound.le_of_canReturn_run_liftM`: resource growth in any monad.
* `PFunctor.Handler.run_liftM_withBudget_of_isChargeBound`: the budget gate never refuses a
  program within budget.
-/

@[expose] public section

universe uA uB uA₂ uB₂ uA₃ uB₃ v w

namespace PFunctor

namespace Handler

variable {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB₂}} {R : PFunctor.{uA₃, uB₃}}

/-! ## Charge certificates for free handlers -/

section Certificate

/-- A charge certificate for a free handler `h`: for each call `a` of `P`, the program `h a` over
`Q` stays within `c a` under the target charge `d`, starting from nothing spent. A call of `h a`
whose answer type is empty is still charged, as in `FreeM.IsChargeBound`. -/
def WithinCharge {ω : Type w} [Add ω] [LE ω] [Zero ω] (h : Handler (FreeM Q) P) (d : Q.A → ω)
    (c : P.A → ω) : Prop :=
  ∀ a, (h a).IsChargeBound d (c a)

/-- The sum of two certified free handlers is certified by the `Sum.elim` of their charges. -/
theorem WithinCharge.sum {ω : Type w} [Add ω] [LE ω] [Zero ω] {Q : PFunctor.{uA₂, uB}}
    {f : Handler (FreeM R) P} {g : Handler (FreeM R) Q} {d : R.A → ω} {c₁ : P.A → ω} {c₂ : Q.A → ω}
    (hf : f.WithinCharge d c₁) (hg : g.WithinCharge d c₂) :
    (sum f g).WithinCharge d (Sum.elim c₁ c₂) := by
  rintro (a | a)
  · exact hf a
  · exact hg a

variable {ω : Type w} [AddZeroClass ω] [Preorder ω]

theorem withinCharge_id (d : Q.A → ω) : (Handler.id Q).WithinCharge d d :=
  fun a => (FreeM.isChargeBound_lift_iff a).2 (by rw [zero_add])

theorem withinCharge_ofLens (l : Lens P Q) (d : Q.A → ω) :
    (ofLens l).WithinCharge d (d ∘ l.toFunA) :=
  fun a => ⟨by rw [zero_add]; rfl, fun _ => by rw [zero_add]; exact le_rfl⟩

end Certificate

section CertificateComp

variable {ω : Type w} [AddMonoid ω] [Preorder ω] [AddLeftMono ω] [AddRightMono ω]

/-- Certificates compose. The intermediate interface shares the source's answer universe, as
`Handler.comp` requires. -/
theorem WithinCharge.comp {Q : PFunctor.{uA₂, uB}} {second : Handler (FreeM R) Q}
    {first : Handler (FreeM Q) P} {e : R.A → ω} {d : Q.A → ω} {c : P.A → ω}
    (hs : second.WithinCharge e d) (hf : first.WithinCharge d c) :
    (second.comp first).WithinCharge e c :=
  fun a => (hf a).liftM second fun b => hs b

end CertificateComp

/-! ## Instrumentation -/

section Instrumentation

variable {m : Type uB → Type v} {ω : Type uB}

/-- Instrument a handler with a charge: a call at `a` adds `c a` to the amount spent, kept as
state, and then runs the handler. -/
def withCharge [Functor m] [Add ω] (h : Handler m P) (c : P.A → ω) : Handler (StateT ω m) P where
  toFun a s := (fun b => (b, s + c a)) <$> h a

@[simp]
theorem run_withCharge [Functor m] [Add ω] (h : Handler m P) (c : P.A → ω) (a : P.A) (s : ω) :
    (h.withCharge c a).run s = (fun b => (b, s + c a)) <$> h a :=
  rfl

/-- Forgetting the amount spent recovers the uninstrumented run. -/
theorem fst_map_run_liftM_withCharge [Monad m] [LawfulMonad m] [Add ω] (h : Handler m P)
    (c : P.A → ω) {α : Type uB} (x : FreeM P α) (s : ω) :
    Prod.fst <$> (x.liftM (h.withCharge c)).run s = x.liftM h := by
  induction x using FreeM.rec generalizing s with
  | pure a => simp [FreeM.liftM]
  | liftBind a r ih =>
    change Prod.fst <$> (h.withCharge c a >>= fun b => (r b).liftM (h.withCharge c)).run s =
      h a >>= fun b => (r b).liftM h
    simp [StateT.run_bind, bind_map_left, map_bind, ih]

/-- **Deterministic runs.** Running a program through a handler into `Id` instrumented with a
charge returns the output of the one path the handler picks, and adds that path's charge to the
amount spent. With subsingleton answers this is the worst case
(`Path.forall_charge_le_iff_ofHandler`). -/
theorem run_liftM_withCharge_id [AddMonoid ω] (h : Handler Id P) (c : P.A → ω) {α : Type uB}
    (x : FreeM P α) (s : ω) :
    ((x.liftM (h.withCharge c)).run s).run =
      (FreeM.output x (FreeM.Path.ofHandler (fun a => (h a).run) x),
        s + FreeM.Path.charge c x (FreeM.Path.ofHandler (fun a => (h a).run) x)) := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact (congrArg (Prod.mk a) (add_zero s)).symm
  | liftBind a r ih =>
    change (((r (h a).run).liftM (h.withCharge c)).run (s + c a)).run = _
    rw [ih, add_assoc]
    rfl

/-- **Instrumenting the program itself.** Run through the identity handler instrumented with a
charge, a program returns, on each completed path, its output together with the amount spent along
that path. -/
theorem support_run_liftM_id_withCharge [AddMonoid ω] (c : P.A → ω) {α : Type uB}
    (x : FreeM P α) (s : ω) :
    MonadAttach.support ((x.liftM ((Handler.id P).withCharge c)).run s) =
      Set.range fun p : FreeM.Path x => (FreeM.output x p, s + FreeM.Path.charge c x p) := by
  induction x using FreeM.rec generalizing s with
  | pure a =>
    ext z
    change FreeM.CanReturn (FreeM.pure (a, s)) z ↔ _
    rw [FreeM.canReturn_pure_iff]
    exact ⟨fun h => ⟨⟨⟩, by rw [h]; exact congrArg (Prod.mk a) (add_zero s)⟩,
      fun ⟨_, h⟩ => h.symm.trans (congrArg (Prod.mk a) (add_zero s))⟩
  | liftBind a r ih =>
    change MonadAttach.support (FreeM.liftBind a fun b =>
      ((r b).liftM ((Handler.id P).withCharge c)).run (s + c a)) = _
    ext z
    simp only [FreeM.mem_support_liftBind, ih, Set.mem_range]
    constructor
    · rintro ⟨b, p, rfl⟩
      exact ⟨⟨b, p⟩, by rw [add_assoc]; rfl⟩
    · rintro ⟨⟨b, p⟩, rfl⟩
      exact ⟨b, p, by rw [add_assoc]; rfl⟩

/-! ### Writer instrumentation -/

/-- Instrument a handler with a charge in a writer: a call at `a` writes `c a`. The log lives in
`Multiplicative ω`, so it accumulates the sum of the charges. -/
def withChargeW [Functor m] (h : Handler m P) (c : P.A → ω) :
    Handler (WriterT (Multiplicative ω) m) P where
  toFun a := WriterT.mk ((fun b => (b, Multiplicative.ofAdd (c a))) <$> h a)

@[simp]
theorem run_withChargeW [Functor m] (h : Handler m P) (c : P.A → ω) (a : P.A) :
    (h.withChargeW c a).run = (fun b => (b, Multiplicative.ofAdd (c a))) <$> h a :=
  rfl

/-- Charging in a writer is writer tracing of the charge, logged before each call. -/
theorem withChargeW_eq_withTraceBefore [Monad m] [LawfulMonad m] [AddMonoid ω] (h : Handler m P)
    (c : P.A → ω) : h.withChargeW c = h.withTraceBefore fun a => Multiplicative.ofAdd (c a) := by
  ext a
  apply WriterT.ext
  simp [withTraceBefore_apply, run_withChargeW, MonadWriter.tell]

/-- **Deterministic runs, writer form.** Running a program through a handler into `Id`
instrumented with a charge in a writer returns the output of the one path the handler picks and
logs that path's charge. -/
theorem run_liftM_withChargeW_id [AddMonoid ω] (h : Handler Id P) (c : P.A → ω) {α : Type uB}
    (x : FreeM P α) :
    (x.liftM (h.withChargeW c)).run.run =
      (FreeM.output x (FreeM.Path.ofHandler (fun a => (h a).run) x),
        Multiplicative.ofAdd
          (FreeM.Path.charge c x (FreeM.Path.ofHandler (fun a => (h a).run) x))) := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    change ((fun q : _ × Multiplicative ω => (q.1, Multiplicative.ofAdd (c a) * q.2)) <$>
      ((r (h a).run).liftM (h.withChargeW c)).run).run = _
    rw [Id.run_map, ih]
    rfl

/-- **The program's own log.** Run through the identity handler instrumented with a charge in a
writer, a program returns, on each completed path, its output together with that path's charge. -/
theorem support_run_liftM_id_withChargeW [AddMonoid ω] (c : P.A → ω) {α : Type uB}
    (x : FreeM P α) :
    MonadAttach.support (x.liftM ((Handler.id P).withChargeW c)).run =
      Set.range fun p : FreeM.Path x =>
        (FreeM.output x p, Multiplicative.ofAdd (FreeM.Path.charge c x p)) := by
  induction x using FreeM.rec with
  | pure a =>
    ext z
    change FreeM.CanReturn (FreeM.pure (a, 1)) z ↔ _
    rw [FreeM.canReturn_pure_iff]
    exact ⟨fun h => ⟨⟨⟩, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  | liftBind a r ih =>
    change MonadAttach.support (FreeM.liftBind a fun b =>
      FreeM.map (fun q : _ × Multiplicative ω => (q.1, Multiplicative.ofAdd (c a) * q.2))
        ((r b).liftM ((Handler.id P).withChargeW c)).run) = _
    ext z
    simp only [FreeM.support_liftBind, Set.mem_iUnion, FreeM.support_map, ih, Set.mem_image,
      Set.mem_range]
    constructor
    · rintro ⟨b, _, ⟨p, rfl⟩, rfl⟩
      exact ⟨⟨b, p⟩, rfl⟩
    · rintro ⟨⟨b, p⟩, rfl⟩
      exact ⟨b, _, ⟨p, rfl⟩, rfl⟩

/-- Run a handler under a budget: a call at `a` that would bring the amount spent above `B`
fails; any other call is charged and run. -/
def withBudget [Monad m] [Add ω] [LE ω] [DecidableLE ω] (h : Handler m P) (c : P.A → ω)
    (B : ω) : Handler (StateT ω (OptionT m)) P where
  toFun a s := if s + c a ≤ B then OptionT.lift ((fun b => (b, s + c a)) <$> h a) else failure

@[simp]
theorem run_withBudget [Monad m] [Add ω] [LE ω] [DecidableLE ω] (h : Handler m P) (c : P.A → ω)
    (B : ω) (a : P.A) (s : ω) :
    (h.withBudget c B a).run s =
      if s + c a ≤ B then OptionT.lift ((fun b => (b, s + c a)) <$> h a) else failure :=
  rfl

/-- A program within budget never meets the budget gate: running it under `withBudget` is running
it under `withCharge`. -/
theorem run_liftM_withBudget_of_isChargeBound [Monad m] [LawfulMonad m] [Add ω] [LE ω] [Zero ω]
    [DecidableLE ω] (h : Handler m P) (c : P.A → ω) {α : Type uB}
    {x : FreeM P α} {B s : ω} (hx : x.IsChargeBound c B s) :
    ((x.liftM (h.withBudget c B)).run s).run = some <$> (x.liftM (h.withCharge c)).run s := by
  induction x using FreeM.rec generalizing s with
  | pure a => simp [FreeM.liftM]
  | liftBind a r ih =>
    change ((h.withBudget c B a >>= fun b => (r b).liftM (h.withBudget c B)).run s).run =
      some <$> (h.withCharge c a >>= fun b => (r b).liftM (h.withCharge c)).run s
    have hs : s + c a ≤ B := hx.1
    simp only [StateT.run_bind, run_withCharge, bind_map_left, map_bind]
    simp only [run_withBudget, hs, ite_true, OptionT.run_bind_lift, bind_map_left]
    exact bind_congr fun b => ih b (hx.2 b)

/-- Run a handler under a budget with a fallback: a call at `a` that would bring the amount spent
above `B` is answered by `fallback a` without being charged or run; any other call is charged and
run. -/
def withBudgetOr [Monad m] [Add ω] [LE ω] [DecidableLE ω] (h : Handler m P) (c : P.A → ω)
    (B : ω) (fallback : (a : P.A) → P.B a) : Handler (StateT ω m) P where
  toFun a s := if s + c a ≤ B then (fun b => (b, s + c a)) <$> h a else pure (fallback a, s)

@[simp]
theorem run_withBudgetOr [Monad m] [Add ω] [LE ω] [DecidableLE ω] (h : Handler m P)
    (c : P.A → ω) (B : ω) (fallback : (a : P.A) → P.B a) (a : P.A) (s : ω) :
    (h.withBudgetOr c B fallback a).run s =
      if s + c a ≤ B then (fun b => (b, s + c a)) <$> h a else pure (fallback a, s) :=
  rfl

/-- A program within budget never reaches the fallback: running it under `withBudgetOr` is running
it under `withCharge`. -/
theorem run_liftM_withBudgetOr_of_isChargeBound [Monad m] [LawfulMonad m] [Add ω] [LE ω]
    [Zero ω] [DecidableLE ω] (h : Handler m P) (c : P.A → ω)
    (fallback : (a : P.A) → P.B a) {α : Type uB} {x : FreeM P α} {B s : ω}
    (hx : x.IsChargeBound c B s) :
    (x.liftM (h.withBudgetOr c B fallback)).run s = (x.liftM (h.withCharge c)).run s := by
  induction x using FreeM.rec generalizing s with
  | pure a => rfl
  | liftBind a r ih =>
    change ((h.withBudgetOr c B fallback a >>= fun b =>
        (r b).liftM (h.withBudgetOr c B fallback)).run s) =
      (h.withCharge c a >>= fun b => (r b).liftM (h.withCharge c)).run s
    have hs : s + c a ≤ B := hx.1
    simp only [StateT.run_bind, run_withCharge]
    simp only [run_withBudgetOr, hs, ite_true]
    simp only [bind_map_left]
    exact bind_congr fun b => ih b (hx.2 b)

end Instrumentation

/-! ## Value form -/

section Cost

variable {ω : Type w} [AddMonoid ω] [CompleteLattice ω]

@[simp]
theorem handlerCost_id [CanonicallyOrderedAdd ω] (d : Q.A → ω) :
    FreeM.handlerCost d (Handler.id Q) = d :=
  funext fun a => FreeM.cost_lift a

@[simp]
theorem handlerCost_ofLens [CanonicallyOrderedAdd ω] (l : Lens P Q) (d : Q.A → ω) :
    FreeM.handlerCost d (ofLens l) = d ∘ l.toFunA :=
  funext fun a => by
    change d (l.toFunA a) + ⨆ _ : Q.B (l.toFunA a), (0 : ω) = d (l.toFunA a)
    rw [iSup_zero_eq_zero, add_zero]

@[simp]
theorem handlerCost_sum {Q : PFunctor.{uA₂, uB}} (f : Handler (FreeM R) P)
    (g : Handler (FreeM R) Q) (d : R.A → ω) :
    FreeM.handlerCost d (sum f g) = Sum.elim (FreeM.handlerCost d f) (FreeM.handlerCost d g) :=
  funext fun | .inl _ => rfl | .inr _ => rfl

/-- A composite handler costs at most its first stage, charged by the cost of the second. -/
theorem handlerCost_comp_le [AddLeftMono ω] [AddRightMono ω] {Q : PFunctor.{uA₂, uB}}
    (second : Handler (FreeM R) Q)
    (first : Handler (FreeM Q) P) (e : R.A → ω) :
    FreeM.handlerCost e (second.comp first) ≤
      FreeM.handlerCost (FreeM.handlerCost e second) first :=
  fun a => FreeM.cost_liftM_le e second (first a)

end Cost

end Handler

namespace FreeM

variable {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB₂}} {α : Type uB}

/-! ## Stateful handlers implemented by free programs -/

section Stateful

/-- **A demonic postcondition through a stateful handler.** Suppose an invariant of the handler
states is kept: from a state in `inv`, along the answers `allowsQ`, the implementation of each call
returns only an answer allowed by `allows` and a state in `inv`. Then a postcondition of `x` along
`allows` holds of the output of its simulation from a state in `inv`, which ends in `inv`. -/
theorem wpFold_demonicUnder_run_liftM {σ : Type uB} (h : Handler (StateT σ (FreeM Q)) P)
    {allows : (a : P.A) → P.B a → Prop} {allowsQ : (q : Q.A) → Q.B q → Prop} {inv : σ → Prop}
    (hout : ∀ a t, inv t → wpFold (OpSpec.demonicUnder allowsQ) ((h a).run t)
      fun r => allows a r.1 ∧ inv r.2)
    {x : FreeM P α} {post : α → Prop} (hx : wpFold (OpSpec.demonicUnder allows) x post)
    {t : σ} (ht : inv t) :
    wpFold (OpSpec.demonicUnder allowsQ) ((x.liftM h).run t) fun r => post r.1 ∧ inv r.2 := by
  induction x using FreeM.rec generalizing t with
  | pure a => exact ⟨hx, ht⟩
  | liftBind a r ih =>
    change wpFold _ ((h a >>= fun b => (r b).liftM h).run t) _
    rw [StateT.run_bind, wpFold_bind]
    exact wpFold_mono (OpSpec.demonicUnder_mono allowsQ) _
      (fun p hp => ih p.1 (hx p.1 hp.1) hp.2) (hout a t ht)

variable {ω : Type w} [AddMonoid ω] [Preorder ω] [AddLeftMono ω] [AddRightMono ω] {B s : ω}

/-- **Stateful-handler transfer along an invariant.** Suppose that from each state in `inv`, along
the answers `allowsQ`, the implementation of each call at `a` stays within `c a` under the target
charge `d`, and returns only an answer allowed by `allows` and a state in `inv`. Then from a state
in `inv`, the simulation of a program within budget `B` along `allows` stays within `B` along
`allowsQ`. -/
theorem IsChargeBoundUnder.run_liftM {σ : Type uB} (h : Handler (StateT σ (FreeM Q)) P)
    {c : P.A → ω} {d : Q.A → ω} {allows : (a : P.A) → P.B a → Prop}
    {allowsQ : (q : Q.A) → Q.B q → Prop} {inv : σ → Prop}
    (hstep : ∀ a t, inv t → ((h a).run t).IsChargeBoundUnder d allowsQ (c a))
    (hout : ∀ a t, inv t → wpFold (OpSpec.demonicUnder allowsQ) ((h a).run t)
      fun r => allows a r.1 ∧ inv r.2)
    {x : FreeM P α} (hx : x.IsChargeBoundUnder c allows B s) {t : σ} (ht : inv t) :
    ((x.liftM h).run t).IsChargeBoundUnder d allowsQ B s := by
  induction x using FreeM.rec generalizing s t with
  | pure a => exact hx
  | liftBind a r ih =>
    change ((h a >>= fun b => (r b).liftM h).run t).IsChargeBoundUnder d allowsQ B s
    rw [StateT.run_bind]
    have hh := (hstep a t ht).add_left s
    rw [add_zero] at hh
    exact hh.bind_of_le (hout a t ht) hx.1 fun p hp s' hs' =>
      (ih p.1 (hx.2 p.1 hp.1) hp.2).mono_spent hs'

/-- **Stateful-handler transfer.** If, from every state, the implementation of each call at `a`
stays within `c a` under the target charge `d`, then from every state the simulation of a
program within budget `B` under `c` stays within `B` under `d`. -/
theorem IsChargeBound.run_liftM {σ : Type uB} (h : Handler (StateT σ (FreeM Q)) P)
    {c : P.A → ω} {d : Q.A → ω} (hstep : ∀ a σ₁, ((h a).run σ₁).IsChargeBound d (c a))
    {x : FreeM P α} (hx : x.IsChargeBound c B s) (σ₀ : σ) :
    ((x.liftM h).run σ₀).IsChargeBound d B s :=
  (isChargeBoundUnder_true_iff _).1 <|
    ((isChargeBoundUnder_true_iff _).2 hx).run_liftM h (inv := fun _ => True)
      (fun a t _ => (isChargeBoundUnder_true_iff _).2 (hstep a t))
      (fun _ _ _ => wpFold_demonicUnder_of_forall _ (fun _ => ⟨trivial, trivial⟩) _) trivial

end Stateful

/-! ## Amortized transfer through stateful handlers -/

section Amortized

variable {ω : Type w} [AddCommMonoid ω] [Preorder ω] [AddLeftMono ω]

/-- **Amortized completed-path transfer.** Suppose a potential `Φ` on the handler state pays for
the target charge of each step: along every completed path of the implementation of a call at `a`
from `σ₁` to `σ₂`, the target charge plus `Φ σ₁` is at most `Φ σ₂` plus the source charge `c a`.
Then every completed path of the simulation from `σ₀` to a final state `σ` refines to a source
path with the same output, and the target charge plus `Φ σ₀` is at most `Φ σ` plus the source
charge. With `c = 0` and `Φ` the size of a cache, this bounds the target calls of a caching
handler by the growth of its cache. -/
theorem Path.exists_run_liftM_amortized {σ : Type uB} (h : Handler (StateT σ (FreeM Q)) P)
    (Φ : σ → ω) {c : P.A → ω} {d : Q.A → ω}
    (hstep : ∀ a σ₁ (r : Path ((h a).run σ₁)),
      Path.charge d _ r + Φ σ₁ ≤ Φ (output _ r).2 + c a)
    (x : FreeM P α) (σ₀ : σ) (q : Path ((x.liftM h).run σ₀)) :
    ∃ p : Path x, (output _ q).1 = output x p ∧
      Path.charge d _ q + Φ σ₀ ≤ Φ (output _ q).2 + Path.charge c x p := by
  induction x using FreeM.rec generalizing σ₀ with
  | pure a => exact ⟨⟨⟩, rfl, le_of_eq ((zero_add (Φ σ₀)).trans (add_zero (Φ σ₀)).symm)⟩
  | liftBind a r ih =>
    change Path (FreeM.bind ((h a).run σ₀) fun p => ((r p.1).liftM h).run p.2) at q
    let sp := Path.splitBind ((h a).run σ₀) (fun p => ((r p.1).liftM h).run p.2) q
    obtain ⟨p, hout, hle⟩ := ih (output _ sp.1).1 (output _ sp.1).2 sp.2
    refine ⟨⟨(output _ sp.1).1, p⟩, ?_, ?_⟩
    · exact (congrArg Prod.fst (Path.output_splitBind ((h a).run σ₀)
        (fun p => ((r p.1).liftM h).run p.2) q)).trans hout
    · have hq := Path.charge_splitBind (c := d) ((h a).run σ₀)
        (fun p => ((r p.1).liftM h).run p.2) q
      have hs := hstep a σ₀ sp.1
      have hout' : output _ q = output _ sp.2 :=
        Path.output_splitBind ((h a).run σ₀) (fun p => ((r p.1).liftM h).run p.2) q
      change Path.charge d _ q + Φ σ₀ ≤ Φ (output _ q).2 + (c a + Path.charge c (r _) p)
      rw [hq, hout']
      calc Path.charge d _ sp.1 + Path.charge d _ sp.2 + Φ σ₀
          = (Path.charge d _ sp.1 + Φ σ₀) + Path.charge d _ sp.2 := by ac_rfl
        _ ≤ (Φ (output _ sp.1).2 + c a) + Path.charge d _ sp.2 := add_le_add hs le_rfl
        _ = (Path.charge d _ sp.2 + Φ (output _ sp.1).2) + c a := by ac_rfl
        _ ≤ (Φ (output _ sp.2).2 + Path.charge c (r _) p) + c a := add_le_add hle le_rfl
        _ = Φ (output _ sp.2).2 + (c a + Path.charge c (r _) p) := by ac_rfl

end Amortized

/-! ## Pausing runs -/

section Pausing

variable {σ : Type*}

/-- Run a program, answering each call through `h` or pausing. On `none` the run stops and returns
the pending call with its continuation, leaving the state unchanged. -/
def runUntil (h : (a : P.A) → σ → FreeM Q (Option (P.B a × σ))) :
    FreeM P α → σ → FreeM Q ((α ⊕ (Σ a : P.A, (P.B a → FreeM P α))) × σ)
  | .pure x, state => .pure (.inl x, state)
  | .liftBind a next, state => FreeM.bind (h a state) fun r =>
      r.elim (.pure (.inr ⟨a, next⟩, state)) fun p => runUntil h (next p.1) p.2

@[simp]
theorem runUntil_pure (h : (a : P.A) → σ → FreeM Q (Option (P.B a × σ))) (x : α) (state : σ) :
    runUntil h (pure x) state = pure (.inl x, state) :=
  rfl

theorem runUntil_liftBind (h : (a : P.A) → σ → FreeM Q (Option (P.B a × σ))) (a : P.A)
    (next : P.B a → FreeM P α) (state : σ) :
    runUntil h (.liftBind a next) state = FreeM.bind (h a state) fun r =>
      r.elim (.pure (.inr ⟨a, next⟩, state)) fun p => runUntil h (next p.1) p.2 :=
  rfl

/-- **Budgets of paused continuations.** If a program is within budget `B` from `s`, every paused
result of a run through `h` returns a call and continuation that are within `B` from an amount
`s' ≥ s` spent along the answered prefix. -/
theorem IsChargeBound.exists_runUntil_paused {ω : Type w} [Add ω] [Zero ω] [Preorder ω]
    [CanonicallyOrderedAdd ω]
    {h : (a : P.A) → σ → FreeM Q (Option (P.B a × σ))} {c : P.A → ω} {B s : ω} {x : FreeM P α}
    (hx : x.IsChargeBound c B s) {state state' : σ} {a : P.A} {k : P.B a → FreeM P α}
    (hz : (Sum.inr ⟨a, k⟩, state') ∈ MonadAttach.support (FreeM.runUntil h x state)) :
    ∃ s', s ≤ s' ∧ (FreeM.liftBind a k).IsChargeBound c B s' := by
  induction x using FreeM.rec generalizing s state with
  | pure v =>
    have hz' : ((Sum.inr ⟨a, k⟩, state') : (α ⊕ (Σ a : P.A, (P.B a → FreeM P α))) × σ) =
      (Sum.inl v, state) := FreeM.canReturn_pure_iff.mp hz
    simp at hz'
  | liftBind a' r ih =>
    change _ ∈ MonadAttach.support (FreeM.bind (h a' state) _) at hz
    rw [FreeM.support_bind] at hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨o, -, hz⟩ := hz
    rcases o with _ | ⟨b, state''⟩
    · have hz' : ((Sum.inr ⟨a, k⟩, state') : (α ⊕ (Σ a : P.A, (P.B a → FreeM P α))) × σ) =
          (Sum.inr ⟨a', r⟩, state) := FreeM.canReturn_pure_iff.mp hz
      simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff] at hz'
      obtain ⟨⟨rfl, hk⟩, -⟩ := hz'
      obtain rfl := eq_of_heq hk
      exact ⟨s, le_rfl, hx⟩
    · obtain ⟨s', hs', h'⟩ := ih b (hx.2 b) hz
      exact ⟨s', le_self_add.trans hs', h'⟩

/-- Every paused continuation of a run of a program within budget `B` from `s` is itself within
`B` from `s`: a pause never needs a larger budget than the program it interrupts. -/
theorem IsChargeBound.runUntil_paused {ω : Type w} [Add ω] [Zero ω] [Preorder ω]
    [AddRightMono ω] [CanonicallyOrderedAdd ω]
    {h : (a : P.A) → σ → FreeM Q (Option (P.B a × σ))} {c : P.A → ω} {B s : ω} {x : FreeM P α}
    (hx : x.IsChargeBound c B s) {state state' : σ} {a : P.A} {k : P.B a → FreeM P α}
    (hz : (Sum.inr ⟨a, k⟩, state') ∈ MonadAttach.support (FreeM.runUntil h x state)) :
    (FreeM.liftBind a k).IsChargeBound c B s :=
  let ⟨_, hs, h'⟩ := hx.exists_runUntil_paused hz
  h'.mono_spent hs

variable {ω : Type w} [AddCommMonoid ω] [Preorder ω] [AddLeftMono ω] [AddRightReflectLE ω]

/-- **Amortized budget for a pausing run.** Suppose a nonnegative potential `Φ` on the handler
state pays for the gap between the two charges: whenever the caller can afford a call at `a`, its
step stays within the target budget `T` and ends with `spent + Φ next ≤ spent₀ + Φ now + c a`, where
a pause keeps the state. Then a program within budget `B` from `s` runs within `T` from `e`,
provided `e + Φ state + B ≤ T + s`. The proof cancels the amount spent, so the cost type is a
cancellative ordered monoid such as `ℕ`, `ℤ` or `ι → ℕ`, not `ℕ∞`. -/
theorem IsChargeBound.runUntil {h : (a : P.A) → σ → FreeM Q (Option (P.B a × σ))} (Φ : σ → ω)
    (hΦ : ∀ state, 0 ≤ Φ state) {c : P.A → ω} {d : Q.A → ω} {B T : ω}
    (hstep : ∀ a state e, e + Φ state + c a ≤ T →
      wpFold (OpSpec.budget d T) (h a state)
        (fun r e' => e' + Φ (r.elim state Prod.snd) ≤ e + Φ state + c a) e)
    {x : FreeM P α} {s : ω} (hx : x.IsChargeBound c B s) {e : ω} {state : σ}
    (hT : e + Φ state + B ≤ T + s) : (FreeM.runUntil h x state).IsChargeBound d T e := by
  induction x using FreeM.rec generalizing s e state with
  | pure a =>
    have hs : s ≤ B := hx
    have h₁ : e + Φ state + s ≤ T + s := (add_le_add le_rfl hs).trans hT
    exact (le_add_of_nonneg_right (hΦ state)).trans (le_of_add_le_add_right h₁)
  | liftBind a r ih =>
    have hs : s + c a ≤ B := hx.1
    have hpre : e + Φ state + c a ≤ T := by
      refine le_of_add_le_add_right (a := s) ?_
      calc e + Φ state + c a + s = e + Φ state + (s + c a) := by ac_rfl
        _ ≤ e + Φ state + B := add_le_add le_rfl hs
        _ ≤ T + s := hT
    change wpFold (OpSpec.budget d T) (FreeM.bind (h a state) _) (fun _ s' => s' ≤ T) e
    rw [wpFold_bind']
    refine wpFold_mono (OpSpec.budget_mono d T) (h a state) (fun r e' hr => ?_) e
      (hstep a state e hpre)
    rcases r with _ | ⟨b, state'⟩
    · change e' + Φ state ≤ e + Φ state + c a at hr
      exact (le_add_of_nonneg_right (hΦ state)).trans (hr.trans hpre)
    · change e' + Φ state' ≤ e + Φ state + c a at hr
      refine ih b (hx.2 b) ?_
      calc e' + Φ state' + B ≤ e + Φ state + c a + B := add_le_add hr le_rfl
        _ = e + Φ state + B + c a := by ac_rfl
        _ ≤ T + s + c a := add_le_add hT le_rfl
        _ = T + (s + c a) := add_assoc _ _ _

end Pausing

/-! ## Resource growth in any monad -/

section Growth

variable {m : Type uB → Type v} [Monad m] [LawfulMonad m] [MonadAttach m] [LawfulMonadAttach m]
  {ω : Type w} [Add ω] [Zero ω] [Preorder ω] [AddRightMono ω] {B s : ω}

/-- **Resource growth.** If each call at `a` raises a measure `f` of the handler state by at most
`c a`, then on every possible result of running a program within budget `B` from a state whose
measure is at most the amount already spent, the measure is at most `B`. -/
theorem IsChargeBound.le_of_canReturn_run_liftM {σ : Type uB} (h : Handler (StateT σ m) P)
    (f : σ → ω) {c : P.A → ω}
    (hstep : ∀ a σ₁ z, MonadAttach.CanReturn ((h a).run σ₁) z → f z.2 ≤ f σ₁ + c a)
    {x : FreeM P α} (hx : x.IsChargeBound c B s) {σ₀ : σ} (hσ : f σ₀ ≤ s) {z : α × σ}
    (hz : MonadAttach.CanReturn ((x.liftM h).run σ₀) z) : f z.2 ≤ B := by
  induction x using FreeM.rec generalizing s σ₀ with
  | pure a =>
    have := LawfulMonadAttach.eq_of_canReturn_pure (m := m) hz
    subst this
    exact hσ.trans hx
  | liftBind a r ih =>
    change MonadAttach.CanReturn ((h a >>= fun b => (r b).liftM h).run σ₀) z at hz
    rw [StateT.run_bind] at hz
    obtain ⟨p, hp, hz⟩ := LawfulMonadAttach.canReturn_bind_imp' hz
    exact ih p.1 (hx.2 p.1) ((hstep a σ₀ p hp).trans (by gcongr)) hz

/-- On every possible result of an instrumented run of a program within budget `B`, the amount
spent is at most `B`. -/
theorem IsChargeBound.le_of_canReturn_run_liftM_withCharge {ω : Type uB} [Add ω] [Zero ω]
    [Preorder ω] [AddRightMono ω] {B s : ω} (h : Handler m P) {c : P.A → ω}
    {x : FreeM P α} (hx : x.IsChargeBound c B s) {z : α × ω}
    (hz : MonadAttach.CanReturn ((x.liftM (h.withCharge c)).run s) z) : z.2 ≤ B := by
  refine hx.le_of_canReturn_run_liftM (h.withCharge c) id (fun a σ₁ z hz => ?_) le_rfl hz
  obtain ⟨b, -, rfl⟩ := LawfulMonadAttach.canReturn_map_imp' hz
  exact le_rfl

end Growth

section Observation

variable {I : PFunctor.{uA, uB}} {E : PFunctor.{uB, uB}} {T : Type uB}
  {n : Type uB → Type v} [Monad n] [LawfulMonad n] [MonadAttach n] [ExactMonadAttach n]
  {C : Type uB} [AddMonoid C]

/-- A public call consumes one row of a reply script and pays its charge. Private draws leave
both the script and the meter alone. Different occurrences of a call may see different rows. -/
@[simps] def scripted (draw : Handler n I) (fallback : (a : E.A) → E.B a) (c : E.A → C) :
    Handler (StateT (List ((a : E.A) → E.B a) × C) n) (PFunctor.add I E) where
  toFun
  | .inl a => fun s => (·, s) <$> draw a
  | .inr a => fun s => pure (s.1.headD fallback a, s.1.tail, s.2 + c a)

/-- Every completed path can be observed by a finite public script when the private draws have
full support. The script is exhausted on the chosen run. -/
theorem Path.exists_scripted (draw : Handler n I) (full : ∀ a b, MonadAttach.CanReturn (draw a) b)
    (fallback : (a : E.A) → E.B a) (c : E.A → C)
    (x : FreeM (PFunctor.add I E) T) (p : Path x) (s : C) :
    ∃ rows, MonadAttach.CanReturn ((x.liftM (scripted draw fallback c)).run (rows, s))
      (output x p, [], s + charge (Sum.elim (fun _ => 0) c) x p) := by
  classical
  induction x using FreeM.rec generalizing s with
  | pure t =>
    refine ⟨[], ?_⟩
    simp [MonadAttach.canReturn_pure_iff, output]
  | liftBind a k ih =>
    obtain ⟨b, p⟩ := p
    rcases a with a | a
    · obtain ⟨rows, h⟩ := ih b p s
      refine ⟨rows, ?_⟩
      change MonadAttach.CanReturn ((scripted draw fallback c (.inl a) >>= fun u =>
        (k u).liftM (scripted draw fallback c)).run (rows, s)) _
      rw [StateT.run_bind, MonadAttach.canReturn_bind_iff]
      refine ⟨(b, rows, s), ?_, ?_⟩
      · exact MonadAttach.canReturn_map_iff.mpr ⟨b, full a b, rfl⟩
      · simp only [charge_liftBind, Sum.elim_inl, zero_add]
        exact h
    · obtain ⟨rows, h⟩ := ih b p (s + c a)
      refine ⟨Function.update fallback a b :: rows, ?_⟩
      change MonadAttach.CanReturn ((scripted draw fallback c (.inr a) >>= fun u =>
        (k u).liftM (scripted draw fallback c)).run (Function.update fallback a b :: rows, s)) _
      rw [StateT.run_bind, MonadAttach.canReturn_bind_iff]
      refine ⟨(b, rows, s + c a), ?_, ?_⟩
      · simp [scripted, StateT.run, MonadAttach.canReturn_pure_iff]
      · simp only [charge_liftBind, Sum.elim_inr, ← add_assoc]
        exact h

variable [PartialOrder C] [AddRightMono C]

/-- A structural bound bounds the public meter even if some private answers never occur. -/
theorem IsChargeBound.le_of_scripted {x : FreeM (PFunctor.add I E) T} {c : E.A → C} {B s : C}
    (h : x.IsChargeBound (Sum.elim (fun _ => 0) c) B s)
    (draw : Handler n I) (fallback : (a : E.A) → E.B a)
    (rows : List ((a : E.A) → E.B a)) (z : T × List ((a : E.A) → E.B a) × C)
    (hz : MonadAttach.CanReturn ((x.liftM (scripted draw fallback c)).run (rows, s)) z) :
    z.2.2 ≤ B := by
  refine h.le_of_canReturn_run_liftM (scripted draw fallback c) Prod.snd ?_ le_rfl hz
  rintro (a | a) state out ho
  · obtain ⟨_, _, rfl⟩ := LawfulMonadAttach.canReturn_map_imp' ho
    simp
  · have he := LawfulMonadAttach.eq_of_canReturn_pure ho
    subst out
    exact le_rfl

variable [CanonicallyOrderedAdd C]

/-- A public budget can be checked on the supported results of the scripted handlers alone.
The private draws have full support and every public request admits a reply. -/
theorem isChargeBound_iff_scripted [∀ a, Nonempty (I.B a)] (draw : Handler n I)
    (full : ∀ a b, MonadAttach.CanReturn (draw a) b)
    (fallback : (a : E.A) → E.B a) (c : E.A → C)
    (x : FreeM (PFunctor.add I E) T) (B s : C) :
    x.IsChargeBound (Sum.elim (fun _ => 0) c) B s ↔
    ∀ rows z, MonadAttach.CanReturn ((x.liftM (scripted draw fallback c)).run (rows, s)) z →
      z.2.2 ≤ B := by
  constructor
  · intro h
    exact h.le_of_scripted draw fallback
  · intro h
    have : ∀ a, Nonempty ((PFunctor.add I E : PFunctor).B a) := by
      rintro (a | a)
      · exact (inferInstance : Nonempty (I.B a))
      · exact ⟨fallback a⟩
    apply Path.isChargeBound_of_forall_charge_le (programProgress_of_nonempty x)
    intro p
    obtain ⟨rows, hp⟩ := Path.exists_scripted draw full fallback c x p s
    exact h rows _ hp

/-- A budget passes to a program whose observations on every script occur for the original
program. Only the receiving program needs full support for its private draws. -/
theorem IsChargeBound.of_scripted {J : PFunctor.{uA₂, uB}} [∀ a, Nonempty (I.B a)]
    {x : FreeM (PFunctor.add I E) T} {y : FreeM (PFunctor.add J E) T} {c : E.A → C} {B s : C}
    (hy : y.IsChargeBound (Sum.elim (fun _ => 0) c) B s)
    (draw : Handler n I) (other : Handler n J)
    (full : ∀ a b, MonadAttach.CanReturn (draw a) b) (fallback : (a : E.A) → E.B a)
    (obs : ∀ rows z, MonadAttach.CanReturn ((x.liftM (scripted draw fallback c)).run (rows, s)) z →
      MonadAttach.CanReturn ((y.liftM (scripted other fallback c)).run (rows, s)) z) :
    x.IsChargeBound (Sum.elim (fun _ => 0) c) B s := by
  apply (isChargeBound_iff_scripted draw full fallback c x B s).2
  intro rows z hz
  exact hy.le_of_scripted other fallback rows z (obs rows z hz)

end Observation

end FreeM

end PFunctor
