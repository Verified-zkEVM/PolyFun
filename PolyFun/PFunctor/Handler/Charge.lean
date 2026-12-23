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
Both need the budget only along the answers the handler can give
(`FreeM.IsChargeBoundUnder.le_of_canReturn_run_liftM_withCharge`).
`h.withChargeW c` logs the charges in a writer instead; it is writer tracing of the charge
(`withChargeW_eq_withTraceBefore`).

`run_liftM_withCharge_id` evaluates a run through a deterministic handler: it returns the output
and the charge of the one path that handler picks.

`h.withBudget c B` refuses a call that would spend more than `B`, and `h.withBudgetOr c B fallback`
answers it with a fallback instead. On a program within budget neither intervenes
(`run_liftM_withBudget_of_isChargeBound`, `run_liftM_withBudgetOr_of_isChargeBound`).

## Observing a budget

Split the calls of a program into private calls over `I` and public calls over `E`.
`draw.scripted fallback` draws the private answers and reads each public answer from the next row of
a script, so a repeated call can be answered differently. Once the script is empty, `fallback`
answers. If every private call the program reaches has an answer that `draw` can give, the meter of
`withCharge` on these runs determines the budget of the program along those answers
(`FreeM.isChargeBoundUnder_iff_scripted`). If `draw` can give every answer, it determines the full
budget (`FreeM.isChargeBound_iff_scripted`). Under the same conditions a program stays within every
budget of a program whose scripted results include its own, whatever their private calls
(`FreeM.IsChargeBoundUnder.of_scripted`, `FreeM.IsChargeBound.of_scripted`).

## Main definitions

* `PFunctor.Handler.WithinCharge`: the implementation of each call of a free handler is within
  budget under a target charge.
* `PFunctor.Handler.withCharge`: run a handler while keeping the amount spent as state.
* `PFunctor.Handler.withChargeW`: run a handler while logging the charges in a writer.
* `PFunctor.Handler.withBudget`, `PFunctor.Handler.withBudgetOr`: run a handler that refuses, or
  answers with a fallback, any call that would exceed a budget.
* `PFunctor.Handler.replay`: answer each call from the next row of a script.
* `PFunctor.Handler.scripted`: draw the private calls and replay the public ones.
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
* `PFunctor.FreeM.IsChargeBound.le_of_canReturn_run_liftM`: resource growth in any monad, with
  `PFunctor.FreeM.IsChargeBoundUnder.le_of_canReturn_run_liftM` along the answers of the handler.
* `PFunctor.FreeM.Path.exists_canReturn_scripted`: every completed path whose private answers can be
  drawn is a possible run on some script.
* `PFunctor.FreeM.isChargeBoundUnder_iff_scripted`: the final meters of scripted runs determine the
  budget along the answers the private draws can give.
* `PFunctor.FreeM.IsChargeBoundUnder.of_scripted`: budgets pass along inclusion of observations.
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

/-- One step of an instrumented run: a call adds its charge to the meter and the handler answers
it. -/
theorem run_liftM_withCharge_liftBind [Monad m] [LawfulMonad m] [Add ω] (h : Handler m P)
    (c : P.A → ω) {α : Type uB} (a : P.A) (r : P.B a → FreeM P α) (s : ω) :
    ((FreeM.liftBind a r).liftM (h.withCharge c)).run s =
      h a >>= fun b => ((r b).liftM (h.withCharge c)).run (s + c a) := by
  change ((h.withCharge c a >>= fun b => (r b).liftM (h.withCharge c)).run s) = _
  simp [StateT.run_bind]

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

/-! ## Scripted replies -/

section Script

variable {I : PFunctor.{uA, uB}} {E : PFunctor.{uB, uB}} {n : Type uB → Type v} [Monad n]

/-- Answer each call from the next row of a script, or from `fallback` once the script is empty. A
row answers every position, and each call uses up one row, so a repeated call can receive a
different answer. The state is the unread part of the script. -/
def replay (fallback : (a : E.A) → E.B a) : Handler (StateT (List ((a : E.A) → E.B a)) n) E where
  toFun a := fun rows => pure (rows.headD fallback a, rows.tail)

@[simp]
theorem run_replay (fallback : (a : E.A) → E.B a) (a : E.A) (rows : List ((a : E.A) → E.B a)) :
    (replay (n := n) fallback a).run rows = pure (rows.headD fallback a, rows.tail) :=
  rfl

/-- Draw the private calls of `I + E` with `draw` and answer its public calls from a script. The
state is the unread part of the script, which private calls leave unchanged. -/
def scripted (draw : Handler n I) (fallback : (a : E.A) → E.B a) :
    Handler (StateT (List ((a : E.A) → E.B a)) n) (I + E : PFunctor.{max uA uB, uB}) :=
  sum (draw.mapTarget StateT.lift) (replay fallback)

/-! The left sides below leave out of the simp index what depends on the interfaces, so that `simp`
also applies the laws at concrete interfaces, where `E.A` and `E.B a` may already be unfolded. -/

@[simp]
theorem run_scripted_inr (draw : Handler n I) (fallback : (a : E.A) → E.B a) (a : E.A)
    (rows : List ((a : E.A) → E.B a)) :
    StateT.run (σ := no_index _) (α := no_index (E.B a))
        (scripted draw fallback (no_index (.inr a))) rows =
      pure (rows.headD fallback a, rows.tail) :=
  rfl

variable [LawfulMonad n]

@[simp]
theorem run_scripted_inl (draw : Handler n I) (fallback : (a : E.A) → E.B a) (a : I.A)
    (rows : List ((a : E.A) → E.B a)) :
    StateT.run (σ := no_index _) (α := no_index (I.B a))
        (scripted draw fallback (no_index (.inl a))) rows =
      (·, rows) <$> draw a := by
  change (draw a >>= fun b => pure (b, rows)) = _
  simp

variable [MonadAttach n] [ExactMonadAttach n]

/-- A scripted private call can give exactly the answers of its draw. -/
@[simp]
theorem canReturn_scripted_inl (draw : Handler n I) (fallback : (a : E.A) → E.B a) (a : I.A)
    (b : I.B a) :
    MonadAttach.CanReturn (α := no_index (I.B a)) (scripted draw fallback (no_index (.inl a))) b ↔
      MonadAttach.CanReturn (draw a) b := by
  change (∃ rows rows', MonadAttach.CanReturn (draw a >>= fun b => pure (b, rows)) (b, rows')) ↔ _
  simp

/-- A scripted public call can give every answer, each on some script. -/
@[simp]
theorem canReturn_scripted_inr (draw : Handler n I) (fallback : (a : E.A) → E.B a) (a : E.A)
    (b : E.B a) :
    MonadAttach.CanReturn (α := no_index (E.B a)) (scripted draw fallback (no_index (.inr a)))
      b := by
  classical
  refine ⟨[Function.update fallback a b], [], ?_⟩
  change MonadAttach.CanReturn (pure (Function.update fallback a b a, [])) (b, [])
  simp

end Script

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

/-- **Resource growth along possible answers.** Suppose every answer the handler can give at `a` is
allowed, and each call at `a` raises a measure `f` of the handler state by at most `c a`. Then on
every possible result of running a program within budget `B` along allowed answers, from a state
whose measure is at most the amount already spent, the measure is at most `B`. -/
theorem IsChargeBoundUnder.le_of_canReturn_run_liftM {σ : Type uB} (h : Handler (StateT σ m) P)
    (f : σ → ω) {c : P.A → ω} {allows : (a : P.A) → P.B a → Prop}
    (hstep : ∀ a σ₁ z, MonadAttach.CanReturn ((h a).run σ₁) z → allows a z.1 ∧ f z.2 ≤ f σ₁ + c a)
    {x : FreeM P α} (hx : x.IsChargeBoundUnder c allows B s) {σ₀ : σ} (hσ : f σ₀ ≤ s) {z : α × σ}
    (hz : MonadAttach.CanReturn ((x.liftM h).run σ₀) z) : f z.2 ≤ B := by
  induction x using FreeM.rec generalizing s σ₀ with
  | pure a =>
    obtain rfl := LawfulMonadAttach.eq_of_canReturn_pure (m := m) hz
    exact hσ.trans hx
  | liftBind a r ih =>
    change MonadAttach.CanReturn ((h a >>= fun b => (r b).liftM h).run σ₀) z at hz
    rw [StateT.run_bind] at hz
    obtain ⟨p, hp, hz⟩ := LawfulMonadAttach.canReturn_bind_imp' hz
    obtain ⟨hb, hf⟩ := hstep a σ₀ p hp
    exact ih p.1 (hx.2 p.1 hb) (hf.trans (by gcongr)) hz

/-- **Resource growth.** If each call at `a` raises a measure `f` of the handler state by at most
`c a`, then on every possible result of running a program within budget `B` from a state whose
measure is at most the amount already spent, the measure is at most `B`. -/
theorem IsChargeBound.le_of_canReturn_run_liftM {σ : Type uB} (h : Handler (StateT σ m) P)
    (f : σ → ω) {c : P.A → ω}
    (hstep : ∀ a σ₁ z, MonadAttach.CanReturn ((h a).run σ₁) z → f z.2 ≤ f σ₁ + c a)
    {x : FreeM P α} (hx : x.IsChargeBound c B s) {σ₀ : σ} (hσ : f σ₀ ≤ s) {z : α × σ}
    (hz : MonadAttach.CanReturn ((x.liftM h).run σ₀) z) : f z.2 ≤ B :=
  (hx.under fun _ _ => True).le_of_canReturn_run_liftM h f
    (fun a σ₁ z hz => ⟨trivial, hstep a σ₁ z hz⟩) hσ hz

/-- On every possible result of an instrumented run, the amount spent is at most `B` as soon as the
program stays within `B` along the answers the handler can give. -/
theorem IsChargeBoundUnder.le_of_canReturn_run_liftM_withCharge {ω : Type uB} [Add ω] [Zero ω]
    [LE ω] {B s : ω} (h : Handler m P) {c : P.A → ω} {x : FreeM P α}
    (hx : x.IsChargeBoundUnder c (fun a => MonadAttach.CanReturn (h a)) B s) {z : α × ω}
    (hz : MonadAttach.CanReturn ((x.liftM (h.withCharge c)).run s) z) : z.2 ≤ B := by
  induction x using FreeM.rec generalizing s with
  | pure a =>
    obtain rfl := LawfulMonadAttach.eq_of_canReturn_pure (m := m) hz
    exact hx
  | liftBind a r ih =>
    rw [Handler.run_liftM_withCharge_liftBind] at hz
    obtain ⟨b, hb, hz⟩ := LawfulMonadAttach.canReturn_bind_imp' hz
    exact ih b (hx.2 b hb) hz

/-- On every possible result of an instrumented run of a program within budget `B`, the amount
spent is at most `B`. -/
theorem IsChargeBound.le_of_canReturn_run_liftM_withCharge {ω : Type uB} [Add ω] [Zero ω]
    [LE ω] {B s : ω} (h : Handler m P) {c : P.A → ω}
    {x : FreeM P α} (hx : x.IsChargeBound c B s) {z : α × ω}
    (hz : MonadAttach.CanReturn ((x.liftM (h.withCharge c)).run s) z) : z.2 ≤ B :=
  (hx.under _).le_of_canReturn_run_liftM_withCharge h hz

end Growth

/-! ## Observing a budget through scripted replies -/

section Scripted

variable {I : PFunctor.{uA, uB}} {E : PFunctor.{uB, uB}} {T : Type uB} {C : Type uB}
  {n : Type uB → Type v} [Monad n] [LawfulMonad n] [MonadAttach n] [ExactMonadAttach n]

/-- If a call can give the answer `b`, then prefixing a fixed list of rows turns every possible run
of the continuation at `b` into a possible run of the whole program. -/
private theorem exists_canReturn_scripted_liftBind [Add C] (draw : Handler n I)
    (fallback : (a : E.A) → E.B a) (c : (I + E : PFunctor.{max uA uB, uB}).A → C)
    (a : (I + E : PFunctor.{max uA uB, uB}).A)
    (r : (I + E : PFunctor.{max uA uB, uB}).B a → FreeM (I + E : PFunctor.{max uA uB, uB}) T)
    {b : (I + E : PFunctor.{max uA uB, uB}).B a}
    (hb : MonadAttach.CanReturn (draw.scripted fallback a) b) :
    ∃ pre, ∀ s rows z, MonadAttach.CanReturn
        ((((r b).liftM ((draw.scripted fallback).withCharge c)).run (s + c a)).run rows) z →
      MonadAttach.CanReturn
        ((((FreeM.liftBind a r).liftM ((draw.scripted fallback).withCharge c)).run s).run
          (pre ++ rows)) z := by
  classical
  suffices ∃ pre, ∀ rows,
      MonadAttach.CanReturn ((draw.scripted fallback a).run (pre ++ rows)) (b, rows) by
    obtain ⟨pre, h⟩ := this
    refine ⟨pre, fun s rows z hz => ?_⟩
    rw [Handler.run_liftM_withCharge_liftBind, StateT.run_bind]
    exact ExactMonadAttach.canReturn_bind (h rows) hz
  rcases a with a | a
  · refine ⟨[], fun rows => ?_⟩
    rw [Handler.run_scripted_inl]
    exact MonadAttach.canReturn_map_iff.2 ⟨b, (Handler.canReturn_scripted_inl ..).1 hb, rfl⟩
  · refine ⟨[Function.update fallback a b], fun rows => ?_⟩
    rw [Handler.run_scripted_inr]
    exact MonadAttach.canReturn_pure_iff.2 (by simp)

/-- For every completed path whose private answers can be drawn, some finite script makes that path
a possible run. Whatever the meter starts at and whatever follows the script, the run returns the
output of the path, adds its charge to the meter and leaves the rest of the script unread. -/
theorem Path.exists_canReturn_scripted [AddMonoid C] (draw : Handler n I)
    (fallback : (a : E.A) → E.B a) (c : (I + E : PFunctor.{max uA uB, uB}).A → C)
    (x : FreeM (I + E : PFunctor.{max uA uB, uB}) T) (p : Path x)
    (hp : ∀ i ∈ (trace x p).toList, MonadAttach.CanReturn (draw.scripted fallback i.1) i.2) :
    ∃ rows, ∀ (s : C) (rest : List ((a : E.A) → E.B a)), MonadAttach.CanReturn
      (((x.liftM ((draw.scripted fallback).withCharge c)).run s).run (rows ++ rest))
      ((output x p, s + charge c x p), rest) := by
  induction x using FreeM.rec with
  | pure t => exact ⟨[], fun s rest => by simp⟩
  | liftBind a r ih =>
    obtain ⟨b, p⟩ := p
    rw [trace_liftBind] at hp
    obtain ⟨rows, h⟩ := ih b p fun i hi => hp i (List.mem_cons_of_mem _ hi)
    obtain ⟨pre, h'⟩ := exists_canReturn_scripted_liftBind draw fallback c a r
      (hp ⟨a, b⟩ List.mem_cons_self)
    refine ⟨pre ++ rows, fun s rest => ?_⟩
    rw [charge_liftBind, ← add_assoc, List.append_assoc]
    exact h' s _ _ (h (s + c a) rest)

section Bound

variable [Add C] [Zero C] [Preorder C] [CanonicallyOrderedAdd C] {B s : C}

/-- **The meter of scripted runs determines the budget.** A program stays within `B` along the
answers its private draws can give exactly when every possible run, on every script, ends with at
most `B` spent. Every private call reached along those answers must have an answer its draw can
give, since a run that gets stuck returns no meter. -/
theorem isChargeBoundUnder_iff_scripted (draw : Handler n I) (fallback : (a : E.A) → E.B a)
    {c : (I + E : PFunctor.{max uA uB, uB}).A → C} {x : FreeM (I + E : PFunctor.{max uA uB, uB}) T}
    (hx : (x.restrict fun a => MonadAttach.CanReturn (draw.scripted fallback a)).ProgramProgress) :
    x.IsChargeBoundUnder c (fun a => MonadAttach.CanReturn (draw.scripted fallback a)) B s ↔
      ∀ rows z, MonadAttach.CanReturn
        (((x.liftM ((draw.scripted fallback).withCharge c)).run s).run rows) z → z.1.2 ≤ B := by
  refine ⟨fun h rows z hz => h.le_of_canReturn_run_liftM_withCharge _ ⟨rows, z.2, hz⟩, fun h => ?_⟩
  induction x using FreeM.rec generalizing s with
  | pure t => exact h [] ((t, s), []) (MonadAttach.canReturn_pure_iff.2 rfl)
  | liftBind a r ih =>
    have key : ∀ b, MonadAttach.CanReturn (draw.scripted fallback a) b →
        (r b).IsChargeBoundUnder c
          (fun a => MonadAttach.CanReturn (draw.scripted fallback a)) B (s + c a) := by
      refine fun b hb => ih b (hx.2 ⟨b, hb⟩) fun rows z hz => ?_
      obtain ⟨pre, h'⟩ := exists_canReturn_scripted_liftBind draw fallback c a r hb
      exact h _ z (h' s rows z hz)
    obtain ⟨⟨b, hb⟩⟩ := hx.1
    exact ⟨((isChargeBoundUnder_iff_isRollBoundUnder _).1 (key b hb)).1, key⟩

/-- When the private draws can give every answer, scripted runs determine the full charge bound.
Every reached call must have an answer. -/
theorem isChargeBound_iff_scripted (draw : Handler n I) (fallback : (a : E.A) → E.B a)
    (full : ∀ a b, MonadAttach.CanReturn (draw a) b)
    {c : (I + E : PFunctor.{max uA uB, uB}).A → C} {x : FreeM (I + E : PFunctor.{max uA uB, uB}) T}
    (hx : x.ProgramProgress) :
    x.IsChargeBound c B s ↔
      ∀ rows z, MonadAttach.CanReturn
        (((x.liftM ((draw.scripted fallback).withCharge c)).run s).run rows) z → z.1.2 ≤ B := by
  have hall : ∀ a b, MonadAttach.CanReturn (draw.scripted fallback a) b := by
    rintro (a | a) b
    · exact (Handler.canReturn_scripted_inl ..).2 (full a b)
    · exact Handler.canReturn_scripted_inr ..
  rw [← isChargeBoundUnder_iff_scripted draw fallback (hx.restrict_of_forall hall)]
  refine ⟨fun h => h.under _, fun h => (isChargeBoundUnder_true_iff x).1 ?_⟩
  exact h.mono_allows fun a b _ => hall a b

variable {J : PFunctor.{uA₂, uB}} {n' : Type uB → Type w} [Monad n'] [LawfulMonad n']
  [MonadAttach n'] [LawfulMonadAttach n'] {c : (I + E : PFunctor.{max uA uB, uB}).A → C}
  {d : (J + E : PFunctor.{max uA₂ uB, uB}).A → C} {x : FreeM (I + E : PFunctor.{max uA uB, uB}) T}
  {y : FreeM (J + E : PFunctor.{max uA₂ uB, uB}) T} {draw : Handler n I} {other : Handler n' J}
  {fallback : (a : E.A) → E.B a}

/-- **Budgets pass along observations.** Suppose that on every script each possible result of `x`,
meter included, is a possible result of `y`, and that every private call `x` reaches has an answer
its draw can give. Then `x` stays within every budget of `y`, along the answers that each program's
own private draws can give. The private interfaces, their monads and their charges need not be
related. -/
theorem IsChargeBoundUnder.of_scripted
    (hy : y.IsChargeBoundUnder d (fun a => MonadAttach.CanReturn (other.scripted fallback a)) B s)
    (hx : (x.restrict fun a => MonadAttach.CanReturn (draw.scripted fallback a)).ProgramProgress)
    (obs : ∀ rows z,
      MonadAttach.CanReturn
        (((x.liftM ((draw.scripted fallback).withCharge c)).run s).run rows) z →
      MonadAttach.CanReturn
        (((y.liftM ((other.scripted fallback).withCharge d)).run s).run rows) z) :
    x.IsChargeBoundUnder c (fun a => MonadAttach.CanReturn (draw.scripted fallback a)) B s :=
  (isChargeBoundUnder_iff_scripted draw fallback hx).2 fun rows z hz =>
    hy.le_of_canReturn_run_liftM_withCharge _ ⟨rows, z.2, obs rows z hz⟩

/-- `IsChargeBoundUnder.of_scripted` for full charge bounds: the draws of `x` can give every answer
and every call it reaches has one. Nothing is asked of the draws of `y`. -/
theorem IsChargeBound.of_scripted (hy : y.IsChargeBound d B s)
    (full : ∀ a b, MonadAttach.CanReturn (draw a) b) (hx : x.ProgramProgress)
    (obs : ∀ rows z,
      MonadAttach.CanReturn
        (((x.liftM ((draw.scripted fallback).withCharge c)).run s).run rows) z →
      MonadAttach.CanReturn
        (((y.liftM ((other.scripted fallback).withCharge d)).run s).run rows) z) :
    x.IsChargeBound c B s :=
  (isChargeBound_iff_scripted draw fallback full hx).2 fun rows z hz =>
    hy.le_of_canReturn_run_liftM_withCharge (other.scripted fallback) ⟨rows, z.2, obs rows z hz⟩

end Bound

end Scripted

end FreeM

end PFunctor
