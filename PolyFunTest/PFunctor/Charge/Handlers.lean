/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cost.Tactic
public import PolyFun.PFunctor.Handler.Charge

/-!
# Charges through handlers

Checks for `PolyFun.PFunctor.Handler.Charge`:

* a handler that implements each call by two calls is within twice the charge, and simulating
  through it doubles a unit budget, statelessly and through a counting state; composing it with
  itself is within four times the charge, in budget and in value form;
* instrumented runs stay within budget, and a run through a deterministic handler is the output
  and charge of the path it picks;
* the budget gate is transparent within budget and refuses beyond it, and the gate with a
  fallback answers beyond it;
* a caching handler makes a target call only on a miss, which grows its cache, so the amortized
  transfer bounds its target calls by the growth of the cache;
* a pausing run makes at most as many target calls as its potential pays for, with or without a
  charge on the source program, and a paused continuation keeps the program's budget;
* scripted runs reveal the budget of a program along the answers its private draws can give, and
  pass budgets between programs with different private interfaces.
-/

public section

open PFunctor PFunctor.FreeM

namespace PolyFunTest.ChargeHandlers

/-! ## Free and stateful handlers -/

/-- A single interface with two answers. -/
abbrev Coin : PFunctor := ⟨Unit, fun _ => Bool⟩

/-- Implement each call by two calls, returning the second answer. -/
def doubled : Handler (FreeM Coin) Coin where
  toFun _ := do
    let _ ← FreeM.lift (P := Coin) ()
    FreeM.lift (P := Coin) ()

example : doubled.WithinCharge (fun _ => (1 : ℕ)) (fun _ => 2) := fun _ => by
  cost_bound [doubled]

/-- Certificates compose: doubling twice is within four times the charge. -/
example : (doubled.comp doubled).WithinCharge (fun _ => (1 : ℕ)) (fun _ => 4) :=
  Handler.WithinCharge.comp (d := fun _ => 2) (fun _ => by cost_bound [doubled])
    (fun _ => by cost_bound [doubled])

/-- In value form, the composite costs at most the cost of its parts. -/
example : FreeM.handlerCost (fun _ => (1 : ℕ∞)) (doubled.comp doubled) ≤ fun _ => 4 := by
  refine (Handler.handlerCost_comp_le doubled doubled _).trans fun a => ?_
  have h2 : FreeM.handlerCost (fun _ => (1 : ℕ∞)) doubled = fun _ => 2 := by
    funext a
    simp [FreeM.handlerCost, doubled]
    norm_num
  rw [h2]
  simp [FreeM.handlerCost, doubled]
  norm_num

/-- Doubling a natural-number budget. -/
def double : ℕ →+o ℕ where
  toFun n := 2 * n
  map_zero' := rfl
  map_add' a b := by omega
  monotone' a b h := by dsimp only; omega

example {α : Type} (x : FreeM Coin α) (n : ℕ) (hx : x.IsChargeBound (fun _ => 1) n) :
    (x.liftM doubled).IsChargeBound (fun _ => 1) (2 * n) := by
  have h2 : x.IsChargeBound (fun _ => 2) (2 * n) := hx.map double
  exact h2.liftM doubled fun _ => by cost_bound [doubled]

/-- A counting handler: each call increments a counter and makes two calls. -/
def counted : Handler (StateT ℕ (FreeM Coin)) Coin where
  toFun a := do
    modify (· + 1)
    StateT.lift (doubled a)

example {α : Type} (x : FreeM Coin α) (n : ℕ) (hx : x.IsChargeBound (fun _ => 2) n) (k : ℕ) :
    ((x.liftM counted).run k).IsChargeBound (fun _ => 1) n :=
  hx.run_liftM counted (fun _ σ => by cost_bound [counted, doubled]) k

/-! ## Instrumented and deterministic runs -/

def chgN : Coin.A → ℕ := fun _ => 2

/-- Always answer `true`. -/
def answer : Handler Id Coin where
  toFun _ := true

def flips : FreeM Coin Bool := do
  let b ← FreeM.lift (P := Coin) ()
  if b then FreeM.lift (P := Coin) () else pure false

/-- The instrumented run spends `4`, within the budget. -/
example : ((flips.liftM (answer.withCharge chgN)).run 0).2 = 4 := rfl

example : ((flips.liftM (answer.withCharge chgN)).run 0).2 ≤ 4 :=
  (show flips.IsChargeBound chgN 4 by cost_bound [flips, chgN]).le_of_canReturn_run_liftM_withCharge
    answer rfl

/-- The instrumented deterministic run is the output and charge of the path it picks. -/
example : ((flips.liftM (answer.withCharge fun _ => (3 : ℕ))).run 0).run =
    (output flips (Path.ofHandler (fun _ => true) flips),
      Path.charge (fun _ => (3 : ℕ)) flips (Path.ofHandler (fun _ => true) flips)) := by
  rw [Handler.run_liftM_withCharge_id, zero_add]
  rfl

/-- The writer form logs the same charge as the state form. -/
example : (flips.liftM (answer.withChargeW chgN)).run.run = (true, Multiplicative.ofAdd 4) := rfl

/-- On each completed path, the writer log is that path's charge. -/
example {α : Type} (x : FreeM Coin α) :
    MonadAttach.support (x.liftM ((Handler.id Coin).withChargeW chgN)).run =
      Set.range fun p : Path x => (output x p, Multiplicative.ofAdd (Path.charge chgN x p)) :=
  Handler.support_run_liftM_id_withChargeW chgN x

/-! ## Gates -/

/-- Within budget the gate is transparent; with budget `3` the second call is refused. -/
example : ((flips.liftM (answer.withBudget chgN 4)).run 0).run =
    some <$> (flips.liftM (answer.withCharge chgN)).run 0 :=
  Handler.run_liftM_withBudget_of_isChargeBound answer chgN (by cost_bound [flips, chgN])

example : ((flips.liftM (answer.withBudget chgN 3)).run 0).run = none := rfl

abbrev Keys : PFunctor.{0, 0} := ⟨ℕ, fun _ => Bool⟩

def answerTrue : Handler Id Keys where
  toFun _ := true

def twoKeys : FreeM Keys Bool := do
  let _ ← FreeM.lift (P := Keys) 1
  FreeM.lift (P := Keys) 2

/-- Within budget, the gate with a fallback answers every call with the handler. -/
example : (twoKeys.liftM (answerTrue.withBudgetOr (fun _ => (1 : ℕ)) 2 fun _ => false)).run 0 =
    (twoKeys.liftM (answerTrue.withCharge fun _ => (1 : ℕ))).run 0 :=
  Handler.run_liftM_withBudgetOr_of_isChargeBound answerTrue _ _ (by cost_bound [twoKeys])

/-- Beyond budget, the second call gets the fallback. -/
example :
    ((twoKeys.liftM (answerTrue.withBudgetOr (fun _ => (1 : ℕ)) 1 fun _ => false)).run 0).run =
      (false, 1) := rfl

/-! ## A caching handler -/

/-- Answer a key from the cache when it has been seen, otherwise query it and remember it. -/
def cached : Handler (StateT (Finset ℕ) (FreeM Keys)) Keys where
  toFun k cache :=
    if k ∈ cache then pure (true, cache)
  else (fun b => (b, insert k cache)) <$> FreeM.lift (P := Keys) k

theorem cached_step (a : ℕ) (σ₁ : Finset ℕ) (r : Path ((cached a).run σ₁)) :
    Path.charge (fun _ => (1 : ℕ)) _ r + σ₁.card ≤ (output _ r).2.card + 0 := by
  by_cases h : a ∈ σ₁
  · have hx : (cached a).run σ₁ = pure (true, σ₁) := by simp [cached, StateT.run, h]
    revert r
    rw [hx]
    intro r
    exact le_of_eq (by simp)
  · have hx : (cached a).run σ₁ = (fun b => (b, insert a σ₁)) <$> FreeM.lift (P := Keys) a := by
      simp [cached, StateT.run, h]
    revert r
    rw [hx]
    rintro ⟨b, ⟨⟩⟩
    change 1 + 0 + σ₁.card ≤ (insert a σ₁).card + 0
    rw [Finset.card_insert_of_notMem h]
    omega

/-- Every completed path of a cached run makes at most as many target calls as the cache grew. -/
example {α : Type} (x : FreeM Keys α) (σ₀ : Finset ℕ) (q : Path ((x.liftM cached).run σ₀)) :
    Path.charge (fun _ => (1 : ℕ)) _ q + σ₀.card ≤ (output _ q).2.card := by
  obtain ⟨p, -, hle⟩ := Path.exists_run_liftM_amortized cached (fun σ => σ.card)
    (c := fun _ => (0 : ℕ)) cached_step x σ₀ q
  have hp : Path.charge (fun _ => (0 : ℕ)) x p = 0 :=
    Path.charge_map_addMonoidHom (c := fun _ : Keys.A => (0 : ℕ)) (0 : ℕ →+ ℕ) x p
  simpa [hp] using hle

/-! ## A pausing run -/

/-- Answer the first `k` calls with one target call each, then pause. -/
def gate (k : ℕ) (a : Keys.A) (used : ℕ) : FreeM Keys (Option (Keys.B a × ℕ)) :=
  if used < k then .liftBind a fun b => .pure (some (b, used + 1)) else .pure none

/-- Free calls cost nothing. -/
theorem isChargeBound_free {α : Type} (x : FreeM Keys α) :
    x.IsChargeBound (fun _ => (0 : ℕ)) 0 0 := by
  induction x using FreeM.rec with
  | pure a => exact le_rfl
  | liftBind a r ih => exact ⟨le_rfl, ih⟩

/-- Whatever the program, a run through `gate k` makes at most `k` target calls: the potential
`k - used` pays for each one. -/
example {α : Type} (k : ℕ) (x : FreeM Keys α) :
    (runUntil (gate k) x 0).IsChargeBound (fun _ => 1) k 0 := by
  refine IsChargeBound.runUntil (B := 0) (c := fun _ => 0) (fun used => k - used)
    (fun _ => Nat.zero_le _) (fun a used e he => ?_) (isChargeBound_free x) (by omega)
  unfold gate
  split_ifs with hk
  · exact ⟨by change e + 1 ≤ k; omega,
      fun _ => by change e + 1 + (k - (used + 1)) ≤ e + (k - used) + 0; omega⟩
  · change e + (k - used) ≤ e + (k - used) + 0
    omega

/-- Answer every call by one target call, never pausing. -/
def relay (a : Keys.A) (used : ℕ) : FreeM Keys (Option (Keys.B a × ℕ)) :=
  .liftBind a fun b => .pure (some (b, used))

/-- With a nonzero source charge: relaying keeps a unit budget, with the zero potential. -/
example {α : Type} (n : ℕ) (x : FreeM Keys α) (hx : x.IsChargeBound (fun _ => 1) n) :
    (runUntil relay x 0).IsChargeBound (fun _ => 1) n 0 :=
  IsChargeBound.runUntil (h := relay) (d := fun _ => 1) (fun _ => (0 : ℕ)) (fun _ => le_rfl)
    (fun _ _ e he => ⟨by simpa using he, fun _ => by change e + 1 + 0 ≤ e + 0 + 1; omega⟩) hx
    (by simp)

/-- A paused continuation never needs more than the interrupted program's budget. -/
example {α : Type} (k n : ℕ) (x : FreeM Keys α) (hx : x.IsChargeBound (fun _ => (1 : ℕ)) n)
    {a : Keys.A} {kont : Keys.B a → FreeM Keys α} {used : ℕ}
    (hz : (Sum.inr ⟨a, kont⟩, used) ∈ MonadAttach.support (runUntil (gate k) x 0)) :
    (FreeM.liftBind a kont).IsChargeBound (fun _ => (1 : ℕ)) n :=
  hx.runUntil_paused hz

/-! ## Budgets observed through scripted replies

The first examples run `simp` on scripted calls and compute a run whose private draw leaves the
script alone. The examples on `hiddenCall` show that scripted runs only see the budget along the
answers the draws can give: the full budget needs draws that can give every answer. The `Stuck`
example shows that both laws need an answer at every reached private call. The last example passes a
budget between programs with different private interfaces. -/

example (draw : Handler (FreeM Coin) Coin) (b : Bool) (h : MonadAttach.CanReturn (draw ()) b) :
    MonadAttach.CanReturn (draw.scripted (E := Coin) (fun _ => false) (.inl ())) b := by
  simpa using h

example (draw : Handler (FreeM Coin) Coin) (b : Bool) :
    MonadAttach.CanReturn (draw.scripted (E := Coin) (fun _ => false) (.inr ())) b := by
  simp

/-- The meter of the public calls: private calls are free. -/
abbrev publicCost {I : PFunctor.{0, 0}} : (I + Coin : PFunctor.{0, 0}).A → ℕ :=
  Sum.elim (fun _ => 0) fun _ => 1

theorem programProgress_coins {α : Type} (x : FreeM (Coin + Coin) α) : x.ProgramProgress :=
  @programProgress_of_nonempty _ _ (by rintro (a | a) <;> exact ⟨false⟩) x

/-- One repeated request gets two different replies, with a private draw in between. The third row
stays unread. -/
example :
    let x : FreeM (Coin + Coin) (Bool × Bool) := do
      let a ← FreeM.lift (P := Coin + Coin) (.inr ())
      let _ ← FreeM.lift (P := Coin + Coin) (.inl ())
      let b ← FreeM.lift (P := Coin + Coin) (.inr ())
      pure (a, b)
    let draw : Handler Id Coin := ⟨fun _ => false⟩
    ((x.liftM ((draw.scripted (E := Coin) fun _ => false).withCharge publicCost)).run 3).run
      [fun _ => true, fun _ => false, fun _ => true] =
        (((true, false), 5), [fun _ => true]) :=
  rfl

/-- The only public call occurs after the private answer `true`. -/
def hiddenCall : FreeM (Coin + Coin) Unit := do
  let b : Bool ← FreeM.lift (P := Coin + Coin) (.inl ())
  if b then
    let _ ← FreeM.lift (P := Coin + Coin) (.inr ())
    pure ()
  else pure ()

theorem not_isChargeBound_hiddenCall : ¬hiddenCall.IsChargeBound publicCost 0 :=
  fun h => Nat.not_succ_le_zero 0 (h.2 true).1

/-- If the private draw always answers `false`, no script reveals the charged branch, and the
program has budget `0` along the answers of that draw. -/
example :
    let draw : Handler Id Coin := ⟨fun _ => false⟩
    hiddenCall.IsChargeBoundUnder publicCost
      (fun a => MonadAttach.CanReturn (draw.scripted (E := Coin) (fun _ => false) a)) 0 := by
  intro draw
  refine (isChargeBoundUnder_iff_scripted draw _
    (programProgress_restrict_of_forall_exists ?_)).2 fun rows z hz => ?_
  · rintro (a | a)
    · exact ⟨false, (Handler.canReturn_scripted_inl ..).2 rfl⟩
    · exact ⟨false, Handler.canReturn_scripted_inr ..⟩
  · obtain rfl : z = (((), 0), rows) := hz.symm
    exact le_rfl

/-- If the private draw can answer `true`, some script reveals it. -/
example :
    let draw : Handler (FreeM Coin) Coin := Handler.id Coin
    ∃ rows z, MonadAttach.CanReturn
      (((hiddenCall.liftM ((draw.scripted (E := Coin) fun _ => false).withCharge publicCost)).run
        0).run rows) z ∧ 0 < z.1.2 := by
  intro draw
  by_contra! h
  exact not_isChargeBound_hiddenCall ((isChargeBound_iff_scripted draw _
    (fun _ b => FreeM.CanReturn.liftBind b (FreeM.CanReturn.pure b))
    (programProgress_coins _)).2 h)

/-- A private interface whose only call has no answer. -/
abbrev Stuck : PFunctor := ⟨Unit, fun _ => Empty⟩

/-- A public call followed by a call that never returns costs one, but no run returns a meter. -/
example :
    let x : FreeM (Stuck + Coin) Unit := do
      let _ ← FreeM.lift (P := Stuck + Coin) (.inr ())
      let e ← FreeM.lift (P := Stuck + Coin) (.inl ())
      nomatch (e : Empty)
    let draw : Handler (FreeM Stuck) Stuck := Handler.id Stuck
    ¬x.IsChargeBound publicCost 0 ∧
      ¬x.IsChargeBoundUnder publicCost
        (fun a => MonadAttach.CanReturn (draw.scripted (E := Coin) (fun _ => false) a)) 0 ∧
      ∀ rows z, ¬MonadAttach.CanReturn
        (((x.liftM ((draw.scripted (E := Coin) fun _ => false).withCharge publicCost)).run 0).run
          rows) z := by
  refine ⟨fun h => Nat.not_succ_le_zero 0 h.1, fun h => Nat.not_succ_le_zero 0 h.1,
    fun rows z hz => ?_⟩
  simp only [FreeM.liftM_bind, liftM_lift, StateT.run_bind, Handler.run_withCharge,
    Handler.run_scripted_inr, Handler.run_scripted_inl, bind_map_left,
    MonadAttach.canReturn_bind_iff] at hz
  obtain ⟨-, -, e, -⟩ := hz
  exact e.elim

/-- A coin toss that does not affect the public calls keeps the budget of the program without it,
which has no private calls at all and runs in another monad. -/
example :
    let x : FreeM (Coin + Coin) Bool := do
      let _ ← FreeM.lift (P := Coin + Coin) (.inl ())
      FreeM.lift (P := Coin + Coin) (.inr ())
    x.IsChargeBound publicCost 1 := by
  intro x
  let y : FreeM ((0 : PFunctor.{0, 0}) + Coin) Bool :=
    FreeM.lift (P := (0 : PFunctor.{0, 0}) + Coin) (.inr ())
  have hy : y.IsChargeBound publicCost 1 := ⟨le_rfl, fun _ => le_rfl⟩
  let other : Handler Id (0 : PFunctor.{0, 0}) := ⟨fun a => PEmpty.elim a⟩
  refine hy.of_scripted (draw := Handler.id Coin) (other := other) (fallback := fun _ => false)
    (fun _ b => FreeM.CanReturn.liftBind b (FreeM.CanReturn.pure b))
    (programProgress_coins _) fun rows z hz => ?_
  simp only [x, FreeM.liftM_bind, liftM_lift, StateT.run_bind, Handler.run_withCharge,
    Handler.run_scripted_inl, bind_map_left, MonadAttach.canReturn_bind_iff] at hz
  obtain ⟨-, -, hz⟩ := hz
  obtain rfl := MonadAttach.canReturn_pure_iff.1 (show MonadAttach.CanReturn (m := FreeM Coin)
    (pure ((rows.headD (fun _ => false) (), 1), rows.tail)) z from hz)
  exact rfl

end PolyFunTest.ChargeHandlers
