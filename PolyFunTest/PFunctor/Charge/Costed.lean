/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Handler.Costed
public import PolyFun.PFunctor.Handler.CostGrading
public import PolyFun.PFunctor.Handler.Stateful.Charge
public import PolyFun.PFunctor.Free.Cost.Tactic

/-!
# Costed handlers

Checks for `PolyFun.PFunctor.Handler.Costed` and `PolyFun.PFunctor.Handler.Stateful.Charge`:

* hash queries implemented by two compression calls each, and compression calls by three steps
  each, are costed links with exchanges `2 •` and `3 •`, and they compose into a link with
  exchange `6 •`;
* a budget of `q` hash queries transfers to `6 q` steps, and in value form the worst-case cost is
  at most the exchanged cost;
* a reduction with one setup call and one finishing call has the affine bound `1 + 2 q + 1`;
* stateful certificates compose along `link`;
* a stateful reduction adds a setup and a final stage to the exchanged client budget, and the
  invariant form applies to a package with no charge that holds from every state;
* charge bounds grade the Kleisli category at unit and overhead `0`, an arrow with one query per
  input has grade `1` through an ordinary import, and the hash layer, as a change of cost model,
  doubles the grade.
-/

public section

open PFunctor PFunctor.FreeM PFunctor.Handler

namespace PolyFunTest.ChargeCosted

/-- Hash queries, compression calls and machine steps, each with a Boolean answer. -/
abbrev Hash : PFunctor.{0, 0} := ⟨Unit, fun _ => Bool⟩
abbrev Compress : PFunctor.{0, 0} := ⟨Unit, fun _ => Bool⟩
abbrev Step : PFunctor.{0, 0} := ⟨Unit, fun _ => Bool⟩

/-- Scale a natural-number count. -/
@[expose] def scale (k : ℕ) : ℕ →+o ℕ where
  toFun n := k * n
  map_zero' := by simp
  map_add' a b := Nat.mul_add k a b
  monotone' _ _ h := by dsimp only; exact Nat.mul_le_mul_left k h

@[simp]
theorem scale_apply (k n : ℕ) : scale k n = k * n :=
  rfl

/-- Each hash query is two compression calls. -/
def hashByCompress : Handler (FreeM Compress) Hash where
  toFun _ := do
    let _ ← FreeM.lift (P := Compress) ()
    FreeM.lift (P := Compress) ()

/-- Each compression call is three steps. -/
def compressBySteps : Handler (FreeM Step) Compress where
  toFun _ := do
    let _ ← FreeM.lift (P := Step) ()
    let _ ← FreeM.lift (P := Step) ()
    FreeM.lift (P := Step) ()

def hashLayer : Costed Hash Compress (fun _ => (1 : ℕ)) (fun _ => 1) where
  handler := hashByCompress
  exchange := scale 2
  certificate _ := by cost_bound [hashByCompress]

def compressLayer : Costed Compress Step (fun _ => (1 : ℕ)) (fun _ => 1) where
  handler := compressBySteps
  exchange := scale 3
  certificate _ := by cost_bound [compressBySteps]

/-- The composite link exchanges a hash query for six steps. -/
example (n : ℕ) : (compressLayer.comp hashLayer).exchange n = 6 * n := by
  simp [compressLayer, hashLayer]
  omega

/-- A specification within `q` hash queries runs within `6 q` steps. -/
example {α : Type} (x : FreeM Hash α) (q : ℕ) (hx : x.IsChargeBound (fun _ => 1) q) :
    (x.liftM (compressLayer.comp hashLayer).handler).IsChargeBound (fun _ => 1) (6 * q) := by
  have h := (compressLayer.comp hashLayer).transfer hx
  simp only [Costed.comp_exchange, OrderAddMonoidHom.comp_apply, scale_apply, map_zero,
    compressLayer, hashLayer] at h
  exact h.mono (by omega)

/-! ## Value form -/

/-- Doubling in `ℕ∞`. -/
@[expose] def doubleENat : ℕ∞ →+o ℕ∞ where
  toFun n := 2 * n
  map_zero' := mul_zero 2
  map_add' a b := mul_add 2 a b
  monotone' _ _ h := by dsimp only; gcongr

@[simp]
theorem doubleENat_apply (n : ℕ∞) : doubleENat n = 2 * n :=
  rfl

def hashLayerENat : Costed Hash Compress (fun _ => (1 : ℕ∞)) (fun _ => (1 : ℕ∞)) where
  handler := hashByCompress
  exchange := doubleENat
  certificate _ := by cost_bound [hashByCompress]

/-- In value form, a simulated program costs at most the exchange of its cost. -/
example {α : Type} (x : FreeM Hash α) :
    cost (fun _ => (1 : ℕ∞)) (x.liftM hashLayerENat.handler) ≤ doubleENat (cost (fun _ => 1) x) :=
  hashLayerENat.cost_liftM_le x

/-! ## Reductions -/

/-- A reduction that makes one compression call before the simulated program, keeping its answer
as a key, and one after it, combining the key with the result. -/
def oneEachSide : CostedReduction Hash Compress (fun _ => (1 : ℕ)) (fun _ => 1) Bool Bool Bool where
  setup := FreeM.lift (P := Compress) ()
  handler _ := hashLayer.handler
  exchange := hashLayer.exchange
  certificate _ := hashLayer.certificate
  finish key b := do
    let c ← FreeM.lift (P := Compress) ()
    pure (b && c && key)
  setupCost := 1
  finishCost := 1
  setup_le := by cost_bound
  finish_le _ _ := by cost_bound

/-- The reduction's cost transformer is affine: `1 + 2 q + 1`. -/
example (x : FreeM Hash Bool) (q : ℕ) (hx : x.IsChargeBound (fun _ => 1) q) :
    (oneEachSide.run x).IsChargeBound (fun _ => 1) (1 + 2 * q + 1) := by
  simpa [CostedReduction.bound, oneEachSide, hashLayer] using oneEachSide.run_isChargeBound hx

/-! ## Stateful packages -/

/-- Each compression call is three steps; the package also counts compressions. -/
def countingSteps : Stateful (FreeM Step) ℕ Compress where
  toFun _ count := do
    let _ ← FreeM.lift (P := Step) ()
    let _ ← FreeM.lift (P := Step) ()
    let b ← FreeM.lift (P := Step) ()
    pure (b, count + 1)

theorem countingSteps_withinCharge :
    countingSteps.WithinCharge (fun _ => (1 : ℕ)) (fun _ => 3) := fun _ count => by
  change (FreeM.bind (FreeM.lift (P := Step) ()) fun _ => FreeM.bind (FreeM.lift (P := Step) ())
    fun _ => FreeM.bind (FreeM.lift (P := Step) ()) fun b =>
      (pure (b, count + 1) : FreeM Step (Bool × ℕ))).IsChargeBound _ _
  cost_bound

/-- The hash layer, lifted to a package with trivial state, linked to the counting package:
each hash query is within `6` steps from every state. -/
example : ((Stateful.lift (S := PUnit) hashByCompress).link countingSteps).WithinCharge
    (fun _ => (1 : ℕ)) (fun _ => 6) := by
  refine Stateful.WithinCharge.link (d := fun _ => 3) ?_ countingSteps_withinCharge
  exact Handler.WithinCharge.lift fun _ => by cost_bound [hashByCompress]

/-- The setup bit seeds a counter. The final step reads the counter after all client calls. -/
example (x : FreeM Compress Bool) (q : ℕ) (hx : x.IsChargeBound (fun _ => 1) q) :
    (FreeM.bind (FreeM.lift (P := Step) ()) fun b =>
      FreeM.bind (countingSteps.run x (Bool.toNat b)) fun r =>
        FreeM.bind (FreeM.lift (P := Step) ()) fun c =>
          pure (r.1 && c, r.2)).IsChargeBound (fun _ => 1) (1 + 3 * q + 1) := by
  refine Stateful.runReduction_isChargeBound (h := fun _ => countingSteps)
    (finish := fun _ r => FreeM.bind (FreeM.lift (P := Step) ()) fun c =>
      pure (r.1 && c, r.2)) Bool.toNat (scale 3) ?_ ?_ hx ?_
  · cost_bound
  · intro k
    simpa [Function.comp_def] using countingSteps_withinCharge
  · intro k r
    cost_bound

/-- Charge local work once and pay for two computations of cost `t` and two steps per call. -/
def linkPrice (t : ℕ) : ℕ × ℕ →+o ℕ where
  toFun u := u.1 + u.2 * (t + t + 2)
  map_zero' := by simp
  map_add' a b := by simp [add_mul]; ac_rfl
  monotone' _ _ h := add_le_add h.1 (Nat.mul_le_mul_right _ h.2)

/-- A pair of independent bounds suffices, with no setup or finishing charge. -/
example {P Q : PFunctor.{0, 0}} {S : Type} (x : FreeM P Bool) (s : S)
    (h : Stateful (FreeM Q) S P) (time calls : P.A → ℕ) (d : Q.A → ℕ) (T q t : ℕ)
    (ht : x.IsChargeBound time T) (hq : x.IsChargeBound calls q)
    (hh : h.WithinCharge d (fun a => time a + calls a * (t + t + 2))) :
    (h.run x s).IsChargeBound d (T + q * (t + t + 2)) := by
  have hx := isChargeBound_prod_iff.mpr ⟨ht, hq⟩
  have hb := Stateful.runReduction_isChargeBound (setup := pure ())
    (h := fun _ => h) (finish := fun _ r => pure r) (fun _ => s) (linkPrice t)
    (A := 0) (F := 0) (isChargeBound_pure _) (fun _ => hh) hx
    (fun _ _ => isChargeBound_pure _)
  simpa [FreeM.bind_pure] using! hb

private theorem discard_state {P Q : PFunctor.{0, 0}} {α β : Type}
    (h : Handler (FreeM Q) P) (x : FreeM P α) (k : α → FreeM Q β) :
    ((Stateful.lift h).run x () >>= fun r => k r.1) = (x.liftM h >>= k) := by
  induction x using FreeM.rec with
  | pure => rfl
  | liftBind a f ih =>
    rw [Stateful.run_liftBind]
    change (((h a >>= fun v => pure (v, ())) >>= fun r =>
      (Stateful.lift h).run (f r.1) r.2) >>= fun r => k r.1) =
        ((h a >>= fun v => (f v).liftM h) >>= k)
    simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind, ih]

/-- With trivial state the theorem recovers the bound for the original program itself. -/
example {P Q : PFunctor.{0, 0}} {σ α β : Type} {c : P.A → ℕ} {d : Q.A → ℕ}
    (r : CostedReduction P Q c d σ α β) {x : FreeM P α} {q : ℕ}
    (hx : x.IsChargeBound c q) : (r.run x).IsChargeBound d (r.bound q) := by
  have hb := Stateful.runReduction_isChargeBound (h := fun k => Stateful.lift (r.handler k))
    (finish := fun k p => r.finish k p.1) (fun _ => ()) r.exchange r.setup_le
    (fun k => (r.certificate k).lift) hx (fun k p => r.finish_le k p.1)
  have he (k : σ) : FreeM.bind ((Stateful.lift (r.handler k)).run x ())
      (fun p => r.finish k p.1) = FreeM.bind (x.liftM (r.handler k)) (r.finish k) :=
    discard_state _ _ _
  simp only [Stateful.runReduction, he] at hb
  exact hb

/-! ## A stateful reduction along an invariant

The package `bouncing` makes as many steps as its state says, so no charge bounds it from every
state. From the states `0` and `1` it stays in them. The last check fails if
`Stateful.runReduction_isChargeBoundUnder` asks for the step bound from every state, or if it
gives the final stage no information about the last state. -/

/-- Make `n` steps. -/
def steps : ℕ → FreeM Step Unit
  | 0 => pure ()
  | n + 1 => FreeM.bind (FreeM.lift (P := Step) ()) fun _ => steps n

theorem steps_isChargeBound_iff (n : ℕ) :
    ∀ B s, (steps n).IsChargeBound (fun _ => (1 : ℕ)) B s ↔ s + n ≤ B := by
  induction n with
  | zero => exact fun _ _ => Iff.rfl
  | succ n ih =>
    intro B s
    change s + 1 ≤ B ∧ (∀ _ : Bool, (steps n).IsChargeBound (fun _ => 1) B (s + 1)) ↔ _
    simp only [ih, forall_const]
    omega

/-- From the state `n`, make `n` steps and move to `1 - n`. -/
def bouncing : Stateful (FreeM Step) ℕ Compress where
  toFun _ n := FreeM.map (fun _ => (true, 1 - n)) (steps n)

/-- Control: no charge bounds `bouncing` from every state. -/
example (c : Unit → ℕ) : ¬bouncing.WithinCharge (fun _ => (1 : ℕ)) c := fun h => by
  have := (steps_isChargeBound_iff _ _ _).1 ((isChargeBound_map_iff _ _).1 (h () (c () + 1)))
  omega

/-- From a state at most `1`, a client with `q` calls and a final stage that makes as many steps
as the last state says are within `q + 1` steps. -/
example (x : FreeM Compress Bool) (q : ℕ) (hx : x.IsChargeBound (fun _ => 1) q) :
    (FreeM.bind (bouncing.run x 0) fun r => steps r.2).IsChargeBound (fun _ => 1) (q + 1) := by
  have h := Stateful.runReduction_isChargeBoundUnder (allowsE := fun _ _ => True)
    (allowsM := fun _ _ => True) (inv := fun _ n => n ≤ 1) (post := fun _ => True)
    (setup := (pure () : FreeM Step Unit)) (h := fun _ => bouncing) (d := fun _ => 1)
    (finish := fun _ r => steps r.2) (fun _ => 0) (OrderAddMonoidHom.id ℕ) (A := 0) (F := 1)
    ((isChargeBoundUnder_true_iff _).2 (isChargeBound_pure _)) (Nat.zero_le 1)
    (fun _ _ n hn => (isChargeBoundUnder_true_iff _).2 <|
      (isChargeBound_map_iff _ _).2 ((steps_isChargeBound_iff n _ _).2 (by simpa using hn)))
    (fun _ _ n _ => (wpFold_map _ _ _ _).mpr
      (wpFold_demonicUnder_of_forall _ (fun _ => ⟨trivial, Nat.sub_le 1 n⟩) _))
    ((isChargeBoundUnder_true_iff _).2 hx) (wpFold_demonicUnder_of_forall _ (fun _ => trivial) _)
    (fun _ r _ hr => (isChargeBoundUnder_true_iff _).2
      ((steps_isChargeBound_iff r.2 _ _).2 (by simpa using hr)))
  simpa using (isChargeBoundUnder_true_iff _).1 h

/-! ## A stateful reduction along allowed answers

Steps are allowed to answer `true` only. The package `guarded`, its setup and the final stage are
within budget only along such answers. The check fails if `Stateful.runReduction_isChargeBoundUnder`
bounds a stage along all answers, loses the postcondition of the setup or of the client, or takes
every answer of the package as allowed. The control exceeds the same budget along all answers. -/

/-- A step answers `true` only. -/
@[expose] def answersTrue (_ : Unit) (b : Bool) : Prop :=
  b = true

/-- Make one step. If it answers `false`, or the state is `false`, make three more. -/
def guarded : Stateful (FreeM Step) Bool Compress where
  toFun _ s := FreeM.bind (FreeM.lift (P := Step) ()) fun b =>
    if b && s then pure (true, true) else FreeM.map (fun _ => (false, false)) (steps 3)

/-- The setup step gives the initial state. The final stage is free at the client output `true`, and
makes three steps otherwise. -/
def guardedReduction (x : FreeM Compress Bool) : FreeM Step Unit :=
  Stateful.runReduction (FreeM.lift (P := Step) ()) (fun _ => guarded) _root_.id
    (fun _ r => if r.1 then pure () else steps 3) x

/-- Along the answers `true`, a client with `q` calls and output `true` is within `1 + q` steps. -/
example (x : FreeM Compress Bool) (q : ℕ)
    (hx : x.IsChargeBoundUnder (fun _ => 1) answersTrue q)
    (hpost : wpFold (OpSpec.demonicUnder answersTrue) x (· = true)) :
    (guardedReduction x).IsChargeBoundUnder (fun _ => 1) answersTrue (1 + q) := by
  refine Stateful.runReduction_isChargeBoundUnder (allowsE := answersTrue) (c := fun _ => 1)
    (inv := fun _ s => s = true) (post := (· = true)) (F := 0) _root_.id (OrderAddMonoidHom.id ℕ)
    ⟨le_rfl, fun _ _ => le_rfl⟩ (fun _ hb => hb) ?_ ?_ hx hpost ?_
  · rintro _ _ _ rfl
    refine ⟨le_rfl, ?_⟩
    rintro _ rfl
    exact le_rfl
  · rintro _ _ _ rfl _ rfl
    exact ⟨rfl, rfl⟩
  · rintro _ ⟨_, _⟩ rfl _
    exact le_rfl

/-- Control: along all answers, a client that makes one call is not within two steps. -/
example : ¬(guardedReduction (FreeM.lift (P := Compress) ())).IsChargeBound (fun _ => (1 : ℕ)) 2 :=
  fun h => absurd ((h.2 true).2 false).1 (by decide)

/-! ## Charge bounds as a cost grading -/

/-- Charge bounds grade the Kleisli category at unit and overhead `0`. -/
example : (FreeM.chargeGrading Hash (fun _ => (1 : ℕ))).unit = 0 ∧
    (FreeM.chargeGrading Hash (fun _ => (1 : ℕ))).overhead = 0 :=
  ⟨rfl, rfl⟩

/-- Through an ordinary import, an arrow with one hash query per input has grade `1`. -/
example : (FreeM.chargeGrading Hash (fun _ => (1 : ℕ))).Costed
    (X := (Unit : CategoryTheory.KleisliCat (FreeM Hash)))
    (Y := (Bool : CategoryTheory.KleisliCat (FreeM Hash)))
    (fun _ => FreeM.lift (P := Hash) ()) 1 :=
  (FreeM.chargeGrading_costed_iff _ _).2 fun _ => by cost_bound

/-- As a change of cost model, the hash layer doubles the grade, and so the composite of the two
layers multiplies it by six. -/
example (q : ℕ) : hashLayer.gradingHom.φ q = 2 * q ∧
    (compressLayer.comp hashLayer).gradingHom.φ q = 6 * q := by
  simp [Costed.gradingHom, compressLayer, hashLayer]
  omega

end PolyFunTest.ChargeCosted
