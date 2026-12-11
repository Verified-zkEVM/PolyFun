/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters, Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.Compile
public import PolyFun.PFunctor.Free.Cost.Value
public import PolyFun.Realizability.Instances

/-!
# Compilation without a bound on the rounds of a loop is false

`Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` bounds the rounds of a loop by the size of its
count or by its cost, and so assumes that each count is at most its size or that a step costs at
least one (`hrounds`). Its counter law (`hnat`, `StepClass.IsNatRep`) asks only for sizes monotone
in the count, as binary counts have, which do not bound a count by its size. In
`StepClass.unconstrained` every map is admissible, and zero sizes meet the counter law, while every
polynomial bound is then a constant, so a polynomial run takes a bounded number of rounds. Two loops
then meet every hypothesis of `Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` but `hrounds`,
at zero prices and charges and with the cost bound `0`. Neither the cost nor the size of the count
bounds their rounds.

* `iter n (λ s. query () s) x` makes `n` calls. A program over the calls and the silent summand
  `y` that erases to it makes at least as many calls (`costUnder_liftM_eraseSilent_le`), so no
  polynomial run implements one, and the conclusion of
  `Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` fails (`not_compileWithoutRoundsStatement`).
* `iter n (λ s. s) x` makes no calls, but its evaluation records two ticks per round. A machine that
  implements the evaluation with each tick a visible step, a call to `y` (`tickedRun`), takes
  `2 * n` rounds (`costUnder_tickedRun_loop`), which no constant bounds
  (`not_exists_polyRun_tickedRun_loop`). So compilation with visible ticks fails even for a term
  that makes no calls (`not_tickedCompileStatement`). Its hypotheses also include an optional
  answer reader, so the form with that reader in place of `hanswer` fails too.

Both statements restate the hypotheses of
`Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le`. `CompileWithoutRoundsStatement` is
`CompileStatementWith` with no condition on the rounds, and an example checks that
`CompileStatementWith` at `hrounds` is the theorem. `TickedCompileStatement` repeats the hypotheses
with `answerOf` added, and no example ties it to the theorem.

The tests fail if a loop takes fewer rounds than these counts, if the hypotheses of
`CompileWithoutRoundsStatement` or `TickedCompileStatement` stop holding of their loop, or if the
hypotheses or the conclusion of `Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` change.
-/

public section

namespace PolyFunTest.CostDCompile

open IPFunctor IPFunctor.CostD IPFunctor.ScopedSignature PFunctor PFunctor.StepClass
  PFunctor.DynSystem.DynComputation

/-! ## The loop -/

/-- Words, with the identity as the one primitive. -/
abbrev words : Ground.{0} :=
  Ground.ofBase Unit (fun _ => List Bool) (fun _ _ => Unit) fun _ x => x

/-- No calls. -/
abbrev noCalls : Effect words where
  E := Empty
  dom e := e.elim
  cod e := e.elim

/-- `iter n (λ s. s) x`, with the identity primitive as the body. -/
def loop : Tm noCalls [.nat, .base ()] (.base ()) :=
  Tm.iter (Tm.var .zero)
    (Tm.lam (Tm.prim (B := words) (a := .base ()) (b := .base ()) () (Tm.var .zero)))
    (Tm.var (.succ .zero))

theorem loop_firstOrder : loop.FirstOrder :=
  .iterLam trivial (.var _) (.prim _ (.var _)) (.var _)

/-- Every step and every primitive at the price `0`. -/
def freePrice : Price words ℕ∞ := ⟨0, fun _ _ => 0⟩

/-- The ticked body of the loop. -/
def loopStep (π : Price words ℕ∞) (s : List Bool) :
    PFunctor.FreeM (Ticked noCalls.toPFunctor ℕ∞) (List Bool) :=
  tick (π.prim (a := .base ()) (b := .base ()) () s) >>= fun _ => pure s

theorem eval_loop (π : Price words ℕ∞) (n : ℕ) (x : List Bool) :
    loop.eval π (counterEnv n x) =
      iterT (Runner.timed noCalls ℕ∞) π (c := .base ()) (loopStep π) x n >>= pure := by
  rw [bind_pure]
  rfl

/-- Each round of the loop costs its two ticks under any charge that allows the ticks. -/
theorem costUnder_iterT_loop_bind {β : Type} (c : (Ticked noCalls.toPFunctor ℕ∞).A → ℕ∞)
    (allows : (a : (Ticked noCalls.toPFunctor ℕ∞).A) → (Ticked noCalls.toPFunctor ℕ∞).B a → Prop)
    (hallows : ∀ w, allows (.inr w) PUnit.unit) (π : Price words ℕ∞) (n : ℕ) (x : List Bool)
    (k : List Bool → PFunctor.FreeM (Ticked noCalls.toPFunctor ℕ∞) β) :
    FreeM.costUnder c allows
        (iterT (Runner.timed noCalls ℕ∞) π (c := .base ()) (loopStep π) x n >>= k) =
      n * (c (.inr π.step) + c (.inr (π.prim (a := .base ()) (b := .base ()) () x))) +
        FreeM.costUnder c allows (k x) := by
  have htick (w : ℕ∞) {γ : Type} (g : PUnit → PFunctor.FreeM (Ticked noCalls.toPFunctor ℕ∞) γ) :
      FreeM.costUnder c allows (tick w >>= g) = c (.inr w) + FreeM.costUnder c allows (g ()) :=
    FreeM.costUnder_liftBind_const ⟨_, hallows w⟩ (g ())
  induction n generalizing k with
  | zero => simp [iterT]
  | succ n ih =>
    simp only [iterT, bind_assoc]
    rw [ih]
    change _ + FreeM.costUnder _ _ (tick π.step >>= fun _ =>
      (tick (π.prim (a := .base ()) (b := .base ()) () x) >>= fun _ => pure x) >>= k) = _
    rw [htick, bind_assoc, htick, pure_bind, Nat.cast_succ, add_mul, one_mul]
    simp only [add_assoc]

/-! ## Ticks as visible steps -/

/-- Forget the amount of each tick, keeping the step: a tick becomes a call to the silent
interface `y`. -/
def forget (P : PFunctor.{0, 0}) (ω : Type) : PFunctor.Lens (Ticked P ω) (P + PFunctor.y) :=
  PFunctor.Lens.sumMap (PFunctor.Lens.id P)
    (PFunctor.Lens.toLinear (fun _ => PUnit.unit) fun _ => PUnit.unit)

/-- The evaluation of `loop` with each tick a visible step. -/
def tickedRun (π : Price words ℕ∞) (p : ℕ × List Bool) :
    PFunctor.FreeM (noCalls.toPFunctor + PFunctor.y) (List Bool) :=
  (loop.eval π (counterEnv p.1 p.2)).mapLens (forget noCalls.toPFunctor ℕ∞)

/-- With visible ticks, the loop makes `2 * n` calls on every branch. -/
theorem costUnder_tickedRun_loop (π : Price words ℕ∞) (n : ℕ) (x : List Bool) :
    FreeM.costUnder (fun _ => (1 : ℕ∞)) (allowsLeft fun _ _ => True) (tickedRun π (n, x)) =
      2 * n := by
  rw [tickedRun, FreeM.costUnder_mapLens, eval_loop,
    costUnder_iterT_loop_bind _ _ (fun _ => ⟨PUnit.unit, trivial, rfl⟩), FreeM.costUnder_pure]
  simp only [Function.comp_apply, add_zero]
  rw [one_add_one_eq_two, mul_comm]

/-- Zero sizes: every polynomial bound in the unconstrained class is a constant. -/
local instance zeroSize : unconstrained.{0, 0}.HasSize := ⟨fun _ _ => 0⟩

theorem size_eq_zero {A : Type} (a : unconstrained.{0, 0}.Str A) (x : A) :
    HasSize.size a x = 0 :=
  rfl

/-- The boundary of the unconstrained class, which carries no data. -/
abbrev nullBoundary : Boundary unconstrained.{0, 0} (noCalls.toPFunctor + PFunctor.y)
    (ℕ × List Bool) (List Bool) :=
  ⟨PUnit.unit, PUnit.unit, PUnit.unit, PUnit.unit⟩

/-- No polynomial run implements the loop with visible ticks, even at zero prices: its rounds are
bounded by a constant, and the loop takes `2 * n` of them. -/
theorem not_exists_polyRun_tickedRun_loop :
    ¬ ∃ run : PolyRun unconstrained.{0, 0} nullBoundary (allowsLeft fun _ _ => True) Set.univ,
      run.machine.Implements (tickedRun freePrice) := by
  rintro ⟨run, himpl⟩
  obtain ⟨c, d, hrounds⟩ := run.rounds_poly
  have hres := (himpl.resolvesInUnder_init_iff_costUnder_le _ _ (c + 1, [])).1
    (run.resolves (c + 1, []) trivial)
  rw [costUnder_tickedRun_loop] at hres
  have hle : run.rounds (c + 1, []) ≤ c := by
    have h := hrounds (c + 1, [])
    rwa [size_eq_zero, zero_add, one_pow, mul_one] at h
  have : ((2 * (c + 1) : ℕ) : ℕ∞) ≤ c := by
    push_cast
    exact hres.trans (by exact_mod_cast hle)
  norm_cast at this
  omega

/-! ## Zero sizes -/

/-- Zero sizes are polynomial along every map, in the components of a pair and for every payload.
-/
local instance zeroPolySize : unconstrained.{0, 0}.IsPolySize where
  size_hom _ := ⟨0, 0, fun _ => Nat.zero_le _⟩
  size_prod_le _ _ := ⟨0, 0, fun _ _ => Nat.zero_le _⟩
  size_sum_payload _ _ := ⟨0, 0, fun v => by cases v <;> exact Nat.zero_le _⟩
  size_option_payload _ := ⟨0, 0, fun v => by cases v <;> exact Nat.zero_le _⟩

/-- The representations of the unconstrained class, which carry no data. -/
abbrev nullRepr {B : Ground.{0}} : LeafRepr unconstrained.{0, 0} B :=
  ⟨fun _ => PUnit.unit, PUnit.unit, PUnit.unit⟩

/-- Zero sizes meet the counter law: the test for zero is admissible, and a constant size is
monotone. -/
theorem isNatRep_nullRepr {B : Ground.{0}} : IsNatRep (nullRepr (B := B)).nat :=
  ⟨trivial, fun _ _ _ => le_rfl⟩

/-- Every lens is admissible in the unconstrained class. -/
theorem isAdmissible_unconstrained {p q : PFunctor.{0, 0}} [DecidableEq q.A] {α β : Type}
    (bd : Boundary unconstrained.{0, 0} p α β) (posRep : unconstrained.{0, 0}.Str q.A)
    (idxRep : unconstrained.{0, 0}.Str q.Idx) (l : PFunctor.Lens p q) :
    l.IsAdmissible unconstrained.{0, 0} bd posRep idxRep :=
  ⟨trivial, trivial⟩

/-! ## Without a bound on the rounds, a loop of calls has no polynomial run -/

/-- One call, from words to words. -/
abbrev oneCall : Effect words := Effect.ofBase Unit (fun _ => ()) (fun _ => ())

/-- `iter n (λ s. query () s) x`. -/
def callLoop : Tm oneCall [.nat, .base ()] (.base ()) :=
  Tm.iter (Tm.var .zero) (Tm.lam (Tm.query () (Tm.var .zero))) (Tm.var (.succ .zero))

theorem callLoop_firstOrder : callLoop.FirstOrder := by
  unfold callLoop
  refine .iterLam trivial (.var _) ?_ (.var _)
  apply Tm.FirstOrder.query
  exact .var _

/-- The answer of a call, read from its argument and an answer index of `oneCall + y`: the answer
at a call, and the argument at the silent answer. -/
def answerOrArg : List Bool × (oneCall.toPFunctor + PFunctor.y).Idx → List Bool
  | (_, ⟨.inl _, d⟩) => d
  | (x, ⟨.inr _, _⟩) => x

/-- One call at the state. -/
def callStep (s : List Bool) : PFunctor.FreeM oneCall.toPFunctor (List Bool) :=
  pure s >>= fun v => PFunctor.FreeM.lift (P := oneCall.toPFunctor) ⟨(), v⟩

theorem den_callLoop (n : ℕ) (x : List Bool) :
    callLoop.den (counterEnv n x) =
      iterT (Runner.untimed oneCall) (Price.unit words) (c := .base ()) callStep x n >>= pure := by
  rw [bind_pure]
  rfl

/-- The denotation of the loop makes one call in each round, whatever the answers. -/
theorem costUnder_iterT_callStep (n : ℕ) (s : List Bool) :
    FreeM.costUnder (fun _ => (1 : ℕ∞)) (fun _ _ => True)
      (iterT (Runner.untimed oneCall) (Price.unit words) (c := .base ()) callStep s n) = n := by
  induction n generalizing s with
  | zero => exact FreeM.costUnder_pure _
  | succ n ih =>
    rw [iterT_succ']
    change FreeM.costUnder _ _ (FreeM.liftBind (P := oneCall.toPFunctor) ⟨(), s⟩ fun d =>
      iterT (Runner.untimed oneCall) (Price.unit words) (c := .base ()) callStep d n) = _
    rw [FreeM.costUnder_liftBind]
    simp only [ih, iSup_pos trivial, ciSup_const, Nat.cast_succ]
    exact add_comm _ _

/-- One call at the state, in the evaluation. -/
def tickedCallStep (s : List Bool) : PFunctor.FreeM (Ticked oneCall.toPFunctor ℕ∞) (List Bool) :=
  pure s >>= fun v => call (P := oneCall.toPFunctor) ⟨(), v⟩

theorem eval_callLoop (π : Price words ℕ∞) (n : ℕ) (x : List Bool) :
    callLoop.eval π (counterEnv n x) =
      iterT (Runner.timed oneCall ℕ∞) π (c := .base ()) tickedCallStep x n >>= pure := by
  rw [bind_pure]
  rfl

/-- The evaluation of the loop at zero prices and charges costs nothing over every answer. -/
theorem costUnder_eval_callLoop_freePrice (n : ℕ) (x : List Bool) :
    FreeM.costUnder (Sum.elim (fun _ => 0) id) (allowsLeft fun _ _ => True)
      (callLoop.eval freePrice (counterEnv n x)) = 0 := by
  have h (n : ℕ) (s : List Bool) : FreeM.costUnder (Sum.elim (fun _ => 0) id)
      (allowsLeft fun _ _ => True)
      (iterT (Runner.timed oneCall ℕ∞) freePrice (c := .base ()) tickedCallStep s n) = 0 := by
    induction n generalizing s with
    | zero => exact FreeM.costUnder_pure _
    | succ n ih =>
      rw [iterT_succ']
      change FreeM.costUnder _ _ (FreeM.liftBind (P := Ticked oneCall.toPFunctor ℕ∞) (Sum.inr 0)
        fun _ => FreeM.liftBind (P := Ticked oneCall.toPFunctor ℕ∞) (Sum.inl ⟨(), s⟩) fun d =>
          iterT (Runner.timed oneCall ℕ∞) freePrice (c := .base ()) tickedCallStep d n) = _
      rw [FreeM.costUnder_liftBind_const ⟨PUnit.unit, trivial⟩, FreeM.costUnder_liftBind]
      simp [ih]
  rw [eval_callLoop, bind_pure, h]

/-- Over the answers that `allows` admits, a program over `P + y` makes at least as many calls,
silent ones included, as its erasure makes calls of `P`. -/
theorem costUnder_liftM_eraseSilent_le {P : PFunctor.{0, 0}} {α : Type}
    (allows : (a : P.A) → P.B a → Prop) (x : PFunctor.FreeM (P + PFunctor.y) α) :
    FreeM.costUnder (fun _ => (1 : ℕ∞)) allows (x.liftM (Handler.eraseSilent P)) ≤
      FreeM.costUnder (fun _ => 1) (allowsLeft allows) x := by
  induction x using PFunctor.FreeM.rec with
  | pure a => exact le_rfl
  | liftBind a r ih =>
    rw [FreeM.costUnder_liftBind]
    cases a with
    | inl a =>
      change FreeM.costUnder _ _ (FreeM.liftBind a fun b => (r b).liftM (Handler.eraseSilent P)) ≤ _
      rw [FreeM.costUnder_liftBind]
      exact add_le_add le_rfl (iSup₂_le fun b hb => le_iSup₂_of_le (f := fun b
        (_ : allowsLeft allows (.inl a) b) => FreeM.costUnder (fun _ => (1 : ℕ∞))
          (allowsLeft allows) (r b)) b hb (ih b))
    | inr u =>
      change FreeM.costUnder _ _ ((r PUnit.unit).liftM (Handler.eraseSilent P)) ≤ _
      exact (ih PUnit.unit).trans (le_add_left (le_iSup₂_of_le (f := fun b
        (_ : allowsLeft allows (.inr u) b) => FreeM.costUnder (fun _ => (1 : ℕ∞))
          (allowsLeft allows) (r b)) PUnit.unit trivial le_rfl))

/-- The hypotheses of `Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` at
`C : StepClass.{0, 0}`, with `rounds C ρ.nat π` in place of `hrounds`, and its conclusion. -/
def CompileStatementWith
    (rounds : ∀ {B : Ground.{0}} (C : StepClass.{0, 0}) [C.HasSize], C.Str ℕ → Price B ℕ∞ → Prop) :
    Prop :=
  ∀ {B : Ground.{0}} {E : Effect B} (C : StepClass.{0, 0}) [P : C.HasProd] [C.HasSum]
    [C.HasOption] [C.HasSize] [C.IsPolySize] [C.IsDistributive] [DecidableEq E.toPFunctor.A]
    (ρ : LeafRepr C B) (interface : InterfaceBoundary C (E.toPFunctor + PFunctor.y)),
    StepClass.IsNatRep ρ.nat →
    (∀ {α β : Type} (a : C.Str α) (b : C.Str β) (value : β), C.Hom a b fun _ => value) →
    (∀ {α β : Type} (input : C.Str α) (out : C.Str β),
      (PFunctor.Lens.id (E.toPFunctor + PFunctor.y)).IsAdmissible C
        (⟨input, out, interface.pos, interface.idx⟩ :
          Boundary C (E.toPFunctor + PFunctor.y) α β) interface.pos interface.idx) →
    (∀ e : E.E, C.Hom (ρ.data (E.dom e)) interface.pos
      fun x => (Sum.inl ⟨e, x⟩ : (E.toPFunctor + PFunctor.y).A)) →
    (∀ e : E.E, ∃ answer : (E.dom e).den B.den × (E.toPFunctor + PFunctor.y).Idx →
        (E.cod e).den B.den,
      C.Hom (P.prod (ρ.data (E.dom e)) interface.idx) (ρ.data (E.cod e)) answer ∧
        ∀ x d, answer (x, ⟨Sum.inl ⟨e, x⟩, d⟩) = d) →
    ∀ (π : Price B ℕ∞) (q : E.toPFunctor.A → ℕ∞)
      (allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop),
    rounds C ρ.nat π →
    (∀ e : E.E, ∃ c : ℕ, ∀ (x : (E.dom e).den B.den) (d : (E.cod e).den B.den),
      allows ⟨e, x⟩ d → (ρ.leafMaxData (E.cod e) d : ℕ∞) ≤ q ⟨e, x⟩ + c) →
    ∀ {gIn gOut : B.G} (t : Tm E [.nat, .base gIn] (.base gOut)), t.FirstOrder →
    (∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ t.prims →
      C.Hom (ρ.data a) (ρ.data b) (B.apply p)) →
    (∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ t.prims →
      ∃ c : ℕ, ∀ x : a.den B.den, (ρ.leafMaxData b (B.apply p x) : ℕ∞) ≤ π.prim p x + c) →
    ∀ {bound : ℕ × B.den gIn → ℕ}, StepClass.IsPolyBounded (P.prod ρ.nat (ρ.ground gIn)) bound →
    (∀ p : ℕ × B.den gIn,
      FreeM.costUnder (Sum.elim q id) (allowsLeft allows) (t.eval π (counterEnv p.1 p.2)) ≤
        (bound p : ℕ∞)) →
    IsPolyRealizableWithSilentOn C
      (⟨P.prod ρ.nat (ρ.ground gIn), ρ.ground gOut, interface.pos, interface.idx⟩ :
        Boundary C (E.toPFunctor + PFunctor.y) (ℕ × B.den gIn) (B.den gOut))
      allows Set.univ fun p => t.den (counterEnv p.1 p.2)

/-- At `hrounds`, `CompileStatementWith` is `Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le`.
The example fails if the theorem's hypotheses or conclusion change, and then the statements in this
file need the same change. -/
example : CompileStatementWith fun _ _ nat π =>
    1 ≤ π.step ∨ ∀ n : ℕ, n ≤ StepClass.HasSize.size nat n := by
  intro B E C _ _ _ _ _ _ _ ρ interface hnat hconst htag hcall hanswer π q allows hrounds hcallOut
    gIn gOut t ht hprim hprimOut bound hpoly hcost
  exact Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le (C := C) (ρ := ρ)
    (interface := interface) (π := π) (q := q) (allows := allows) hnat hconst htag hcall hanswer
    hrounds hcallOut t ht hprim hprimOut hpoly hcost

/-- The hypotheses of `Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` without `hrounds`, at
`C : StepClass.{0, 0}`, with its conclusion. -/
def CompileWithoutRoundsStatement : Prop :=
  CompileStatementWith fun _ _ _ _ => True

/-- **Compilation without a bound on the rounds is false**, at the loop of calls with zero prices
and charges in the unconstrained class. -/
theorem not_compileWithoutRoundsStatement : ¬ CompileWithoutRoundsStatement := by
  intro h
  obtain ⟨ticked, ⟨run, himpl⟩, herase⟩ := h (E := oneCall) unconstrained.{0, 0} nullRepr
    ⟨PUnit.unit, PUnit.unit⟩ isNatRep_nullRepr (fun _ _ _ => trivial)
    (fun _ _ => isAdmissible_unconstrained _ _ _ _) (fun _ => trivial)
    (fun _ => ⟨answerOrArg, trivial, fun _ _ => rfl⟩) freePrice (fun _ => 0) (fun _ _ => True)
    trivial (fun _ => ⟨0, fun _ _ _ => show ((0 : ℕ) : ℕ∞) ≤ 0 + 0 by simp⟩) callLoop
    callLoop_firstOrder
    (fun _ _ => trivial)
    (fun p _ => Ground.BasePrim.elim
      (fun _ _ _ => ⟨0, fun _ => show ((0 : ℕ) : ℕ∞) ≤ 0 + 0 by simp⟩) p)
    (bound := fun _ => 0) (isPolyBounded_const _ 0)
    (fun p => (costUnder_eval_callLoop_freePrice p.1 p.2).le)
  obtain ⟨c, d, hrounds⟩ := run.rounds_poly
  have hres := (himpl.resolvesInUnder_init_iff_costUnder_le _ _ (c + 1, [])).1
    (run.resolves (c + 1, []) trivial)
  have hle : run.rounds (c + 1, []) ≤ c := by
    have h := hrounds (c + 1, [])
    rwa [size_eq_zero, zero_add, one_pow, mul_one] at h
  have hlow := costUnder_liftM_eraseSilent_le (fun _ _ => True) (ticked (c + 1, []))
  rw [herase] at hlow
  dsimp only at hlow
  rw [den_callLoop, bind_pure, costUnder_iterT_callStep] at hlow
  have : ((c + 1 : ℕ) : ℕ∞) ≤ c := hlow.trans (hres.trans (by exact_mod_cast hle))
  norm_cast at this
  omega

/-! ## Compilation with visible ticks is false without a bound on the rounds -/

/-- The answer to a call of `e`, read from an answer of the interface with silent steps: the
answer of a call of `e` itself, and nothing otherwise. -/
def answerOf {B : Ground.{0}} {E : Effect B} [DecidableEq E.E] (e : E.E) :
    (E.toPFunctor + PFunctor.y).Idx → Option ((E.cod e).den B.den)
  | ⟨.inl ⟨e', _⟩, answer⟩ => if h : e' = e then some (h ▸ answer) else none
  | ⟨.inr _, _⟩ => none

/-- Compilation with visible ticks: the hypotheses of
`Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` without `hrounds`, at `C : StepClass.{0, 0}`,
and an optional answer reader `answerOf`, conclude that a machine with a polynomial run implements
the evaluation with each tick a visible step. -/
def TickedCompileStatement : Prop :=
  ∀ {B : Ground.{0}} {E : Effect B} (C : StepClass.{0, 0}) [P : C.HasProd] [C.HasSum]
    [O : C.HasOption] [C.HasSize] [C.IsPolySize] [C.IsDistributive] [DecidableEq E.E]
    [DecidableEq E.toPFunctor.A]
    (ρ : LeafRepr C B) (interface : InterfaceBoundary C (E.toPFunctor + PFunctor.y)),
    StepClass.IsNatRep ρ.nat →
    (∀ {α β : Type} (a : C.Str α) (b : C.Str β) (value : β), C.Hom a b fun _ => value) →
    (∀ {α β : Type} (input : C.Str α) (out : C.Str β),
      (PFunctor.Lens.id (E.toPFunctor + PFunctor.y)).IsAdmissible C
        (⟨input, out, interface.pos, interface.idx⟩ :
          Boundary C (E.toPFunctor + PFunctor.y) α β) interface.pos interface.idx) →
    (∀ e : E.E, C.Hom (ρ.data (E.dom e)) interface.pos
      fun x => (Sum.inl ⟨e, x⟩ : (E.toPFunctor + PFunctor.y).A)) →
    (∀ e : E.E, ∃ answer : (E.dom e).den B.den × (E.toPFunctor + PFunctor.y).Idx →
        (E.cod e).den B.den,
      C.Hom (P.prod (ρ.data (E.dom e)) interface.idx) (ρ.data (E.cod e)) answer ∧
        ∀ x d, answer (x, ⟨Sum.inl ⟨e, x⟩, d⟩) = d) →
    (∀ e : E.E, C.Hom interface.idx (O.option (ρ.data (E.cod e))) (answerOf e)) →
    ∀ (π : Price B ℕ∞) (q : E.toPFunctor.A → ℕ∞)
      (allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop),
    (∀ e : E.E, ∃ c : ℕ, ∀ (x : (E.dom e).den B.den) (d : (E.cod e).den B.den),
      allows ⟨e, x⟩ d → (ρ.leafMaxData (E.cod e) d : ℕ∞) ≤ q ⟨e, x⟩ + c) →
    ∀ {gIn gOut : B.G} (t : Tm E [.nat, .base gIn] (.base gOut)), t.FirstOrder →
    (∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ t.prims →
      C.Hom (ρ.data a) (ρ.data b) (B.apply p)) →
    (∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ t.prims →
      ∃ c : ℕ, ∀ x : a.den B.den, (ρ.leafMaxData b (B.apply p x) : ℕ∞) ≤ π.prim p x + c) →
    ∀ {bound : ℕ × B.den gIn → ℕ}, StepClass.IsPolyBounded (P.prod ρ.nat (ρ.ground gIn)) bound →
    (∀ p : ℕ × B.den gIn,
      FreeM.costUnder (Sum.elim q id) (allowsLeft allows) (t.eval π (counterEnv p.1 p.2)) ≤
        (bound p : ℕ∞)) →
    ∃ run : PolyRun C ⟨P.prod ρ.nat (ρ.ground gIn), ρ.ground gOut, interface.pos,
        interface.idx⟩ (allowsLeft allows) Set.univ,
      run.machine.Implements fun p =>
        (t.eval π (counterEnv p.1 p.2)).mapLens (forget E.toPFunctor ℕ∞)

/-- The loop at zero prices costs nothing over every answer. -/
theorem costUnder_eval_loop_freePrice (q : noCalls.toPFunctor.A → ℕ∞)
    (allows : (x : noCalls.toPFunctor.A) → noCalls.toPFunctor.B x → Prop) (n : ℕ)
    (x : List Bool) :
    FreeM.costUnder (Sum.elim q id) (allowsLeft allows) (loop.eval freePrice (counterEnv n x)) =
      0 := by
  rw [eval_loop, costUnder_iterT_loop_bind _ _ (fun _ => trivial), FreeM.costUnder_pure]
  simp [freePrice]

/-- **Compilation with visible ticks is false** without a bound on the rounds, at the loop with
zero prices in the unconstrained class, which makes no calls. -/
theorem not_tickedCompileStatement : ¬ TickedCompileStatement := by
  intro h
  refine not_exists_polyRun_tickedRun_loop ?_
  exact h (E := noCalls) unconstrained.{0, 0} nullRepr ⟨PUnit.unit, PUnit.unit⟩
    isNatRep_nullRepr (fun _ _ _ => trivial) (fun _ _ => isAdmissible_unconstrained _ _ _ _)
    (fun e => e.elim) (fun e => e.elim) (fun e => e.elim) freePrice (fun _ => 0) (fun _ _ => True)
    (fun e => e.elim) loop loop_firstOrder (fun _ _ => trivial)
    (fun p _ => Ground.BasePrim.elim
      (fun _ _ _ => ⟨0, fun _ => show ((0 : ℕ) : ℕ∞) ≤ 0 + 0 by simp⟩) p) (bound := fun _ => 0)
    (isPolyBounded_const _ 0)
    (fun p => (costUnder_eval_loop_freePrice _ _ p.1 p.2).le)

end PolyFunTest.CostDCompile
