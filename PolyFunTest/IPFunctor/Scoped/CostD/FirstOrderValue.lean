/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters, Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.CompileBridge
public import PolyFunTest.Realizability.PolyRunClosure

/-!
# First-order values of D and the bridge from the evaluator to the denotation

Words with reversal as the one primitive, and one call from words to words. The fixtures `words`,
`oneCall`, `ctx` and `sizesRepr` are shared with the leaf bound's test,
`PolyFunTest/IPFunctor/Scoped/CostD/LeafBound.lean`. The tests compute:

* the first-order fragment on a pair of a word and an injected counter, whose injection needs its
  other summand first order (`Tm.FirstOrder.inl`);
* a postcondition on the results of a call, proved on the denotation and read on the evaluator
  (`Tm.wpFold_demonicUnder_eval_iff`);
* a budget on a tick and a call, met at `3` and exceeded at `2`
  (`isChargeBoundUnder_tick_bind_iff`, `isChargeBoundUnder_call_bind_iff`).

They fail if the injection stops needing its other summand first order, or if a postcondition or
a budget no longer transfers between the readings.
-/

public section

namespace PolyFunTest.CostDFirstOrder

open IPFunctor IPFunctor.CostD IPFunctor.ScopedSignature PFunctor PFunctor.StepClass
open PFunctor.PolyRunClosureTest (polySize)

/-- Words, with reversal as the one primitive. -/
abbrev words : Ground.{0} :=
  Ground.ofBase Unit (fun _ => List Bool) (fun _ _ => Unit) fun _ x => x.reverse

/-- One call, from words to words. -/
abbrev oneCall : Effect words := Effect.ofBase Unit (fun _ => ()) (fun _ => ())

/-- The context of a counter and a word. -/
abbrev ctx : List (Ty words.G) := [.nat, .base ()]

theorem ctx_firstOrder : Ty.FirstOrderCtx ctx := ⟨trivial, trivial, trivial⟩

/-- The type of a word paired with a counter or nothing. -/
abbrev pairTy : Ty words.G := .prod (.base ()) (.sum .nat .unit)

/-- `(x, inl n)`. -/
def pairTerm : Tm oneCall ctx pairTy :=
  Tm.pair (Tm.var (.succ .zero)) (Tm.inl (Tm.var .zero))

/-- `query () (reverse x)`. -/
def queryTerm : Tm oneCall ctx (.base ()) :=
  Tm.query () (Tm.prim (a := .base ()) () (Tm.var (.succ .zero)))

/-! ## The first-order fragment -/

theorem pairTerm_firstOrder : pairTerm.FirstOrder :=
  .pair (.var _) (.inl trivial (.var _))

/-! ## Representations by sizes -/

/-- Words by their length, counters by themselves, and the unit by `0`. -/
@[expose] def sizesRepr : LeafRepr polySize words := ⟨fun _ => List.length, id, fun _ => 0⟩

/-! ## First-order results of the two readings -/

/-- Only the empty word is an allowed answer. -/
def onlyEmpty : (x : oneCall.toPFunctor.A) → oneCall.toPFunctor.B x → Prop := fun _ d => d = []

/-- The call returns the empty word on every allowed answer, over the denotation and so over the
evaluator. -/
example (π : Price words ℕ) :
    FreeM.wpFold (OpSpec.demonicUnder (allowsLeft onlyEmpty))
      (queryTerm.eval π (toEnv ctx (3, [true], ()))) fun v =>
        toFO (B := words) (.base ()) trivial v = [] := by
  refine (Tm.wpFold_demonicUnder_eval_iff π onlyEmpty queryTerm trivial (3, [true], ())
    fun v : FOVal words (.base ()) => v = []).2 ?_
  exact fun _ hd => hd

/-! ## Budgets on ticks and calls -/

/-- A tick of amount `2` and a call of charge `1` within a budget of `3`. -/
example : FreeM.IsChargeBoundUnder
    (tick 2 >>= fun _ => call (P := oneCall.toPFunctor) ⟨(), [true]⟩ >>= fun d => FreeM.pure d)
    (Sum.elim (fun _ => 1) id) (allowsLeft onlyEmpty) (3 : ℕ) 0 := by
  refine (isChargeBoundUnder_tick_bind_iff 2 _).2 ⟨by decide, ?_⟩
  exact (isChargeBoundUnder_call_bind_iff _ _).2 ⟨by decide, fun _ _ => le_rfl⟩

/-- The same tick and call exceed a budget of `2`. -/
example : ¬ FreeM.IsChargeBoundUnder
    (tick 2 >>= fun _ => call (P := oneCall.toPFunctor) ⟨(), [true]⟩ >>= fun d => FreeM.pure d)
    (Sum.elim (fun _ => 1) id) (allowsLeft onlyEmpty) (2 : ℕ) 0 := fun h =>
  absurd ((isChargeBoundUnder_call_bind_iff _ _).1 ((isChargeBoundUnder_tick_bind_iff 2 _).1 h).2).1
    (by decide)

end PolyFunTest.CostDFirstOrder
