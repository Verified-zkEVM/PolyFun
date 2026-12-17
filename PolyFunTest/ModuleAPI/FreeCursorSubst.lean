/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Free.Cursor.Subst

/-!
# Cuts of a handled program through ordinary imports

The bodies of `PFunctor.OpSpec.pullbackCut` and `PFunctor.OpSpec.statePullbackCut` are public,
and the first examples evaluate them by `rfl`.

The last examples are the uses of a consumer whose programs live in `Type`: a handler that makes
one charged call for each charged operation of its source moves a cut of the handled program to
a cut of the source program, with and without a state, and keeps exact counts.
-/

universe uA uB w

namespace PolyFunTest.ModuleAPI.FreeCursorSubst

open PFunctor PFunctor.FreeM

/-! ## Public bodies -/

section Bodies

variable {P Q : PFunctor.{uA, uB}} {l : Type w} (Φ₀ Ψ Φ₁ : OpSpec Q l)
  (charged : Q.A → Prop) [DecidablePred charged]

example (handler : (a : P.A) → FreeM Q (P.B a)) (a : P.A) (post : P.B a → l) :
    OpSpec.pullbackCut handler Φ₀ Ψ Φ₁ charged a post =
      wpFoldCut Φ₀ Ψ Φ₁ charged 0 (handler a) post :=
  rfl

example {σ : Type uB} (handler : (a : P.A) → StateT σ (FreeM Q) (P.B a)) (a : P.A)
    (post : P.B a → σ → l) (s : σ) :
    OpSpec.statePullbackCut handler Φ₀ Ψ Φ₁ charged a post s =
      wpFoldCut Φ₀ Ψ Φ₁ charged 0 ((handler a).run s) fun z => post z.1 z.2 :=
  rfl

end Bodies

/-! ## Programs in `Type` -/

section Consumer

variable {P Q : PFunctor.{0, 0}} {l : Type} {α : Type} (Φ₀ Ψ Φ₁ : OpSpec Q l)
  (chargedP : P.A → Prop) [DecidablePred chargedP] (chargedQ : Q.A → Prop)
  [DecidablePred chargedQ]

example (handler : (a : P.A) → FreeM Q (P.B a))
    (hh : ∀ a, CallsExactly chargedQ (handler a) (if chargedP a then 1 else 0))
    (k : ℕ) (x : FreeM P α) (post : α → l) :
    wpFoldCut Φ₀ Ψ Φ₁ chargedQ k (x.liftM handler) post =
      wpFoldCut (Φ₀.pullback handler) (OpSpec.pullbackCut handler Φ₀ Ψ Φ₁ chargedQ)
        (Φ₁.pullback handler) chargedP k x post :=
  wpFoldCut_liftM handler Φ₀ Ψ Φ₁ chargedP chargedQ hh k x post

example {σ : Type} (handler : (a : P.A) → StateT σ (FreeM Q) (P.B a))
    (hh : ∀ a s, CallsExactly chargedQ ((handler a).run s) (if chargedP a then 1 else 0))
    (k : ℕ) (x : FreeM P α) (post : α → σ → l) (s : σ) :
    wpFoldCut Φ₀ Ψ Φ₁ chargedQ k ((x.liftM handler).run s) (fun z => post z.1 z.2) =
      wpFoldCut (Φ₀.statePullback handler) (OpSpec.statePullbackCut handler Φ₀ Ψ Φ₁ chargedQ)
        (Φ₁.statePullback handler) chargedP k x post s :=
  wpFoldCut_run_liftM handler Φ₀ Ψ Φ₁ chargedP chargedQ hh k x post s

example (handler : (a : P.A) → FreeM Q (P.B a))
    (hh : ∀ a, CallsExactly chargedQ (handler a) (if chargedP a then 1 else 0))
    {x : FreeM P α} {n : ℕ} (hx : CallsExactly chargedP x n) :
    CallsExactly chargedQ (x.liftM handler) n :=
  CallsExactly.liftM handler hh hx

end Consumer

end PolyFunTest.ModuleAPI.FreeCursorSubst
