/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Supply.Sample

/-!
# Sampling a supply first through ordinary imports

The bodies of `PFunctor.OpSpec.Commutative`, `PFunctor.OpSpec.Affine`, `PFunctor.Supply.sample`,
`PFunctor.Supply.runOr` and `PFunctor.Supply.forkAt` are public, and so is the body of
`PFunctor.Supply.cons` from `PolyFun.PFunctor.Supply`, which `sample` unfolds to. The first
examples evaluate them by `rfl`.

The last examples are the uses of a consumer whose programs live in `Type`, over countable
answers and probability measures: sampling a supply first and running against it gives the
output measure of the program, and the square of the mass of a set is at most the mass of the
fork against a cut supply on pairs in that set.
-/

universe uA uB v w

namespace PolyFunTest.ModuleAPI.SupplySample

open PFunctor MeasureTheory
open scoped ENNReal

/-! ## Public bodies -/

section Bodies

variable {P : PFunctor.{uA, uB}} {l : Type w} {α : Type v}

example (Φ : OpSpec P l) :
    Φ.Commutative ↔ ∀ (a b : P.A) (k : P.B a → P.B b → l),
      (Φ a fun u => Φ b fun v => k u v) = Φ b fun v => Φ a fun u => k u v :=
  Iff.rfl

example (Φ : OpSpec P l) : Φ.Affine ↔ ∀ (a : P.A) (t : l), (Φ a fun _ => t) = t :=
  Iff.rfl

variable [DecidableEq P.A]

example (s : Supply P) (a : P.A) (u : P.B a) :
    s.cons a u = Function.update s a (u :: s a) :=
  rfl

example (a : P.A) (positions : List P.A) :
    Supply.sample (a :: positions) =
      FreeM.liftBind a fun u => FreeM.map (fun s => s.cons a u) (Supply.sample positions) :=
  rfl

example (a : P.A) (next : P.B a → FreeM P α) (s : Supply P) (u : P.B a) (us : List (P.B a))
    (hs : s a = u :: us) :
    Supply.runOr (FreeM.liftBind a next) s = Supply.runOr (next u) (s.update a us) := by
  simp only [Supply.runOr, hs]

example (positions : List P.A) (x : FreeM P α) (i : P.A) (n : ℕ) :
    Supply.forkAt positions x i n =
      (Supply.sample positions).bind fun s => (FreeM.map Prod.fst (Supply.runOr x s)).bind
        fun a => FreeM.liftBind i fun u =>
          (FreeM.map Prod.fst (Supply.runOr x ((s.takeAt i n).addValues [u]))).bind fun b =>
            FreeM.pure (a, b) :=
  rfl

end Bodies

/-! ## Countable answers in `Type` -/

section Consumer

variable {P : PFunctor.{0, 0}} [DecidableEq P.A] [∀ a, MeasurableSpace (P.B a)]
  [∀ a, Countable (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]
  (ν : (a : P.A) → Measure (P.B a)) [∀ a, IsProbabilityMeasure (ν a)]
  {α : Type} [MeasurableSpace α]

example (positions : List P.A) (x : FreeM P α) :
    FreeM.measureFold ν ((Supply.sample positions).bind fun s =>
        FreeM.map Prod.fst (Supply.runOr x s)) =
      FreeM.measureFold ν x :=
  Supply.measureFold_sample_bind_runOr ν positions x

example (positions : List P.A) (x : FreeM P α) (i : P.A) (n : ℕ) {S : Set α}
    (hS : MeasurableSet S) :
    FreeM.measureFold ν x S ^ 2 ≤
      FreeM.measureFold ν (Supply.forkAt positions x i n) (S ×ˢ S) :=
  Supply.sq_measureFold_le_measureFold_forkAt ν positions x i n hS

end Consumer

end PolyFunTest.ModuleAPI.SupplySample
