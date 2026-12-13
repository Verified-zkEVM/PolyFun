/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Free.Measure.Fork

/-!
# Forks at a stopping rule through ordinary imports

The bodies of `PFunctor.FreeM.forkUntil`, `PFunctor.FreeM.forkBy` and
`PFunctor.FreeM.Path.HeadNe` are public. The first examples evaluate them by `rfl`, and fail if a
body is hidden.

The last examples use the statements of the measure module in the monadic spelling of a consumer
whose programs and results live in `Type`.
-/

universe uA uB v

namespace PolyFunTest.ModuleAPI.FreeFork

open PFunctor PFunctor.FreeM MeasureTheory
open scoped ENNReal

/-! ## Public bodies -/

section Bodies

variable {P : PFunctor.{uA, uB}} {α : Type v}

example (a : P.A) (next : P.B a → FreeM P α) :
    forkUntil (FreeM.liftBind a next) (fun _ => true) =
      (withPath (FreeM.liftBind a next)).bind fun first =>
        FreeM.map (fun second =>
            (⟨Cursor.root (FreeM.liftBind a next), first, second⟩ :
              Path.Forked (FreeM.liftBind a next)))
          (withPath (FreeM.liftBind a next)) :=
  rfl

example (x : α) (stop : Unit → Cursor (FreeM.pure x : FreeM P α) → Bool) :
    forkBy (FreeM.pure x : FreeM P α) (fun _ => (none : Option Unit)) stop = FreeM.pure none :=
  rfl

example (a : P.A) (next : P.B a → FreeM P α) (first second : Path (FreeM.liftBind a next)) :
    Path.HeadNe (FreeM.liftBind a next) first second ↔ first.1 ≠ second.1 :=
  Iff.rfl

example (x : α) (first second : Path (FreeM.pure x : FreeM P α)) :
    ¬ Path.HeadNe (FreeM.pure x) first second :=
  id

end Bodies

/-! ## Monadic spelling -/

section Monadic

variable {P : PFunctor.{0, 0}} {α : Type} [∀ a, MeasurableSpace (P.B a)]
  (ν : (a : P.A) → Measure (P.B a))

example (program : FreeM P α) (stop : Cursor program → Bool) :
    forkUntil program stop = (do
      let cursor ← takeUntil program stop
      let first ← withPath cursor.residual
      (fun second => (⟨cursor, first, second⟩ : Path.Forked program)) <$>
        withPath cursor.residual) :=
  rfl

example [∀ a, IsSubprobabilityMeasure (ν a)] (program : FreeM P α)
    (stop : Cursor program → Bool) (S : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) program S ^ 2 ≤
      wpFold (OpSpec.lintegral ν) (forkUntil program stop) fun forked =>
        S (output program forked.fst) * S (output program forked.snd) :=
  sq_wpFold_lintegral_le_forkUntil ν program stop S

end Monadic

end PolyFunTest.ModuleAPI.FreeFork
