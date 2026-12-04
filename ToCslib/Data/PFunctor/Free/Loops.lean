/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import Cslib.Foundations.Control.Monad.IsMonadHom.List
public import ToCslib.Data.PFunctor.Free.Basic
public import ToCslib.Control.Monad.HomTransport

/-!
# Interpretation commutes with loops

When a free program loops over a list, `PFunctor.FreeM.liftM_forIn` rewrites its interpretation
as a loop in the target monad. Each step interprets the original body with the same handler `s`.
This lets a proof reason about what the handler does in one iteration.

These laws use `PFunctor.FreeM.isMonadHom_liftM` for a lawful target monad. For lists they cover
`forIn`, the membership-aware `forIn'`, `forM`, `foldlM`, and `mapM`. For a general
container, `PFunctor.FreeM.liftM_forIn_of_pureForIn` requires `Std.Internal.PureForIn` for both
the free monad and the target monad.

## Main statements

* `PFunctor.FreeM.liftM_forIn`: interpreting a `forIn` loop over a list interprets each step.
* `PFunctor.FreeM.liftM_forIn_of_pureForIn`: the same law for a container whose loops traverse
  `ForIn.toList`.
-/

public section

universe u v w u₁ w₁ uA uB

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} {m : Type uB → Type v} [Monad m] [LawfulMonad m]
  (s : (a : P.A) → m (P.B a))

-- upstream candidate
/-- Interpreting a `forIn'` loop over a list with the handler `s` runs the same loop in `m`, with
each step interpreted by `s`. -/
theorem liftM_forIn' {α : Type u₁} {β : Type uB} (l : List α) (init : β)
    (f : (a : α) → a ∈ l → β → P.FreeM (ForInStep β)) :
    FreeM.liftM s (forIn' l init f) = forIn' l init fun a h b => FreeM.liftM s (f a h b) :=
  (isMonadHom_liftM s).map_listForIn' l init f

-- upstream candidate
/-- Interpreting a `forIn` loop over a list with the handler `s` runs the same loop in `m`, with
each step interpreted by `s`. -/
theorem liftM_forIn {α : Type u₁} {β : Type uB} (l : List α) (init : β)
    (f : α → β → P.FreeM (ForInStep β)) :
    FreeM.liftM s (forIn l init f) = forIn l init fun a b => FreeM.liftM s (f a b) :=
  (isMonadHom_liftM s).map_listForIn l init f

/-- Interpreting `List.forM` with the handler `s` interprets each call of the body. -/
theorem liftM_forM {α : Type u₁} (l : List α) (f : α → P.FreeM PUnit) :
    FreeM.liftM s (l.forM f) = l.forM fun a => FreeM.liftM s (f a) :=
  (isMonadHom_liftM s).map_listForM l f

/-- Interpreting `List.foldlM` with the handler `s` interprets each step of the fold. -/
theorem liftM_foldlM {σ : Type uB} {α : Type u₁} (f : σ → α → P.FreeM σ) (init : σ)
    (l : List α) :
    FreeM.liftM s (l.foldlM f init) = l.foldlM (fun acc a => FreeM.liftM s (f acc a)) init :=
  (isMonadHom_liftM s).map_listFoldlM f init l

/-- Interpreting `List.mapM` with the handler `s` interprets each call of the function. -/
theorem liftM_mapM {α : Type u₁} {β : Type uB} (f : α → P.FreeM β) (l : List α) :
    FreeM.liftM s (l.mapM f) = l.mapM fun a => FreeM.liftM s (f a) :=
  (isMonadHom_liftM s).map_listMapM f l

-- upstream candidate
/-- Interpreting a `forIn` loop over a container with the handler `s` runs the same loop in `m`,
with each step interpreted by `s`. The loops of the container in both monads must traverse
`ForIn.toList` (`Std.Internal.PureForIn`). -/
theorem liftM_forIn_of_pureForIn {ρ : Type w₁} {α : Type u₁} {β : Type uB}
    [ForIn (P.FreeM) ρ α] [ForIn m ρ α] [ForIn Id ρ α]
    [Std.Internal.PureForIn (P.FreeM) ρ α] [Std.Internal.PureForIn m ρ α]
    (xs : ρ) (init : β) (f : α → β → P.FreeM (ForInStep β)) :
    FreeM.liftM s (forIn xs init f) = forIn xs init fun a b => FreeM.liftM s (f a b) :=
  (isMonadHom_liftM s).map_forIn_of_pureForIn xs init f

end PFunctor.FreeM
