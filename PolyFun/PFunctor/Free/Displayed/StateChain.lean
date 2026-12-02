/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.Free.Displayed.Append
public import PolyFun.PFunctor.Free.Replicate

/-!
# State-indexed dependent chains over `FreeM`

A state chain runs `n` free programs in sequence, where each stage carries a state and the
program of the next stage depends on the state that the previous stage produced. At stage `i`
with state `state : Stage i`, `PFunctor.FreeM.stateChain` runs the tree `s i state` and moves to
the state `advance i state path` of stage `i + 1`, where `path` is the path the tree took.
`Interaction.TypeTree.stateChain`, in `PolyFun/Interaction/Basic/StateChain.lean`, specializes it
to `TypeTree`.

Like `PFunctor.FreeM.replicate` (in `PolyFun/PFunctor/Free/Replicate.lean`), a state chain is an
iterated `PFunctor.FreeM.append` and interprets no operation. This file also decorates a state
chain from a decoration of each stage.

## Main definitions

* `PFunctor.FreeM.stateChain`: the program of `n` stages from stage `i` and state `state`.
* `PFunctor.FreeM.Path.StateChainFamily`: a family on stages and states, read at the end of a path
  through the chain.
* `PFunctor.FreeM.Displayed.Decoration.stateChain`,
  `PFunctor.FreeM.Displayed.Decoration.Over.stateChain`: the decoration and the dependent
  decoration of a chain, built from those of each stage.

## Main statements

* `PFunctor.FreeM.Displayed.Decoration.map_stateChain`,
  `PFunctor.FreeM.Displayed.Decoration.Over.map_stateChain`: mapping node values commutes with
  building the decoration of a chain.
-/

@[expose] public section

universe u v w w₂ w₃ w₄

namespace PFunctor
namespace FreeM

variable {P : PFunctor.{u, v}} {α : Type w}

/-- `n`-stage dependent composition: at stage `i` with state `state : Stage i`,
run `s i state`, then advance the state via `advance i state path` and continue. -/
def stateChain (a : α) (Stage : Nat → Type w)
    (s : (i : Nat) → Stage i → FreeM P α)
    (advance : (i : Nat) → (state : Stage i) → Path (s i state) → Stage (i + 1)) :
    (n : Nat) → (i : Nat) → Stage i → FreeM P α
  | 0, _, _ => FreeM.pure a
  | n + 1, i, state =>
      (s i state).append
        (fun path => stateChain a Stage s advance n (i + 1) (advance i state path))

@[simp, grind =, freeM_unfold]
theorem stateChain_zero (a : α) (Stage : Nat → Type w)
    (s : (i : Nat) → Stage i → FreeM P α)
    (advance : (i : Nat) → (state : Stage i) → Path (s i state) → Stage (i + 1))
    (i : Nat) (state : Stage i) :
    FreeM.stateChain a Stage s advance 0 i state = FreeM.pure a := rfl

@[simp, freeM_unfold]
theorem stateChain_succ (a : α) (Stage : Nat → Type w)
    (s : (i : Nat) → Stage i → FreeM P α)
    (advance : (i : Nat) → (state : Stage i) → Path (s i state) → Stage (i + 1))
    (n : Nat) (i : Nat) (state : Stage i) :
    FreeM.stateChain a Stage s advance (n + 1) i state =
      (s i state).append
        (fun path => FreeM.stateChain a Stage s advance n (i + 1) (advance i state path)) :=
  rfl

namespace Path

/--
Read a family on stages and states at the end of a path through the chain: for a path through
`n` stages from stage `i`, the type is the one `Family` gives at the stage and state that the
path reaches.
-/
def StateChainFamily {a : α} {Stage : Nat → Type w}
    {s : (i : Nat) → Stage i → FreeM P α}
    {advance : (i : Nat) → (state : Stage i) → Path (s i state) → Stage (i + 1)}
    (Family : (i : Nat) → Stage i → Type w₂) :
    (n : Nat) → (i : Nat) → (state : Stage i) →
    Path (FreeM.stateChain a Stage s advance n i state) → Type w₂
  | 0, i, state, _ => Family i state
  | n + 1, i, state, path =>
      Path.LiftAppend (s i state)
        (fun path₁ => FreeM.stateChain a Stage s advance n (i + 1) (advance i state path₁))
        (fun path₁ pathRest =>
          StateChainFamily Family n (i + 1) (advance i state path₁) pathRest)
        path

@[simp]
theorem stateChainFamily_zero {a : α} {Stage : Nat → Type w}
    {s : (i : Nat) → Stage i → FreeM P α}
    {advance : (i : Nat) → (state : Stage i) → Path (s i state) → Stage (i + 1)}
    (Family : (i : Nat) → Stage i → Type w₂) (i : Nat) (state : Stage i)
    (path : Path (FreeM.stateChain a Stage s advance 0 i state)) :
    StateChainFamily (advance := advance) Family 0 i state path = Family i state := rfl

/- Lean 4.33 compares assigned metavariable types at implicit transparency;
the path-family lemma below rewrites along a `stateChain` layer there.
`implicit_reducible` (unlike `reducible`) stays invisible to simp
validation and instance search. -/
attribute [local implicit_reducible] FreeM.stateChain in
/-- A constant family is unaffected by `StateChainFamily`. -/
theorem stateChainFamily_const {a : α} {Stage : Nat → Type w}
    {s : (i : Nat) → Stage i → FreeM P α}
    {advance : (i : Nat) → (state : Stage i) → Path (s i state) → Stage (i + 1)}
    (β : Type w₂) :
    (n : Nat) → (i : Nat) → (state : Stage i) →
    (path : Path (FreeM.stateChain a Stage s advance n i state)) →
    StateChainFamily (advance := advance) (fun _ _ => β) n i state path = β
  | 0, _, _, _ => rfl
  | n + 1, i, state, path => by
      simp only [StateChainFamily]
      rw [Path.liftAppend_congr (s i state) _ _ _
        (fun path₁ pathRest =>
          stateChainFamily_const β n (i + 1) (advance i state path₁) pathRest)]
      exact Path.liftAppend_const β (s i state) _ path

end Path

namespace Displayed
namespace Decoration

/-- Per-node decoration along a state chain: at stage `i` with state `state`,
use the per-stage decoration `deco i state`. -/
def stateChain {Γ : P.A → Type w₂}
    {a : α} {Stage : Nat → Type w}
    {s : (i : Nat) → Stage i → FreeM P α}
    {advance : (i : Nat) → (state : Stage i) → Path (s i state) → Stage (i + 1)}
    (deco : (i : Nat) → (state : Stage i) → Decoration Γ (s i state)) :
    (n : Nat) → (i : Nat) → (state : Stage i) →
    Decoration Γ (FreeM.stateChain a Stage s advance n i state)
  | 0, _, _ => ⟨⟩
  | n + 1, i, state =>
      Decoration.append (deco i state)
        (fun path => Decoration.stateChain deco n (i + 1) (advance i state path))

@[simp, freeM_unfold]
theorem stateChain_zero {Γ : P.A → Type w₂}
    {a : α} {Stage : Nat → Type w}
    {s : (i : Nat) → Stage i → FreeM P α}
    {advance : (i : Nat) → (state : Stage i) → Path (s i state) → Stage (i + 1)}
    (deco : (i : Nat) → (state : Stage i) → Decoration Γ (s i state))
    (i : Nat) (state : Stage i) :
    Decoration.stateChain (a := a) (advance := advance) deco 0 i state =
      (⟨⟩ : Decoration Γ (FreeM.stateChain a Stage s advance 0 i state)) :=
  rfl

@[simp, freeM_unfold]
theorem stateChain_succ {Γ : P.A → Type w₂}
    {a : α} {Stage : Nat → Type w}
    {s : (i : Nat) → Stage i → FreeM P α}
    {advance : (i : Nat) → (state : Stage i) → Path (s i state) → Stage (i + 1)}
    (deco : (i : Nat) → (state : Stage i) → Decoration Γ (s i state))
    (n : Nat) (i : Nat) (state : Stage i) :
    Decoration.stateChain (a := a) (advance := advance) deco (n + 1) i state =
      Decoration.append (deco i state)
        (fun path =>
          Decoration.stateChain (a := a) deco n (i + 1) (advance i state path)) :=
  rfl

namespace Over

/-- Dependent decoration layer along a state chain, fibered over a base
`Decoration.stateChain`. -/
def stateChain {Γ : P.A → Type w₂} {F : (a : P.A) → Γ a → Type w₃}
    {a : α} {Stage : Nat → Type w}
    {s : (i : Nat) → Stage i → FreeM P α}
    {advance : (i : Nat) → (state : Stage i) → Path (s i state) → Stage (i + 1)}
    {deco : (i : Nat) → (state : Stage i) → Decoration Γ (s i state)}
    (rDeco : (i : Nat) → (state : Stage i) →
      Decoration.Over Γ F (s i state) (deco i state)) :
    (n : Nat) → (i : Nat) → (state : Stage i) →
    Decoration.Over Γ F
      (FreeM.stateChain a Stage s advance n i state)
      (Decoration.stateChain deco n i state)
  | 0, _, _ => ⟨⟩
  | n + 1, i, state =>
      Decoration.Over.append (rDeco i state)
        (fun path => Over.stateChain rDeco n (i + 1) (advance i state path))

@[simp, freeM_unfold]
theorem stateChain_zero {Γ : P.A → Type w₂} {F : (a : P.A) → Γ a → Type w₃}
    {a : α} {Stage : Nat → Type w}
    {s : (i : Nat) → Stage i → FreeM P α}
    {advance : (i : Nat) → (state : Stage i) → Path (s i state) → Stage (i + 1)}
    {deco : (i : Nat) → (state : Stage i) → Decoration Γ (s i state)}
    (rDeco : (i : Nat) → (state : Stage i) →
      Decoration.Over Γ F (s i state) (deco i state))
    (i : Nat) (state : Stage i) :
    Decoration.Over.stateChain (a := a) (advance := advance) rDeco 0 i state =
      (⟨⟩ : Decoration.Over Γ F
        (FreeM.stateChain a Stage s advance 0 i state)
        (Decoration.stateChain deco 0 i state)) :=
  rfl

@[simp, freeM_unfold]
theorem stateChain_succ {Γ : P.A → Type w₂} {F : (a : P.A) → Γ a → Type w₃}
    {a : α} {Stage : Nat → Type w}
    {s : (i : Nat) → Stage i → FreeM P α}
    {advance : (i : Nat) → (state : Stage i) → Path (s i state) → Stage (i + 1)}
    {deco : (i : Nat) → (state : Stage i) → Decoration Γ (s i state)}
    (rDeco : (i : Nat) → (state : Stage i) →
      Decoration.Over Γ F (s i state) (deco i state))
    (n : Nat) (i : Nat) (state : Stage i) :
    Decoration.Over.stateChain (a := a) (advance := advance) rDeco (n + 1) i state =
      Decoration.Over.append (rDeco i state)
        (fun path =>
          Decoration.Over.stateChain (a := a) rDeco n (i + 1) (advance i state path)) :=
  rfl

/-- `Decoration.Over.map` commutes with `Over.stateChain`. -/
theorem map_stateChain {Γ : P.A → Type w₂}
    {F : (a : P.A) → Γ a → Type w₃} {G : (a : P.A) → Γ a → Type w₄}
    (η : ∀ a γ, F a γ → G a γ)
    {a : α} {Stage : Nat → Type w}
    {s : (i : Nat) → Stage i → FreeM P α}
    {advance : (i : Nat) → (state : Stage i) → Path (s i state) → Stage (i + 1)}
    {deco : (i : Nat) → (state : Stage i) → Decoration Γ (s i state)}
    (rDeco : (i : Nat) → (state : Stage i) →
      Decoration.Over Γ F (s i state) (deco i state)) :
    (n : Nat) → (i : Nat) → (state : Stage i) →
    Decoration.Over.map η
        (FreeM.stateChain a Stage s advance n i state)
        (Decoration.stateChain deco n i state)
        (Decoration.Over.stateChain rDeco n i state) =
      Decoration.Over.stateChain
        (fun j t => Decoration.Over.map η (s j t) (deco j t) (rDeco j t)) n i state
  | 0, _, _ => rfl
  | n + 1, i, state => by
      change Decoration.Over.map η ((s i state).append _) _
          (Decoration.Over.append (rDeco i state) _) = _
      rw [Decoration.Over.map_append η (s i state) _
            (deco i state) _ (rDeco i state) _]
      congr 1; funext path
      exact map_stateChain η rDeco n (i + 1) (advance i state path)

end Over

/-- `Decoration.map` commutes with `Decoration.stateChain`. -/
theorem map_stateChain {Γ : P.A → Type w₂} {Δ : P.A → Type w₃}
    (f : ∀ a, Γ a → Δ a)
    {a : α} {Stage : Nat → Type w}
    {s : (i : Nat) → Stage i → FreeM P α}
    {advance : (i : Nat) → (state : Stage i) → Path (s i state) → Stage (i + 1)}
    (deco : (i : Nat) → (state : Stage i) → Decoration Γ (s i state)) :
    (n : Nat) → (i : Nat) → (state : Stage i) →
    Decoration.map f
        (FreeM.stateChain a Stage s advance n i state)
        (Decoration.stateChain deco n i state) =
      Decoration.stateChain
        (fun j t => Decoration.map f (s j t) (deco j t)) n i state
  | 0, _, _ => rfl
  | n + 1, i, state => by
      change Decoration.map f ((s i state).append _)
          (Decoration.append (deco i state) _) = _
      rw [Decoration.map_append f (s i state) _ (deco i state) _]
      congr 1; funext path
      exact map_stateChain f deco n (i + 1) (advance i state path)

end Decoration
end Displayed
end FreeM
end PFunctor
