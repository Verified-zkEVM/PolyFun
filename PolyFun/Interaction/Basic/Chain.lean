/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Basic.StateChain

/-!
# Finite final-sequence approximants (`TypeTree.Chain`)

A `Chain n` is an `n`-round protocol in which each round is a `TypeTree` and the protocol of the
next round may depend on the path of the current one. Formally, `Chain n` is the `n`-th finite
approximant obtained by iterating the polynomial `TypeTree.stepPoly` on the terminal object:

```
Chain n ≃ (TypeTree.stepPoly.Obj)^[n] PUnit.
```

Each successor level carries the current `TypeTree` and a continuation, indexed by its paths, to
the next level. `Chain` is therefore a presentation of the finite final sequence of
`TypeTree.stepPoly` that works well with sigma types. It is not a separate protocol language.

`Chain.toTypeTree` converts a chain to a single `TypeTree` by iterating the multiplication of
`TypeTree.substMonoid`, whose position map reduces definitionally to `PFunctor.FreeM.append`.
State machines give chains as finite coalgebra unfolds. `Chain.ofStateChain` unfolds a
stage-indexed state family, and `Chain.ofStateMachine` specializes it to one state type.

## Main definitions

* `Interaction.TypeTree.Chain`: the finite final-sequence approximant of `TypeTree.stepPoly`.
* `Interaction.TypeTree.Chain.toTypeTree`: flatten a chain through the substitution monoid.
* `Interaction.TypeTree.Chain.replicate`: the same tree in every round, which flattens to
  `TypeTree.replicate`.
* `Interaction.TypeTree.Chain.ofStateChain`: the finite unfold of a stage-indexed coalgebra.
* `Interaction.TypeTree.Chain.ofStateMachine`: the unfold for one state type.
* `Interaction.TypeTree.Chain.outputFamily`, `Interaction.TypeTree.Chain.strategyComp`: the output
  family and the composition of strategies along every round.

## Main statements

* `Interaction.TypeTree.Chain.toTypeTree_replicate`: `Chain.replicate` flattens to
  `TypeTree.replicate`.
* `Interaction.TypeTree.Chain.toTypeTree_ofStateChain`,
  `Interaction.TypeTree.Chain.toTypeTree_ofStateMachine`: the unfolds flatten to
  `TypeTree.stateChain`.

## Implementation notes

The library has three composition mechanisms for repeated rounds:

| Mechanism | State? | Path-dependent? | Use when |
|---|---|---|---|
| `TypeTree.replicate` | No | No | Uniform rounds (same tree, independent) |
| `TypeTree.stateChain` | Yes (`Stage i`) | Yes | State machine with explicit state type |
| `TypeTree.Chain` | No (in the continuation) | Yes | Continuation style, no external state |

These are three views of the same polynomial iteration. `Chain` is the finite approximant with
the state erased, `stateChain` is its coalgebra unfold indexed by the round number and already
flattened to a `TypeTree`, and `replicate` is the case of a constant coalgebra.

The `GrowingMessages` section of `PolyFunTest/Interaction/Basic/ChainExamples.lean` builds a
protocol whose message type grows at each step (`Fin 1`, `Fin 2`, …) without mentioning any
state type.
-/

public section

universe u

namespace Interaction
namespace TypeTree

/-- The `n`-th finite final-sequence approximant of `TypeTree.stepPoly`, starting
from the terminal object `PUnit`.

At a successor level this reduces definitionally to a current `TypeTree` paired
with one remaining chain for each of its paths. `succEquiv` identifies
that presentation with `TypeTree.stepPoly.Obj (Chain n)`. -/
@[expose]
def Chain : Nat → Type (u + 1)
  | 0 => PUnit
  | n + 1 => (spec : TypeTree) × (Path spec → Chain n)

namespace Chain

/-- Canonical equivalence between the sigma-friendly successor presentation
and the extension of `TypeTree.stepPoly` applied to the preceding approximant. -/
def succEquiv (n : Nat) :
    Chain (Nat.succ n) ≃ TypeTree.stepPoly.Obj (Chain n) where
  toFun c := ⟨c.1, c.2⟩
  invFun c := ⟨c.1, c.2⟩
  left_inv c := by cases c; rfl
  right_inv c := by cases c; rfl

/-- Flatten a finite approximant into a concrete `TypeTree` by iterating the
multiplication of `TypeTree.substMonoid`. This multiplication is definitionally
dependent `PFunctor.FreeM.append`. -/
@[expose]
def toTypeTree : (n : Nat) → Chain n → TypeTree
  | 0, _ => .done
  | n + 1, ⟨spec, cont⟩ =>
      TypeTree.substMonoid.mul.toFunA ⟨spec, fun tr => toTypeTree n (cont tr)⟩

/- Lean 4.33 compares assigned metavariable types at implicit transparency;
the flattening lemmas below equate `toTypeTree` layers with `FreeM.append`
through the substitution monoid there. `implicit_reducible` (unlike
`reducible`) stays invisible to simp validation and instance search. -/
attribute [local implicit_reducible] PFunctor.FreeP.substMonoid PFunctor.FreeP.mul
  toTypeTree

@[simp, grind =]
theorem toTypeTree_zero (c : Chain 0) : toTypeTree 0 c = TypeTree.done := rfl

theorem toTypeTree_succ {n : Nat} (spec : TypeTree)
    (cont : Path spec → Chain n) :
    toTypeTree (n + 1) ⟨spec, cont⟩ =
      spec.append (fun tr => toTypeTree n (cont tr)) := rfl

/-! ## Constructors -/

/-- Constant rounds: same type tree every round, continuation ignores the
path. -/
def replicate (spec : TypeTree) : (n : Nat) → Chain n
  | 0 => ⟨⟩
  | n + 1 => ⟨spec, fun _ => replicate spec n⟩

/-- Finite unfold of a stage-indexed `TypeTree.stepPoly` coalgebra into the final
sequence. The stage state is erased from the resulting `Chain`. -/
def ofStateChain (Stage : Nat → Type u)
    (step : (i : Nat) → Stage i → TypeTree)
    (next : (i : Nat) → (s : Stage i) → Path (step i s) → Stage (i + 1)) :
    (n : Nat) → (i : Nat) → Stage i → Chain n
  | 0, _, _ => ⟨⟩
  | n + 1, i, s =>
      ⟨step i s, fun tr => ofStateChain Stage step next n (i + 1) (next i s tr)⟩

/-- Homogeneous-state specialization of `ofStateChain`. This is the finite
unfold of a coalgebra `σ → TypeTree.stepPoly.Obj σ`. -/
def ofStateMachine {σ : Type u} (step : σ → TypeTree)
    (next : (s : σ) → Path (step s) → σ) (n : Nat) (s : σ) : Chain n :=
  ofStateChain (fun _ => σ) (fun _ => step) (fun _ => next) n 0 s

/-! ## Bridge to `TypeTree` composition -/

/-- Converting a `replicate` chain recovers `TypeTree.replicate`. -/
theorem toTypeTree_replicate (spec : TypeTree) :
    (n : Nat) → toTypeTree n (Chain.replicate spec n) = spec.replicate n
  | 0 => rfl
  | n + 1 => by
      simp only [Chain.replicate, toTypeTree, TypeTree.substMonoid_mul_toFunA,
        PFunctor.FreeM.replicate]
      congr 1; funext _; exact toTypeTree_replicate spec n

/-- Flattening the finite unfold of a stage-indexed coalgebra agrees with
`TypeTree.stateChain`. -/
theorem toTypeTree_ofStateChain (Stage : Nat → Type u)
    (step : (i : Nat) → Stage i → TypeTree)
    (next : (i : Nat) → (s : Stage i) → Path (step i s) → Stage (i + 1)) :
    (n : Nat) → (i : Nat) → (s : Stage i) →
    toTypeTree n (Chain.ofStateChain Stage step next n i s) =
      PFunctor.FreeM.stateChain PUnit.unit Stage step next n i s
  | 0, _, _ => rfl
  | n + 1, i, s => by
      simp only [Chain.ofStateChain, toTypeTree, TypeTree.substMonoid_mul_toFunA,
        PFunctor.FreeM.stateChain]
      congr 1
      funext tr
      exact toTypeTree_ofStateChain Stage step next n (i + 1) (next i s tr)

/-- For a homogeneous coalgebra, the clock carried by `ofStateChain` is
observationally irrelevant already at the unflattened `Chain` level. -/
theorem ofStateChain_const_index {σ : Type u} (step : σ → TypeTree)
    (next : (s : σ) → Path (step s) → σ) :
    (n i j : Nat) → (s : σ) →
    Chain.ofStateChain (fun _ => σ) (fun _ => step) (fun _ => next) n i s =
      Chain.ofStateChain (fun _ => σ) (fun _ => step) (fun _ => next) n j s
  | 0, _, _, _ => rfl
  | n + 1, i, j, s => by
      simp only [Chain.ofStateChain]
      congr 1
      funext tr
      exact ofStateChain_const_index step next n (i + 1) (j + 1) (next s tr)

/-- Converting a state-machine chain recovers `TypeTree.stateChain` with
constant stage family and round index erased. -/
theorem toTypeTree_ofStateMachine {σ : Type u} (step : σ → TypeTree)
    (next : (s : σ) → Path (step s) → σ) :
    (n : Nat) → (i : Nat) → (s : σ) →
    toTypeTree n (Chain.ofStateMachine step next n s) =
      PFunctor.FreeM.stateChain PUnit.unit (fun _ => σ) (fun _ => step) (fun _ => next) n i s
  | n, i, s => by
      rw [ofStateMachine,
        ofStateChain_const_index step next n 0 i s]
      exact toTypeTree_ofStateChain (fun _ => σ) (fun _ => step) (fun _ => next) n i s

/-! ## Path operations -/

/-- Split a path of an `(n+1)`-round chain into the first round's
path and the remainder. -/
def splitPath (n : Nat) (c : Chain (n + 1)) :
    Path (toTypeTree (n + 1) c) →
    (tr₁ : Path c.1) × Path (toTypeTree n (c.2 tr₁)) :=
  PFunctor.FreeM.Path.split c.1 (fun tr => toTypeTree n (c.2 tr))

/-- Combine a first-round path with a remainder. -/
def appendPath (n : Nat) (c : Chain (n + 1))
    (tr₁ : Path c.1) (tr₂ : Path (toTypeTree n (c.2 tr₁))) :
    Path (toTypeTree (n + 1) c) :=
  PFunctor.FreeM.Path.append c.1 (fun tr => toTypeTree n (c.2 tr)) tr₁ tr₂

@[simp, grind =]
theorem splitPath_appendPath (n : Nat) (c : Chain (n + 1))
    (tr₁ : Path c.1) (tr₂ : Path (toTypeTree n (c.2 tr₁))) :
    splitPath n c (appendPath n c tr₁ tr₂) = ⟨tr₁, tr₂⟩ :=
  PFunctor.FreeM.Path.split_append _ _ _ _

/-! ## Strategy composition -/

/-- Output family for strategy composition along a chain. This is the intrinsic analog of
`PFunctor.FreeM.Path.StateChainFamily`: a family on the remaining chain is lifted to a family on
paths of the flattened `TypeTree`. -/
@[expose]
def outputFamily
    (Family : {n : Nat} → Chain n → Type u) :
    (n : Nat) → (c : Chain n) → Path (toTypeTree n c) → Type u
  | 0, c, _ => Family c
  | n + 1, ⟨spec, cont⟩, tr =>
      PFunctor.FreeM.Path.LiftAppend spec (fun tr₁ => toTypeTree n (cont tr₁))
        (fun tr₁ tr₂ => outputFamily Family n (cont tr₁) tr₂)
        tr

/-- `outputFamily` ultimately evaluates the family at the unique zero-round
chain. Intermediate chain indices describe the state threaded between rounds;
after a complete path no rounds remain. -/
theorem outputFamily_eq_terminal
    (Family : {n : Nat} → Chain n → Type u) :
    (n : Nat) → (c : Chain n) → (path : Path (toTypeTree n c)) →
    outputFamily Family n c path = @Family 0 PUnit.unit
  | 0, ⟨⟩, _ => rfl
  | n + 1, ⟨spec, cont⟩, path => by
      simp only [outputFamily]
      rw [PFunctor.FreeM.Path.liftAppend_congr spec _ _ _
        (fun first rest => outputFamily_eq_terminal Family n (cont first) rest)]
      exact PFunctor.FreeM.Path.liftAppend_const (@Family 0 PUnit.unit)
        spec _ path

/-- Compose strategies along a chain with a path-dependent output family. The step
function sees the current round tree packaged as the remaining chain, and returns the next
family member indexed by the path of that round. The composed strategy plays every round in turn
and, on a complete path, outputs a value of the family at the zero-round chain
(`outputFamily_eq_terminal`). -/
def strategyComp {m : Type u → Type u} [Monad m]
    {Family : {n : Nat} → Chain n → Type u}
    (step : {n : Nat} → (c : Chain (n + 1)) → Family c →
      m (Strategy.Plain m c.1 (fun tr => Family (c.2 tr)))) :
    (n : Nat) → (c : Chain n) → Family c →
    m (Strategy.Plain m (toTypeTree n c) (outputFamily Family n c))
  | 0, _, a => pure a
  | n + 1, ⟨spec, cont⟩, a => do
      let strat ← step ⟨spec, cont⟩ a
      Strategy.comp spec (fun tr => toTypeTree n (cont tr))
        strat (fun tr mid => strategyComp step n (cont tr) mid)

end Chain

end TypeTree
end Interaction
