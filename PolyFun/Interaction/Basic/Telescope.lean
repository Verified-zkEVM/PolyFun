/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Basic.Append

/-!
# Well-founded stopping trees (`TypeTree.Telescope`)

A telescope runs a state machine for as many rounds as it chooses: at each state it either stops,
or plays one protocol round and continues from the next state along every path of that round.
Given

* a state space `St : Type v`,
* a round assignment `round : St → TypeTree.{u}`,
* a state transition `step : (s : St) → Path (round s) → St`,

an inhabitant of `Telescope round step s₀` is a well-founded stopping tree. It may be infinitely
branching, and its branches need not have a common finite height. `Telescope round step` is the
indexed W-type of these trees, the initial algebra of the indexed polynomial

```
H X s = PUnit ⊕ ((tr : Path (round s)) → X (step s tr)).
```

Because `.done s` is available at every state, an inhabitant does **not** prove that the
underlying state machine terminates. A termination certificate would instead restrict where
stopping is allowed, for example by a halting predicate or a well-founded ranking.

`Telescope.toTypeTree` flattens a telescope into a single `TypeTree`. It is the fold into the
algebra `(fun _ => TypeTree, .done, fun s cont => (round s).append cont)`, built on
`PFunctor.FreeM.StoppingTree.Algebra`, `PFunctor.FreeM.StoppingTree.fold` and
`PFunctor.FreeM.StoppingTree.fold_unique`, defined in `PolyFun/PFunctor/Free/Path.lean`.

## Main definitions

* `Interaction.TypeTree.Telescope`: well-founded stopping trees of a state machine whose rounds
  are type trees.
* `Interaction.TypeTree.Telescope.done`, `Interaction.TypeTree.Telescope.extend`: stop, or play
  one round and continue.
* `Interaction.TypeTree.Telescope.toTypeTree`: flatten a telescope through the substitution
  monoid of type trees.

## Main statements

* `Interaction.TypeTree.Telescope.eq_toTypeTree`: every interpretation that sends stopping to
  `TypeTree.done` and a round to substitution multiplication equals `toTypeTree`. This is the
  initial-algebra universal property in this file.

## References

* Hancock and Setzer [HS00]: recursion over interaction interfaces.
* Niu and Spivak [NS24]: polynomial functors as the algebra of interaction.

See `REFERENCES.md`.
-/

public section

universe u v

namespace Interaction
namespace TypeTree

/-- Initial-algebra presentation of a state-machine telescope of `TypeTree`s.

At each state `s : St`, an inhabitant either stops (`.done s`) or extends
by running the round `round s : TypeTree` and recursing into
`Telescope round step (step s tr)` for every path `tr`. The inductive is
well-founded, but may be infinitely branching and is not itself a termination
certificate because stopping is permitted at every state.

The `(round, step)` data is exactly a coalgebra of the undecorated step
polynomial `TypeTree.stepPoly`: a `PFunctor.DynSystem St TypeTree.stepPoly`
unpacked on its states. -/
abbrev Telescope {St : Type v}
    (round : St → TypeTree.{u})
    (step : (s : St) → Path (round s) → St) : St → Type (max u v) :=
  PFunctor.FreeM.StoppingTree (fun s => Path (round s)) step

namespace Telescope

variable {St : Type v} {round : St → TypeTree.{u}}
    {step : (s : St) → Path (round s) → St}

/-- Constructor wrapper for terminating a `TypeTree.Telescope`. -/
abbrev done (s : St) : Telescope round step s :=
  PFunctor.FreeM.StoppingTree.done s

/-- Constructor wrapper for extending a `TypeTree.Telescope` by one round. -/
abbrev extend (s : St)
    (cont : (tr : Path (round s)) → Telescope round step (step s tr)) :
    Telescope round step s :=
  PFunctor.FreeM.StoppingTree.extend s cont

/-- The `TypeTree`-valued algebra interpreting a stopping leaf as the substitution
unit and a transition layer as substitution multiplication. -/
@[expose]
def toTypeTreeAlgebra :
    PFunctor.FreeM.StoppingTree.Algebra
      (Obs := fun s => Path (round s)) (step := step) (fun _ => TypeTree) where
  done _ := TypeTree.done
  extend s cont := TypeTree.substMonoid.mul.toFunA ⟨round s, cont⟩

/-- Fold a `Telescope` into a concrete `TypeTree` using the canonical substitution
monoid: `done` is its unit and `extend` is its multiplication/append. -/
@[expose]
def toTypeTree : {s : St} → Telescope round step s → TypeTree :=
  PFunctor.FreeM.StoppingTree.fold toTypeTreeAlgebra

@[simp, grind =]
theorem toTypeTree_done (s : St) :
    (Telescope.done (round := round) (step := step) s).toTypeTree = .done := rfl

@[simp, grind =]
theorem toTypeTree_extend (s : St)
    (cont : (tr : Path (round s)) → Telescope round step (step s tr)) :
    (Telescope.extend s cont).toTypeTree =
      (round s).append (fun tr => (cont tr).toTypeTree) := rfl

/-- Universal property of `toTypeTree`: any interpretation that sends stopping
leaves to `TypeTree.done` and transition layers to substitution multiplication
agrees pointwise with `toTypeTree`. -/
theorem eq_toTypeTree
    (f : {s : St} → Telescope round step s → TypeTree)
    (hDone : (s : St) → f (Telescope.done s) = TypeTree.done)
    (hExtend : (s : St) →
      (cont : (tr : Path (round s)) → Telescope round step (step s tr)) →
      f (Telescope.extend s cont) =
        TypeTree.substMonoid.mul.toFunA ⟨round s, fun tr => f (cont tr)⟩) :
    {s : St} → (tree : Telescope round step s) → f tree = tree.toTypeTree :=
  PFunctor.FreeM.StoppingTree.fold_unique toTypeTreeAlgebra f hDone hExtend

end Telescope
end TypeTree
end Interaction
