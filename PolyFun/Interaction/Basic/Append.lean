/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Basic.Decoration
public import PolyFun.Interaction.Basic.Strategy
public import PolyFun.PFunctor.Free.Displayed.Append

/-!
# Dependent append of interaction type trees

Given two interactions where the second may depend on the outcome of the first,
`PFunctor.FreeM.append` fuses them into a single interaction. This file composes strategies and
decorations along this operation. It uses three path operations defined in
`PolyFun/PFunctor/Free/Path.lean`. `PFunctor.FreeM.Path.append` and `PFunctor.FreeM.Path.split`
construct and decompose combined paths. `PFunctor.FreeM.Path.LiftAppend` lifts a two-argument
type family to a single-argument family on the combined path, by recursion on the prefix tree.
`PFunctor.FreeM.Path.liftAppend_append` shows that on a path built by `PFunctor.FreeM.Path.append`
it gives back the two-argument family.

Strategies compose in two forms. `Strategy.comp` takes the output as a two-argument family, lifted
through `LiftAppend`, and `Strategy.compFlat` takes one output family on the combined path.
`Strategy.splitPrefix` goes the other way and splits a strategy on an appended tree into a
strategy for each phase. Decorations, and dependent decorations over appended base decorations,
append along the same operation, and appending commutes with mapping.

## Main definitions

* `Interaction.TypeTree.Strategy.comp`: compose strategies, with the output as a two-argument
  family.
* `Interaction.TypeTree.Strategy.compFlat`: compose strategies, with one output family on the
  combined path.
* `Interaction.TypeTree.Strategy.splitPrefix`: split a strategy on an appended tree into a
  first-phase strategy whose outputs are second-phase strategies.
* `Interaction.TypeTree.Decoration.append`: append decorations.
* `Interaction.TypeTree.Decoration.Over.append`: append dependent decorations over appended base
  decorations.

## Main statements

* `Interaction.TypeTree.Decoration.map_append`, `Interaction.TypeTree.Decoration.Over.map_append`:
  mapping commutes with appending.
-/

public section

universe u v w w₂

namespace Interaction
namespace TypeTree

variable {m : Type u → Type u}

/-- Monadic composition of strategies along `PFunctor.FreeM.append`.

The output type is given as a two-argument family
`F : PFunctor.FreeM.Path s₁ → PFunctor.FreeM.Path (s₂ tr₁) → Type u`, lifted to the combined tree
via `PFunctor.FreeM.Path.LiftAppend`. The continuation receives the first-phase strategy's
output and produces a second-phase strategy whose output family is `F tr₁`.

This is the preferred composition form. `LiftAppend` recurses on the prefix tree in the same
way as `Strategy.comp`, and the output types therefore match by definition at each step of the
recursion. Dependent chain composition (`Strategy.stateChainComp`) relies on this. Use
`Strategy.compFlat` when the output family is stated on the combined path. -/
@[expose]
def Strategy.comp {m : Type u → Type u} [Monad m] :
    (s₁ : TypeTree) → (s₂ : PFunctor.FreeM.Path s₁ → TypeTree) →
    {Mid : PFunctor.FreeM.Path s₁ → Type u} →
    {F : (tr₁ : PFunctor.FreeM.Path s₁) → PFunctor.FreeM.Path (s₂ tr₁) → Type u} →
    Strategy.Plain m s₁ Mid →
    ((tr₁ : PFunctor.FreeM.Path s₁) → Mid tr₁ → m (Strategy.Plain m (s₂ tr₁) (F tr₁))) →
    m (Strategy.Plain m (s₁.append s₂) (PFunctor.FreeM.Path.LiftAppend s₁ s₂ F))
  | .done, _, _, _, mid, f => f ⟨⟩ mid
  | .node _ rest, s₂, _, _, ⟨x, cont⟩, f => pure ⟨x, do
      let next ← cont
      comp (rest x) (fun p => s₂ ⟨x, p⟩) next
        (fun tr₁ mid => f ⟨x, tr₁⟩ mid)⟩

/-- Monadic composition of strategies along `PFunctor.FreeM.append` with a single output family
`Output` on the combined path. The continuation indexes into `Output` via
`PFunctor.FreeM.Path.append`.

Use this when the output type is naturally expressed over the combined path
rather than as a two-argument family (for example constant output types, or when working
with `Strategy.iterate`). See also `Strategy.comp`. -/
def Strategy.compFlat {m : Type u → Type u} [Monad m] :
    (s₁ : TypeTree) → (s₂ : PFunctor.FreeM.Path s₁ → TypeTree) →
    {Mid : PFunctor.FreeM.Path s₁ → Type u} →
    {Output : PFunctor.FreeM.Path (s₁.append s₂) → Type u} →
    Strategy.Plain m s₁ Mid →
    ((tr₁ : PFunctor.FreeM.Path s₁) → Mid tr₁ →
      m (Strategy.Plain m (s₂ tr₁)
        (fun tr₂ => Output (PFunctor.FreeM.Path.append s₁ s₂ tr₁ tr₂)))) →
    m (Strategy.Plain m (s₁.append s₂) Output)
  | .done, _, _, _, mid, f => f ⟨⟩ mid
  | .node _ rest, s₂, _, _, ⟨x, cont⟩, f => pure ⟨x, do
      let next ← cont
      compFlat (rest x) (fun p => s₂ ⟨x, p⟩) next (fun tr₁ mid => f ⟨x, tr₁⟩ mid)⟩

/-- Extract the first-phase strategy from a strategy on a composed interaction.
At each first-phase path `tr₁`, the remainder is the second-phase strategy
with output indexed by `PFunctor.FreeM.Path.append`. -/
def Strategy.splitPrefix {m : Type u → Type u} [Functor m] :
    (s₁ : TypeTree) → (s₂ : PFunctor.FreeM.Path s₁ → TypeTree) →
    {Output : PFunctor.FreeM.Path (s₁.append s₂) → Type u} →
    Strategy.Plain m (s₁.append s₂) Output →
    Strategy.Plain m s₁ (fun tr₁ =>
      Strategy.Plain m (s₂ tr₁) (fun tr₂ => Output (PFunctor.FreeM.Path.append s₁ s₂ tr₁ tr₂)))
  | .done, _, _, p => p
  | .node _ rest, s₂, _, ⟨x, cont⟩ =>
      ⟨x, (splitPrefix (rest x) (fun p => s₂ ⟨x, p⟩) ·) <$> cont⟩

/-- Concatenate per-node labels along `PFunctor.FreeM.append`. -/
abbrev Decoration.append {S : Type u → Type v}
    {s₁ : TypeTree} {s₂ : PFunctor.FreeM.Path s₁ → TypeTree}
    (d₁ : Decoration S s₁) (d₂ : (tr₁ : PFunctor.FreeM.Path s₁) → Decoration S (s₂ tr₁)) :
    Decoration S (s₁.append s₂) :=
  PFunctor.FreeM.Displayed.Decoration.append (P := TypeTree.basePFunctor)
    (α := PUnit.{u+1}) (β := PUnit.{u+1}) d₁ d₂

/-- Concatenate dependent decoration layers along `PFunctor.FreeM.append`, over appended
base decorations. -/
abbrev Decoration.Over.append {L : Type u → Type v} {F : ∀ X, L X → Type w}
    {s₁ : TypeTree} {s₂ : PFunctor.FreeM.Path s₁ → TypeTree}
    {d₁ : Decoration L s₁} {d₂ : (tr₁ : PFunctor.FreeM.Path s₁) → Decoration L (s₂ tr₁)}
    (r₁ : Decoration.Over F s₁ d₁)
    (r₂ : (tr₁ : PFunctor.FreeM.Path s₁) → Decoration.Over F (s₂ tr₁) (d₂ tr₁)) :
    Decoration.Over F (s₁.append s₂) (d₁.append d₂) :=
  PFunctor.FreeM.Displayed.Decoration.Over.append (P := TypeTree.basePFunctor)
    (α := PUnit.{u+1}) (β := PUnit.{u+1}) r₁ r₂

/-- `Decoration.Over.map` commutes with `Over.append`. -/
theorem Decoration.Over.map_append {L : Type u → Type v} {F G : ∀ X, L X → Type w}
    (η : ∀ X l, F X l → G X l)
    (s₁ : TypeTree) (s₂ : PFunctor.FreeM.Path s₁ → TypeTree)
    (d₁ : Decoration L s₁) (d₂ : (tr₁ : PFunctor.FreeM.Path s₁) → Decoration L (s₂ tr₁))
    (r₁ : Decoration.Over F s₁ d₁)
    (r₂ : (tr₁ : PFunctor.FreeM.Path s₁) → Decoration.Over F (s₂ tr₁) (d₂ tr₁)) :
    Decoration.Over.map η (s₁.append s₂) (d₁.append d₂) (Over.append r₁ r₂) =
      Over.append (Over.map η s₁ d₁ r₁)
        (fun tr₁ => Over.map η (s₂ tr₁) (d₂ tr₁) (r₂ tr₁)) :=
  PFunctor.FreeM.Displayed.Decoration.Over.map_append (P := TypeTree.basePFunctor)
    (α := PUnit.{u+1}) (β := PUnit.{u+1}) η s₁ s₂ d₁ d₂ r₁ r₂

/-- `Decoration.map` commutes with `Decoration.append`. -/
theorem Decoration.map_append {S : Type u → Type v} {T : Type u → Type w}
    (f : ∀ X, S X → T X)
    (s₁ : TypeTree) (s₂ : PFunctor.FreeM.Path s₁ → TypeTree)
    (d₁ : Decoration S s₁) (d₂ : (tr₁ : PFunctor.FreeM.Path s₁) → Decoration S (s₂ tr₁)) :
    Decoration.map f (s₁.append s₂) (d₁.append d₂) =
      (Decoration.map f s₁ d₁).append (fun tr₁ => Decoration.map f (s₂ tr₁) (d₂ tr₁)) :=
  PFunctor.FreeM.Displayed.Decoration.map_append (P := TypeTree.basePFunctor)
    (α := PUnit.{u+1}) (β := PUnit.{u+1}) f s₁ s₂ d₁ d₂

end TypeTree
end Interaction
