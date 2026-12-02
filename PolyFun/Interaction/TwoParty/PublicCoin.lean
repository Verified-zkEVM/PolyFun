/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

-- import all: unfolds `StrategyOver`, `map`
import all PolyFun.Interaction.Basic.StrategyOver
-- import all: unfolds `toCounterpartHom`
import all PolyFun.Interaction.TwoParty.Syntax
-- import all: unfolds `toCounterpart`
import all PolyFun.Interaction.TwoParty.Strategy
public import PolyFun.Interaction.TwoParty.Strategy

/-!
# Public equations for replayable public-coin counterparts

This file states the constructor equations of `PublicCoinCounterpart.replay` and
`PublicCoinCounterpart.toCounterpart`, which are defined in
`PolyFun/Interaction/TwoParty/Strategy.lean`. The equations describe replay and ordinary
execution on terminal, sender and receiver nodes, including dependent output families. Replay
follows a challenge that the path already prescribes and does not sample it again.

## Main statements

* `Interaction.TwoParty.PublicCoinCounterpart.replay_sender`,
  `Interaction.TwoParty.PublicCoinCounterpart.replay_receiver`: replay follows the recorded move
  at sender and receiver nodes.
* `Interaction.TwoParty.PublicCoinCounterpart.toCounterpart_sender`,
  `Interaction.TwoParty.PublicCoinCounterpart.toCounterpart_receiver`: the ordinary counterpart
  observes a sender move, or samples a challenge and follows its continuation.
-/

public section

universe u

namespace Interaction.TwoParty.PublicCoinCounterpart

open PFunctor.FreeM

variable {m : Type u → Type u}

/-- Replay at a terminal protocol node returns its output. -/
@[simp]
theorem replay_done {Output : Path TypeTree.done → Type u} (out : Output ⟨⟩) :
    replay (m := m) (Output := Output) (spec := .done) (roles := PUnit.unit) out ⟨⟩ = out := rfl

/-- Replay observes the sender's recorded message before continuing. -/
theorem replay_sender {X : Type u} {rest : X → TypeTree}
    {roles : (x : X) → RoleDecoration (rest x)}
    {Output : Path (TypeTree.node X rest) → Type u}
    (observe : (x : X) → StrategyOver (counterpartSyntax m) PUnit.unit
      (rest x) (roles x) (fun tr => Output ⟨x, tr⟩))
    (x : X) (tr : Path (rest x)) :
    replay (spec := TypeTree.node X rest) (roles := ⟨.sender, roles⟩) observe ⟨x, tr⟩ =
      replay (observe x) tr := rfl

/-- Replay uses the continuation indexed by the recorded challenge. -/
theorem replay_receiver {X : Type u} {rest : X → TypeTree}
    {roles : (x : X) → RoleDecoration (rest x)}
    {Output : Path (TypeTree.node X rest) → Type u}
    (sample : m X)
    (next : (x : X) → StrategyOver (counterpartSyntax m) PUnit.unit
      (rest x) (roles x) (fun tr => Output ⟨x, tr⟩))
    (x : X) (tr : Path (rest x)) :
    replay (spec := TypeTree.node X rest) (roles := ⟨.receiver, roles⟩)
      (sample, next) ⟨x, tr⟩ = replay (next x) tr := rfl

variable [Monad m]

/-- Forgetting the public-coin structure preserves terminal outputs. -/
@[simp]
theorem toCounterpart_done {Output : Path TypeTree.done → Type u} (out : Output ⟨⟩) :
    toCounterpart (spec := .done) (roles := PUnit.unit) (m := m) out = out := by
  simp [toCounterpart, StrategyOver.map]

/-- Conversion returns the continuation selected by the observed sender move. -/
theorem toCounterpart_sender {X : Type u} {rest : X → TypeTree}
    {roles : (x : X) → RoleDecoration (rest x)}
    {Output : Path (TypeTree.node X rest) → Type u}
    (observe : (x : X) → StrategyOver (counterpartSyntax m) PUnit.unit
      (rest x) (roles x) (fun tr => Output ⟨x, tr⟩)) :
    toCounterpart (spec := TypeTree.node X rest) (roles := ⟨.sender, roles⟩) observe =
      (fun x => pure (toCounterpart (observe x))) := by
  simp [toCounterpart, StrategyOver.map, toCounterpartHom,
    StrategyOver.TwoParty.PublicCoinCounterpart.toCounterpartHom]
  rfl

/-- Ordinary execution samples a challenge and follows its indexed continuation. -/
theorem toCounterpart_receiver {X : Type u} {rest : X → TypeTree}
    {roles : (x : X) → RoleDecoration (rest x)}
    {Output : Path (TypeTree.node X rest) → Type u}
    (sample : m X)
    (next : (x : X) → StrategyOver (counterpartSyntax m) PUnit.unit
      (rest x) (roles x) (fun tr => Output ⟨x, tr⟩)) :
    toCounterpart (spec := TypeTree.node X rest) (roles := ⟨.receiver, roles⟩)
      (sample, next) = (do let x ← sample; pure ⟨x, toCounterpart (next x)⟩) := by
  simp [toCounterpart, StrategyOver.map, toCounterpartHom,
    StrategyOver.TwoParty.PublicCoinCounterpart.toCounterpartHom]
  rfl

end Interaction.TwoParty.PublicCoinCounterpart
