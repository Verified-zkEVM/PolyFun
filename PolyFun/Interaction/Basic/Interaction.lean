/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Basic.Node
public import PolyFun.Interaction.Basic.StrategyOver

/-!
# Generic local execution laws over interaction trees

An `InteractionOver l Agent Γ syn m` is a local execution law. At one protocol node each agent
has one local object, with the type given by the local syntax `syn`. The law says how these
objects are combined in the monad `m` to choose the next move and continue the interaction. The
node data that these objects see is given by a node context `Γ`. `InteractionOver` is the
execution counterpart of `Interaction.SyntaxOver`. The two-party runners of
`PolyFun/Interaction/TwoParty/Strategy.lean`, such as
`Interaction.InteractionOver.TwoParty.pairedTypeTree`, are instances, obtained by choosing role
node contexts and syntax objects.

`Interaction.InteractionOver.run` runs a whole protocol from a profile of whole-tree strategies,
one per agent, and returns the runtime path together with an output collected from all agents at
that path. Just as `SyntaxOver` reindexes contravariantly along maps of node data,
`Interaction.InteractionOver.comap` transports an execution law along the same kind of map.

## Main definitions

* `Interaction.InteractionOver`: a one-step law that chooses a runtime direction from every
  agent's local node object.
* `Interaction.InteractionOver.comap`: reindex an execution law along a map of node data.
* `Interaction.InteractionOver.run`: run a protocol tree executed through a lens, from a profile
  of strategies.
* `Interaction.InteractionOver.runTypeTree`: run a plain type tree under an execution law for the
  identity lens.

## Main statements

* `Interaction.InteractionOver.run_pure`, `Interaction.InteractionOver.run_liftBind`: the
  equations of `run` at a leaf and at a node.

## Implementation notes

`InteractionOver` keeps the suffix form for the same reason as `ShapeOver`: it is the general
execution notion over node data.
-/

public section

universe u a vΓ vΔ vΛ w uA uB uA₂ uB₂ t

namespace Interaction

open PFunctor
open PFunctor.FreeM.Displayed (Decoration)

variable {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB₂}}
variable {α : Type t}
variable {Agent : Type a}
variable {Γ : P.A → Type vΓ}

/--
`InteractionOver l Agent Γ syn m` is a one-step operational law for a
lens-executed polynomial interaction.

At each control node, every agent supplies a local syntax object. The
interaction law chooses one runtime direction and passes each agent's matching
continuation to the recursive runner.
-/
structure InteractionOver
    (l : PFunctor.Lens P Q)
    (Agent : Type a)
    (Γ : P.A → Type vΓ)
    (syn : SyntaxOver l Agent Γ)
    (m : Type (max uB₂ a w) → Type (max uB₂ a w)) where
  /-- The one-step operational law: given each agent's local node object at a
  control node, choose a runtime direction and pass each agent's matching
  continuation to the recursive runner in `m`. -/
  interact :
    {pos : P.A} →
    {γ : Γ pos} →
    {Cont : Agent → Q.B (l.toFunA pos) → Type w} →
    {Result : Type (max uB₂ a w)} →
    ((agent : Agent) → syn.Node agent pos γ (Cont agent)) →
    ((d : Q.B (l.toFunA pos)) → ((agent : Agent) → Cont agent d) → m Result) →
    m Result

namespace InteractionOver

variable {l : PFunctor.Lens P Q} {syn : SyntaxOver l Agent Γ}

/--
Reindex a local execution law contravariantly along a node metadata map.

If `f : Γ → Δ`, then an execution law for `Δ`-metadata can be reused on
`Γ`-metadata by first viewing local syntax through `SyntaxOver.comap f`.
-/
@[expose]
def comap {Δ : P.A → Type vΔ} {syn : SyntaxOver l Agent Δ}
    {m : Type (max uB₂ a w) → Type (max uB₂ a w)}
    (f : ∀ pos, Γ pos → Δ pos) (I : InteractionOver l Agent Δ syn m) :
    InteractionOver l Agent Γ (SyntaxOver.comap f syn) m where
  interact profile k := I.interact profile k

@[simp]
theorem comap_id
    {m : Type (max uB₂ a w) → Type (max uB₂ a w)}
    (I : InteractionOver l Agent Γ syn m) :
    comap (fun _ γ => γ) I = I := rfl

theorem comap_comp {Δ : P.A → Type vΔ} {Λ : P.A → Type vΛ}
    {syn : SyntaxOver l Agent Λ}
    {m : Type (max uB₂ a w) → Type (max uB₂ a w)}
    (I : InteractionOver l Agent Λ syn m)
    (g : ∀ pos, Δ pos → Λ pos) (f : ∀ pos, Γ pos → Δ pos) :
    comap f (comap g I) = comap (fun pos => g pos ∘ f pos) I := rfl

/--
Run a whole lens-executed protocol from a profile of local participant
objects, producing the runtime path and an output collected from all agents at
that same path.
-/
def run
    {m : Type (max uB₂ a w) → Type (max uB₂ a w)}
    [Monad m]
    {spec : PFunctor.FreeM P α}
    (ctxs : Decoration Γ spec)
    {Out : Agent → PFunctor.FreeM.PathAlong l spec → Type w}
    {Result : PFunctor.FreeM.PathAlong l spec → Type (max a w)}
    (profile :
      (agent : Agent) → StrategyOver syn agent spec ctxs (Out agent))
    (collect :
      (path : PFunctor.FreeM.PathAlong l spec) →
        ((agent : Agent) → Out agent path) → Result path)
    (I : InteractionOver l Agent Γ syn m) :
    m ((path : PFunctor.FreeM.PathAlong l spec) × Result path) :=
  match spec, ctxs with
  | .pure _, _ => pure ⟨⟨⟩, collect ⟨⟩ profile⟩
  | .liftBind pos rest, ⟨γ, ctxs⟩ =>
      I.interact
        (γ := γ)
        (Cont := fun agent d =>
          StrategyOver syn agent (rest (l.toFunB pos d)) (ctxs (l.toFunB pos d))
            (fun path => Out agent ⟨d, path⟩))
        (fun agent => profile agent)
        (fun d conts => do
          let ⟨path, out⟩ ← run
            (ctxs := ctxs (l.toFunB pos d))
            (Out := fun agent path => Out agent ⟨d, path⟩)
            (Result := fun path => Result ⟨d, path⟩)
            conts
            (fun path out => collect ⟨d, path⟩ out)
            I
          pure ⟨⟨d, path⟩, out⟩)

/-- Running a finished protocol collects every agent's output at the empty path. -/
theorem run_pure
    {m : Type (max uB₂ a w) → Type (max uB₂ a w)} [Monad m] (x : α)
    (ctxs : Decoration Γ (PFunctor.FreeM.pure x))
    {Out : Agent → PFunctor.FreeM.PathAlong l (PFunctor.FreeM.pure x) → Type w}
    {Result : PFunctor.FreeM.PathAlong l (PFunctor.FreeM.pure x) → Type (max a w)}
    (profile : (agent : Agent) → StrategyOver syn agent (PFunctor.FreeM.pure x) ctxs (Out agent))
    (collect :
      (path : PFunctor.FreeM.PathAlong l (PFunctor.FreeM.pure x)) →
        ((agent : Agent) → Out agent path) → Result path)
    (I : InteractionOver l Agent Γ syn m) :
    run ctxs profile collect I = pure ⟨⟨⟩, collect ⟨⟩ profile⟩ := by
  rw [run]

/-- At a node, the one-step law chooses a direction from every agent's local node object,
and the run continues below that direction. -/
theorem run_liftBind
    {m : Type (max uB₂ a w) → Type (max uB₂ a w)} [Monad m]
    {pos : P.A} {rest : P.B pos → PFunctor.FreeM P α} (γ : Γ pos)
    (ctxs : (b : P.B pos) → Decoration Γ (rest b))
    {Out : Agent → PFunctor.FreeM.PathAlong l (PFunctor.FreeM.liftBind pos rest) → Type w}
    {Result : PFunctor.FreeM.PathAlong l (PFunctor.FreeM.liftBind pos rest) → Type (max a w)}
    (profile :
      (agent : Agent) →
        StrategyOver syn agent (PFunctor.FreeM.liftBind pos rest) ⟨γ, ctxs⟩ (Out agent))
    (collect :
      (path : PFunctor.FreeM.PathAlong l (PFunctor.FreeM.liftBind pos rest)) →
        ((agent : Agent) → Out agent path) → Result path)
    (I : InteractionOver l Agent Γ syn m) :
    run (spec := PFunctor.FreeM.liftBind pos rest) ⟨γ, ctxs⟩ profile collect I =
      I.interact
        (γ := γ)
        (Cont := fun agent d =>
          StrategyOver syn agent (rest (l.toFunB pos d)) (ctxs (l.toFunB pos d))
            (fun path => Out agent ⟨d, path⟩))
        (fun agent => profile agent)
        (fun d conts => do
          let ⟨path, out⟩ ← run
            (ctxs := ctxs (l.toFunB pos d))
            (Out := fun agent path => Out agent ⟨d, path⟩)
            (Result := fun path => Result ⟨d, path⟩)
            conts
            (fun path out => collect ⟨d, path⟩ out)
            I
          pure ⟨⟨d, path⟩, out⟩) := by
  rw [run]

variable {Agent : Type u}
variable {Γ : TypeTree.Node.Context}
variable {syn : SyntaxOver (PFunctor.Lens.id TypeTree.basePFunctor) Agent Γ}
variable {m : Type u → Type u}

/--
Run a plain `TypeTree` from a profile of strategies under an execution law for the identity lens.
It returns the complete path together with the output collected from all agents at that path.

The execution law is a generic `InteractionOver`. This function recurses on `TypeTree.done` and
`TypeTree.node` directly, which keeps the computation lemmas for plain trees definitional.
-/
@[expose]
def runTypeTree
    [Monad m]
    {spec : TypeTree}
    (ctxs : Decoration Γ spec)
    {Out : Agent → PFunctor.FreeM.Path spec → Type u}
    {Result : PFunctor.FreeM.Path spec → Type u}
    (profile :
      (agent : Agent) → StrategyOver syn agent spec ctxs (Out agent))
    (collect : (tr : PFunctor.FreeM.Path spec) → ((agent : Agent) → Out agent tr) → Result tr)
    (I : InteractionOver
      (PFunctor.Lens.id TypeTree.basePFunctor) Agent Γ syn m) :
    m ((tr : PFunctor.FreeM.Path spec) × Result tr) :=
  match spec, ctxs with
  | .done, _ => pure ⟨PUnit.unit, collect PUnit.unit profile⟩
  | .node _ next, ⟨γ, ctxs⟩ =>
      I.interact
        (γ := γ)
        (Cont := fun agent x =>
          StrategyOver syn agent (next x) (ctxs x)
            (fun tr => Out agent ⟨x, tr⟩))
        (fun agent => profile agent)
        (fun x conts => do
          let ⟨tr, out⟩ ← runTypeTree
            (ctxs := ctxs x)
            (Out := fun agent tr => Out agent ⟨x, tr⟩)
            (Result := fun tr => Result ⟨x, tr⟩)
            conts
            (fun tr out => collect ⟨x, tr⟩ out)
            I
          pure ⟨⟨x, tr⟩, out⟩)

end InteractionOver
end Interaction
