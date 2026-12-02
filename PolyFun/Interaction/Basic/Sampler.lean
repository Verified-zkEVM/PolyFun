/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Basic.Decoration

/-!
# Monadic samplers on interaction type trees

A sampler for a protocol tree `spec : TypeTree.{w}` gives, at every node with move space `X`, a
computation `m X` that produces the move at that node. Running a sampler (`samplePath`) samples a
complete path of the tree in the monad `m`: the move sampled at a node selects the subtree to
sample next. Structurally a `TypeTree.Sampler m spec` is a decoration whose node context is
`fun X => m X`. The decoration API (`map`, `map_id`, `map_comp` and so on) therefore applies
unchanged.

`Sampler.interleave` is the sampling counterpart of
`Interaction.Concurrent.ProcessOver.interleave`. It combines a scheduler sampler
(`m (ULift Bool)`) with two branch samplers into a sampler for the binary-choice interleaving
tree. The `par`, `wire` and `plug` operations of `Interaction.Open.openTheory` use it to combine
per-node samplers.

Everything here is generic in the monad and universe-polymorphic: the monad is
`m : Type w → Type w'`, the tree lives in `TypeTree.{w}`, and the sampler's decoration values live
in `Type w'`.

## Main definitions

* `Interaction.TypeTree.Sampler`: a computation in `m` for the move at every node of a tree.
* `Interaction.TypeTree.samplePath`: run a sampler to produce a complete path in `m`.
* `Interaction.TypeTree.Sampler.interleave`: the sampler for the binary-choice interleaving of
  two trees, from a scheduler sampler and two branch samplers.

## Main statements

* `Interaction.TypeTree.samplePath_done`, `Interaction.TypeTree.samplePath_node`: the equations of
  `samplePath` at a leaf and at a node.
-/

public section

universe w w'

namespace Interaction

namespace TypeTree

/--
A `Sampler` for `spec : TypeTree.{w}` provides an `m X` computation at each
node whose move space is `X`, plus recursive samplers for every subtree.

Structurally this is exactly a `PFunctor.FreeM.Displayed.Decoration` whose node context is
`fun X => m X`: the per-node decoration stores an `m`-computation in
the move type of that node, and the functorial `Decoration.map` /
`Decoration.map_id` / `Decoration.map_comp` API applies immediately.

The intermediate monad `m : Type w → Type w'` carries the execution
effects, for example a probability monad for randomized protocols.
-/
abbrev Sampler (m : Type w → Type w') (spec : TypeTree.{w}) : Type (max w w') :=
  Decoration (fun X => m X) spec

/--
Execute a sampler to produce a full path of `spec` in the monad `m`.

At each node the sampler monadically chooses a move; that move determines
which subtree to continue sampling.
-/
def samplePath {m : Type w → Type w'} [Monad m] :
    (spec : TypeTree.{w}) → Sampler m spec → m (Path spec)
  | .done, _ => pure ⟨⟩
  | .node _ rest, ⟨samp, sampRest⟩ => do
      let x ← samp
      let tr ← samplePath (rest x) (sampRest x)
      return ⟨x, tr⟩

/-- Sampling a completed interaction returns its unique empty path. -/
@[simp]
theorem samplePath_done {m : Type w → Type w'} [Monad m]
    (sampler : Sampler m .done) :
    samplePath .done sampler = pure ⟨⟩ := by
  rfl

/-! The raw and `TypeTree`-facing node equations are both public so callers can
rewrite without depending on which transparent representation Lean exposes. -/

/-- Sampling a raw free-monad node first samples its head value and then its
dependent tail path. -/
@[simp]
theorem samplePath_lift_bind {m : Type w → Type w'} [Monad m]
    {X : Type w} (rest : X → TypeTree.{w})
    (sampler : m X) (samplerRest : ∀ x, Sampler m (rest x)) :
    samplePath (@PFunctor.FreeM.lift TypeTree.basePFunctor X >>= rest)
        ⟨sampler, samplerRest⟩ = do
      let x ← sampler
      let tr ← samplePath (rest x) (samplerRest x)
      return ⟨x, tr⟩ := by
  rfl

/-- Sampling a `TypeTree.node` first samples its head value and then its
dependent tail path. -/
theorem samplePath_node {m : Type w → Type w'} [Monad m]
    {X : Type w} (rest : X → TypeTree.{w})
    (sampler : m X) (samplerRest : ∀ x, Sampler m (rest x)) :
    samplePath (TypeTree.node X rest) ⟨sampler, samplerRest⟩ = do
      let x ← sampler
      let tr ← samplePath (rest x) (samplerRest x)
      return ⟨x, tr⟩ := by
  rfl

/-- A deterministic sampler plays its move at a node and continues below that move. -/
theorem samplePath_id_node {X : Type w} (rest : X → TypeTree.{w}) (x : X)
    (samplerRest : ∀ x, Sampler Id (rest x)) :
    Id.run (samplePath (TypeTree.node X rest) ⟨x, samplerRest⟩) =
      ⟨x, Id.run (samplePath (rest x) (samplerRest x))⟩ := by
  rw [samplePath_node]
  rfl

/--
Combine a scheduler sampler with two per-branch samplers into a sampler
for the binary-choice interleaving tree
`TypeTree.node (ULift Bool) (fun ⟨true⟩ => spec₁ | ⟨false⟩ => spec₂)`.

This is the sampling counterpart of `Concurrent.ProcessOver.interleave`:
the scheduler chooses a branch in `m`, and then the chosen
branch's sampler runs to produce the remainder of the path.

`openTheory m`'s `par`, `wire`, and `plug` all combine two open processes
via a binary-choice scheduling node, and `Sampler.interleave` threads the
per-step samplers through that node compositionally.
-/
def Sampler.interleave {m : Type w → Type w'}
    {spec₁ spec₂ : TypeTree.{w}}
    (schedulerSampler : m (ULift.{w, 0} Bool))
    (sampler₁ : Sampler m spec₁)
    (sampler₂ : Sampler m spec₂) :
    Sampler m (TypeTree.node (ULift.{w, 0} Bool) fun
      | ⟨true⟩ => spec₁
      | ⟨false⟩ => spec₂) :=
  ⟨schedulerSampler, fun
    | ⟨true⟩ => sampler₁
    | ⟨false⟩ => sampler₂⟩

/-- The interleaving sampler has the scheduler at its root and the selected
component sampler in each branch. This equation supports evaluation through
ordinary imports. -/
theorem Sampler.interleave_eq {m : Type w → Type w'}
    {spec₁ spec₂ : TypeTree.{w}}
    (schedulerSampler : m (ULift.{w, 0} Bool))
    (sampler₁ : Sampler m spec₁) (sampler₂ : Sampler m spec₂) :
    Sampler.interleave schedulerSampler sampler₁ sampler₂ =
      ⟨schedulerSampler, fun
        | ⟨true⟩ => sampler₁
        | ⟨false⟩ => sampler₂⟩ := by
  rfl

end TypeTree

end Interaction
