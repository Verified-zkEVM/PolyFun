/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Basic.Replicate
public import PolyFun.PFunctor.Free.Displayed.StateChain

/-!
# State-indexed dependent chains (`TypeTree.stateChain`)

A state chain composes `n` stages of interaction that thread a state. At stage `i`, with current
state `s : Stage i`, the interaction is `spec i s`. After the stage completes with path `tr`, the
state advances to `advance i s tr : Stage (i + 1)`. Path operations, decorations and strategy
composition follow the same stages. The output family of strategy composition is
`PFunctor.FreeM.Path.StateChainFamily`, defined in
`PolyFun/PFunctor/Free/Displayed/StateChain.lean`.

`TypeTree.replicate` uses a trivial state and the same tree at every stage
(`TypeTree.replicate_eq_stateChain`). For
the chain API without an external state type, which keeps the continuation inside the chain, see
`TypeTree.Chain` in `PolyFun/Interaction/Basic/Chain.lean`.

## Main definitions

* `Interaction.TypeTree.stateChain`: the `n`-stage state-indexed composition of type trees.
* `Interaction.TypeTree.Path.stateChain`: the telescope of per-stage paths, in which each stage's
  path selects the next state.
* `Interaction.TypeTree.Path.stateChainJoin`, `Interaction.TypeTree.Path.stateChainUnjoin`:
  flatten a telescope of paths into one path of the chain, and decompose it back.
* `Interaction.TypeTree.Path.stateChainLiftJoin`: lift a family on telescopes to a family on
  chain paths, using `PFunctor.FreeM.Path.LiftAppend` at each stage.
* `Interaction.TypeTree.Decoration.stateChain`, `Interaction.TypeTree.Decoration.Over.stateChain`:
  decorations along a state chain.
* `Interaction.TypeTree.Strategy.stateChainComp`: compose per-stage strategies along a state
  chain.

## Main statements

* `Interaction.TypeTree.replicate_eq_stateChain`: `replicate` is a state chain with trivial
  state.
* `Interaction.TypeTree.Path.stateChainUnjoin_stateChainJoin`,
  `Interaction.TypeTree.Path.stateChainJoin_stateChainUnjoin`: joining and unjoining are inverse.
-/

public section

universe u v w

namespace Interaction
namespace TypeTree

/-- `n`-stage dependent composition: run `spec i s`, then advance to state
`advance i s tr` and repeat for `n` total stages. -/
abbrev stateChain (Stage : Nat → Type u) (spec : (i : Nat) → Stage i → TypeTree)
    (advance : (i : Nat) → (s : Stage i) → Path (spec i s) → Stage (i + 1)) :
    (n : Nat) → (i : Nat) → Stage i → TypeTree :=
  PFunctor.FreeM.stateChain (P := TypeTree.basePFunctor) (α := PUnit.{u+1})
    PUnit.unit Stage spec advance

@[grind =]
theorem stateChain_zero (Stage : Nat → Type u) (spec : (i : Nat) → Stage i → TypeTree)
    (advance : (i : Nat) → (s : Stage i) → Path (spec i s) → Stage (i + 1))
    (i : Nat) (s : Stage i) :
    PFunctor.FreeM.stateChain PUnit.unit Stage spec advance 0 i s = TypeTree.done := rfl

theorem stateChain_succ (Stage : Nat → Type u) (spec : (i : Nat) → Stage i → TypeTree)
    (advance : (i : Nat) → (s : Stage i) → Path (spec i s) → Stage (i + 1))
    (n : Nat) (i : Nat) (s : Stage i) :
    PFunctor.FreeM.stateChain PUnit.unit Stage spec advance (n + 1) i s =
      (spec i s).append
        (fun tr =>
          PFunctor.FreeM.stateChain PUnit.unit Stage spec advance n (i + 1)
            (advance i s tr)) :=
  rfl

/-- `replicate` is `stateChain` with trivial state `PUnit`. -/
theorem replicate_eq_stateChain (spec : TypeTree) (n : Nat) (i : Nat) :
    spec.replicate n = PFunctor.FreeM.stateChain PUnit.unit (fun _ => PUnit) (fun _ _ => spec)
      (fun _ _ _ => ⟨⟩) n i ⟨⟩ := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact congrArg spec.append (funext fun _ => ih (i + 1))

/-- Decompose a `(n+1)`-stage state chain path into the first-stage path and
the remainder. Specialization of `PFunctor.FreeM.Path.split` to the state chain structure. -/
def Path.stateChainSplit {Stage : Nat → Type u} {spec : (i : Nat) → Stage i → TypeTree}
    {advance : (i : Nat) → (s : Stage i) → Path (spec i s) → Stage (i + 1)}
    (n : Nat) (i : Nat) (s : Stage i) :
    Path (PFunctor.FreeM.stateChain PUnit.unit Stage spec advance (n + 1) i s) →
    (tr₁ : Path (spec i s)) ×
      Path
        (PFunctor.FreeM.stateChain PUnit.unit Stage spec advance n (i + 1)
          (advance i s tr₁)) :=
  PFunctor.FreeM.Path.split (spec i s)
    (fun tr => PFunctor.FreeM.stateChain PUnit.unit Stage spec advance n (i + 1) (advance i s tr))

/-- Combine a first-stage path with a remainder state chain path into a
`(n+1)`-stage state chain path. Specialization of `PFunctor.FreeM.Path.append` to
state chains. -/
def Path.stateChainAppend {Stage : Nat → Type u} {spec : (i : Nat) → Stage i → TypeTree}
    {advance : (i : Nat) → (s : Stage i) → Path (spec i s) → Stage (i + 1)}
    (n : Nat) (i : Nat) (s : Stage i)
    (tr₁ : Path (spec i s))
    (tr₂ : Path
      (PFunctor.FreeM.stateChain PUnit.unit Stage spec advance n (i + 1)
        (advance i s tr₁))) :
    Path (PFunctor.FreeM.stateChain PUnit.unit Stage spec advance (n + 1) i s) :=
  PFunctor.FreeM.Path.append (spec i s)
    (fun tr =>
      PFunctor.FreeM.stateChain PUnit.unit Stage spec advance n (i + 1) (advance i s tr))
    tr₁ tr₂

/-- Splitting after appending at the state chain level recovers the components. -/
@[simp, grind =]
theorem Path.stateChainSplit_stateChainAppend
    {Stage : Nat → Type u} {spec : (i : Nat) → Stage i → TypeTree}
    {advance : (i : Nat) → (s : Stage i) → Path (spec i s) → Stage (i + 1)}
    (n : Nat) (i : Nat) (s : Stage i)
    (tr₁ : Path (spec i s))
    (tr₂ : Path
      (PFunctor.FreeM.stateChain PUnit.unit Stage spec advance n (i + 1)
        (advance i s tr₁))) :
    Path.stateChainSplit n i s (Path.stateChainAppend n i s tr₁ tr₂) = ⟨tr₁, tr₂⟩ :=
  PFunctor.FreeM.Path.split_append _ _ _ _

/-! ## N-ary path operations -/

/-- Dependent telescope of per-stage paths: a sequence of individual-stage
paths where each stage determines the next via `advance`. Mirrors `TypeTree.stateChain`
at the path level. -/
@[expose]
def Path.stateChain (Stage : Nat → Type u) (spec : (i : Nat) → Stage i → TypeTree)
    (advance : (i : Nat) → (s : Stage i) → Path (spec i s) → Stage (i + 1)) :
    (n : Nat) → (i : Nat) → (s : Stage i) → Type u
  | 0, _, _ => PUnit
  | n + 1, i, s =>
      (tr : Path (spec i s)) ×
        Path.stateChain Stage spec advance n (i + 1) (advance i s tr)

/-- Flatten a path telescope into the combined state chain path,
concatenating each per-stage path via `Path.stateChainAppend`.
The n-ary analog of `PFunctor.FreeM.Path.append`, mirroring `List.join`. -/
def Path.stateChainJoin (Stage : Nat → Type u) (spec : (i : Nat) → Stage i → TypeTree)
    (advance : (i : Nat) → (s : Stage i) → Path (spec i s) → Stage (i + 1)) :
    (n : Nat) → (i : Nat) → (s : Stage i) →
    Path.stateChain Stage spec advance n i s →
    Path (PFunctor.FreeM.stateChain PUnit.unit Stage spec advance n i s)
  | 0, _, _, _ => ⟨⟩
  | n + 1, i, s, ⟨tr₁, rest⟩ =>
      Path.stateChainAppend n i s tr₁
        (Path.stateChainJoin Stage spec advance n (i + 1) (advance i s tr₁) rest)

/-- Decompose a combined state chain path into a telescope of per-stage
paths. Inverse of `Path.stateChainJoin`. -/
def Path.stateChainUnjoin (Stage : Nat → Type u) (spec : (i : Nat) → Stage i → TypeTree)
    (advance : (i : Nat) → (s : Stage i) → Path (spec i s) → Stage (i + 1)) :
    (n : Nat) → (i : Nat) → (s : Stage i) →
    Path (PFunctor.FreeM.stateChain PUnit.unit Stage spec advance n i s) →
    Path.stateChain Stage spec advance n i s
  | 0, _, _, _ => ⟨⟩
  | n + 1, i, s, tr =>
      let ⟨tr₁, trRest⟩ := Path.stateChainSplit n i s tr
      ⟨tr₁, Path.stateChainUnjoin Stage spec advance n (i + 1) (advance i s tr₁) trRest⟩

/-- `stateChainUnjoin` after `stateChainJoin` is the identity on telescope paths. -/
@[simp]
theorem Path.stateChainUnjoin_stateChainJoin
    {Stage : Nat → Type u} {spec : (i : Nat) → Stage i → TypeTree}
    {advance : (i : Nat) → (s : Stage i) → Path (spec i s) → Stage (i + 1)} :
    (n : Nat) → (i : Nat) → (s : Stage i) →
    (trs : Path.stateChain Stage spec advance n i s) →
    Path.stateChainUnjoin Stage spec advance n i s
      (Path.stateChainJoin Stage spec advance n i s trs) = trs
  | 0, _, _, ⟨⟩ => rfl
  | n + 1, i, s, ⟨tr₁, rest⟩ => by
      dsimp only [stateChainJoin, stateChainUnjoin]
      rw [stateChainSplit_stateChainAppend]
      exact congrArg (Sigma.mk tr₁) (stateChainUnjoin_stateChainJoin n _ _ rest)

@[deprecated (since := "2026-12-23")]
alias Path.stateChainUnjoin_join := Path.stateChainUnjoin_stateChainJoin

/-- `stateChainJoin` after `stateChainUnjoin` is the identity on combined state chain
paths. -/
@[simp]
theorem Path.stateChainJoin_stateChainUnjoin
    {Stage : Nat → Type u} {spec : (i : Nat) → Stage i → TypeTree}
    {advance : (i : Nat) → (s : Stage i) → Path (spec i s) → Stage (i + 1)} :
    (n : Nat) → (i : Nat) → (s : Stage i) →
    (tr : Path (PFunctor.FreeM.stateChain PUnit.unit Stage spec advance n i s)) →
    Path.stateChainJoin Stage spec advance n i s
      (Path.stateChainUnjoin Stage spec advance n i s tr) = tr
  | 0, _, _, ⟨⟩ => rfl
  | n + 1, i, s, tr => by
      dsimp only [Path.stateChainUnjoin, Path.stateChainJoin]
      rw [stateChainJoin_stateChainUnjoin n (i + 1)]
      exact PFunctor.FreeM.Path.append_split _ _ tr

@[deprecated (since := "2026-12-23")]
alias Path.stateChainJoin_unjoin := Path.stateChainJoin_stateChainUnjoin

/-- Lift a family indexed by the path telescope to a family on the combined
state chain path. Uses `PFunctor.FreeM.Path.LiftAppend` at each stage. Rewriting with
`PFunctor.FreeM.Path.liftAppend_append` at each stage turns
`stateChainLiftJoin ... F (stateChainJoin ... trs)` into `F trs`. -/
def Path.stateChainLiftJoin (Stage : Nat → Type u) (spec : (i : Nat) → Stage i → TypeTree)
    (advance : (i : Nat) → (s : Stage i) → Path (spec i s) → Stage (i + 1)) :
    (n : Nat) → (i : Nat) → (s : Stage i) →
    (Path.stateChain Stage spec advance n i s → Type u) →
    Path (PFunctor.FreeM.stateChain PUnit.unit Stage spec advance n i s) → Type u
  | 0, _, _, F, _ => F ⟨⟩
  | n + 1, i, s, F, tr =>
      PFunctor.FreeM.Path.LiftAppend (spec i s)
        (fun tr₁ =>
          PFunctor.FreeM.stateChain PUnit.unit Stage spec advance n (i + 1)
            (advance i s tr₁))
        (fun tr₁ trRest =>
          Path.stateChainLiftJoin Stage spec advance n (i + 1) (advance i s tr₁)
            (fun rest => F ⟨tr₁, rest⟩) trRest)
        tr

variable {S : Type u → Type v} {L : Type u → Type v} {F : ∀ X, L X → Type w}

/-- Per-node labels along a state chain: at each stage, use `deco i s`. -/
abbrev Decoration.stateChain {S : Type u → Type v}
    {Stage : Nat → Type u} {spec : (i : Nat) → Stage i → TypeTree}
    {advance : (i : Nat) → (s : Stage i) → Path (spec i s) → Stage (i + 1)}
    (deco : (i : Nat) → (s : Stage i) → Decoration S (spec i s)) :
    (n : Nat) → (i : Nat) → (s : Stage i) →
    Decoration S (PFunctor.FreeM.stateChain PUnit.unit Stage spec advance n i s) :=
  PFunctor.FreeM.Displayed.Decoration.stateChain
    (P := TypeTree.basePFunctor) (α := PUnit.{u+1}) (a := PUnit.unit)
    (advance := advance) deco

/-- Dependent decoration layer along a state chain, fibered over
`Decoration.stateChain`. -/
abbrev Decoration.Over.stateChain {L : Type u → Type v} {F : ∀ X, L X → Type w}
    {Stage : Nat → Type u} {spec : (i : Nat) → Stage i → TypeTree}
    {advance : (i : Nat) → (s : Stage i) → Path (spec i s) → Stage (i + 1)}
    {deco : (i : Nat) → (s : Stage i) → Decoration L (spec i s)}
    (rDeco : (i : Nat) → (s : Stage i) → Decoration.Over F (spec i s) (deco i s)) :
    (n : Nat) → (i : Nat) → (s : Stage i) →
    Decoration.Over F (PFunctor.FreeM.stateChain PUnit.unit Stage spec advance n i s)
      (Decoration.stateChain deco n i s) :=
  PFunctor.FreeM.Displayed.Decoration.Over.stateChain
    (P := TypeTree.basePFunctor) (α := PUnit.{u+1}) (a := PUnit.unit)
    (advance := advance) rDeco

/-- `Over.map` commutes with `Over.stateChain`. -/
theorem Decoration.Over.map_stateChain {L : Type u → Type v} {F G : ∀ X, L X → Type w}
    (η : ∀ X l, F X l → G X l)
    {Stage : Nat → Type u} {spec : (i : Nat) → Stage i → TypeTree}
    {advance : (i : Nat) → (s : Stage i) → Path (spec i s) → Stage (i + 1)}
    {deco : (i : Nat) → (s : Stage i) → Decoration L (spec i s)}
    (rDeco : (i : Nat) → (s : Stage i) → Decoration.Over F (spec i s) (deco i s))
    (n : Nat) (i : Nat) (s : Stage i) :
    Decoration.Over.map η (PFunctor.FreeM.stateChain PUnit.unit Stage spec advance n i s)
        (Decoration.stateChain deco n i s) (Decoration.Over.stateChain rDeco n i s) =
      Decoration.Over.stateChain (fun j t => Decoration.Over.map η (spec j t) (deco j t)
        (rDeco j t)) n i s :=
  PFunctor.FreeM.Displayed.Decoration.Over.map_stateChain
    (P := TypeTree.basePFunctor) (α := PUnit.{u+1}) η rDeco n i s

/-! ## State chain families

The output family of state chain composition is the substrate's
`PFunctor.FreeM.Path.StateChainFamily` at the leaf `PUnit.unit`. It threads a per-stage family
through `PFunctor.FreeM.Path.LiftAppend` at each step. On a path built by
`PFunctor.FreeM.Path.append`, `PFunctor.FreeM.Path.liftAppend_append` reduces it to the
per-stage family. -/

/-! ## Strategy composition along state chains -/

variable {m : Type u → Type u}

/-- Compose per-stage strategies along a state chain. At each stage, the step function
transforms `Family i s` into a strategy whose output is `Family (i+1) (advance i s tr)`.
The full state chain output is `PFunctor.FreeM.Path.StateChainFamily Family`. -/
def Strategy.stateChainComp {m : Type u → Type u} [Monad m]
    {Stage : Nat → Type u} {spec : (i : Nat) → Stage i → TypeTree}
    {advance : (i : Nat) → (s : Stage i) → Path (spec i s) → Stage (i + 1)}
    {Family : (i : Nat) → Stage i → Type u}
    (step : (i : Nat) → (s : Stage i) → Family i s →
      m (Strategy.Plain m (spec i s) (fun tr => Family (i + 1) (advance i s tr)))) :
    (n : Nat) → (i : Nat) → (s : Stage i) → Family i s →
    m (Strategy.Plain m (PFunctor.FreeM.stateChain PUnit.unit Stage spec advance n i s)
      (_root_.PFunctor.FreeM.Path.StateChainFamily Family n i s))
  | 0, _, _, a => pure a
  | n + 1, i, s, a => do
    let strat ← step i s a
    Strategy.comp (spec i s)
      (fun tr => PFunctor.FreeM.stateChain PUnit.unit Stage spec advance n (i + 1) (advance i s tr))
      strat (fun tr mid => stateChainComp step n (i + 1) (advance i s tr) mid)

end TypeTree
end Interaction
