/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

-- import all: unfolds `monadic`, `syntaxOver`
import all PolyFun.Interaction.Basic.Ownership
-- import all: unfolds `StrategyOver`, `mapOutput`, `map`, `mapContext`
import all PolyFun.Interaction.Basic.StrategyOver
-- import all: unfolds `withMonads`
import all PolyFun.Interaction.TwoParty.Decoration
-- import all: unfolds `counterpart`, `paired`, `pairedMonadic`, `toCounterpartHom`
import all PolyFun.Interaction.TwoParty.Syntax
public import PolyFun.Interaction.Basic.Decoration
public import PolyFun.Interaction.Basic.Interaction
public import PolyFun.Interaction.Basic.MonadDecoration
public import PolyFun.Interaction.Basic.Ownership
public import PolyFun.Interaction.Basic.Shape
public import PolyFun.Interaction.Basic.Syntax
public import PolyFun.Interaction.Basic.TypeTree
public import PolyFun.Interaction.TwoParty.Decoration
public import PolyFun.Interaction.TwoParty.Syntax

/-!
# Role-dependent strategies and counterparts

This file specializes `StrategyOver` to role-decorated interaction trees. The focal strategy is
the `Participant.focal` fiber of `SyntaxOver.TwoParty.pairedTypeTree`: at nodes it owns, it
gives an effectful move together with a continuation, and at other nodes it responds to the
counterpart's move. The counterpart is the `Participant.counterpart` fiber of the same syntax.
`TwoParty.run` executes a focal strategy against a counterpart.

The monadic variants add a `TypeTree.MonadDecoration`, so each node can use the effect
recorded in the decoration instead of one ambient monad. The same role decoration still
determines which participant owns each move.

The file also defines a public-coin counterpart. An executable counterpart samples a receiver
move together with its continuation as one opaque action.
`SyntaxOver.TwoParty.PublicCoinCounterpart.counterpart` gives the sampler and the
challenge-indexed continuation separately:

- `sample : m X`: how the next public challenge is chosen;
- `next : (x : X) → ...`: how the rest of the counterpart depends on that challenge.

This structure supports replay against a prescribed public path, while execution stays in the
ordinary two-party model.

## Main definitions

* `Interaction.SyntaxOver.TwoParty.pairedTypeTree`: two-party syntax on plain type trees with
  one monad `m`.
* `Interaction.InteractionOver.TwoParty.pairedTypeTree`: its one-step execution law.
* `Interaction.TwoParty.run`: run a focal strategy against a counterpart and return the path
  with both outputs.
* `Interaction.SyntaxOver.TwoParty.Focal.monadicTypeTree`,
  `Interaction.SyntaxOver.TwoParty.Counterpart.monadicTypeTree`: one-participant syntax with a
  monad at each node.
* `Interaction.StrategyOver.TwoParty.Focal.toConstantMonads`,
  `Interaction.StrategyOver.TwoParty.Focal.ofConstantMonads`: move between single-monad
  strategies and strategies over a constant monad decoration.
* `Interaction.StrategyOver.TwoParty.Focal.mapMonadDecoration`,
  `Interaction.StrategyOver.TwoParty.Counterpart.mapMonadDecoration`: change the node monads
  along a nodewise monad homomorphism.
* `Interaction.TwoParty.PublicCoinCounterpart.counterpartSyntax`: public-coin counterpart
  syntax on plain type trees.
* `Interaction.TwoParty.PublicCoinCounterpart.toCounterpart`: forget the public-coin
  factorization and get an executable counterpart.
* `Interaction.TwoParty.PublicCoinCounterpart.replay`: follow a prescribed path through a
  public-coin counterpart.

## Main statements

* `Interaction.TwoParty.run_done`, `Interaction.TwoParty.run_sender`,
  `Interaction.TwoParty.run_receiver`: the computation rules of `run`.
* `Interaction.TwoParty.run_mapOutput_mapOutput`: mapping both outputs before a run is the same
  as mapping the result after it.
-/

public section

universe u

namespace Interaction
open PFunctor.FreeM.Displayed (Decoration)
namespace TwoParty

variable {m : Type u → Type u}
open TwoParty

/- Lean 4.33 compares assigned metavariable types at implicit transparency;
the runner lemmas below rewrite through the strategy family and the generic
runner there. `implicit_reducible` (unlike `reducible`) stays invisible to
simp validation and instance search. -/
attribute [local implicit_reducible] InteractionOver.runTypeTree

/-- The ordinary paired two-party local syntax specialized to plain type trees,
using the identity lens on `TypeTree.basePFunctor` and roles as node metadata. -/
@[expose, implicit_reducible]
def _root_.Interaction.SyntaxOver.TwoParty.pairedTypeTree (m : Type u → Type u) :
    SyntaxOver
      (PFunctor.Lens.id TypeTree.basePFunctor) Participant.{u} (fun _ => Role) :=
  SyntaxOver.TwoParty.paired (PFunctor.Lens.id TypeTree.basePFunctor) m

@[simp]
theorem _root_.Interaction.SyntaxOver.TwoParty.pairedTypeTree_focal_sender
    (m : Type u → Type u) (X : Type u) (Cont : X → Type u) :
    (SyntaxOver.TwoParty.pairedTypeTree m).Node Participant.focal X Role.sender Cont =
      m ((x : X) × Cont x) :=
  rfl

@[simp]
theorem _root_.Interaction.SyntaxOver.TwoParty.pairedTypeTree_focal_receiver
    (m : Type u → Type u) (X : Type u) (Cont : X → Type u) :
    (SyntaxOver.TwoParty.pairedTypeTree m).Node Participant.focal X Role.receiver Cont =
      ((x : X) → m (Cont x)) :=
  rfl

@[simp]
theorem _root_.Interaction.SyntaxOver.TwoParty.pairedTypeTree_counterpart_sender
    (m : Type u → Type u) (X : Type u) (Cont : X → Type u) :
    (SyntaxOver.TwoParty.pairedTypeTree m).Node Participant.counterpart X Role.sender Cont =
      ((x : X) → m (Cont x)) :=
  rfl

@[simp]
theorem _root_.Interaction.SyntaxOver.TwoParty.pairedTypeTree_counterpart_receiver
    (m : Type u → Type u) (X : Type u) (Cont : X → Type u) :
    (SyntaxOver.TwoParty.pairedTypeTree m).Node Participant.counterpart X Role.receiver Cont =
      m ((x : X) × Cont x) :=
  rfl

theorem _root_.Interaction.SyntaxOver.TwoParty.pairedTypeTree_eq_ownerBased
    (m : Type u → Type u) :
    SyntaxOver.TwoParty.pairedTypeTree m =
      TypeTree.Ownership.syntaxOver
        (fun role agent => typeTreePerspective role agent)
        (fun {X} _role _agent =>
          { own := fun Cont => m ((x : X) × Cont x)
            other := fun Cont => (x : X) → m (Cont x) }) := by
  apply congrArg Interaction.SyntaxOver.mk
  funext agent X role Cont
  cases agent <;> cases role <;>
        simp [PFunctor.Lens.id, TypeTree.Ownership.LocalView.node, perspective, typeTreePerspective]

/-- Functorial shape for the ordinary paired two-party syntax over plain type trees. -/
@[expose, implicit_reducible]
def _root_.Interaction.ShapeOver.TwoParty.pairedTypeTree (m : Type u → Type u) [Functor m] :
    ShapeOver
      (PFunctor.Lens.id TypeTree.basePFunctor) Participant.{u} (fun _ => Role) :=
  ShapeOver.TwoParty.paired (PFunctor.Lens.id TypeTree.basePFunctor) m

/-- Local execution law for the two participants of `SyntaxOver.TwoParty.pairedTypeTree`.

At a sender node, the focal participant supplies the move and continuation,
while the counterpart observes that move. At a receiver node, the counterpart
supplies the move and continuation, while the focal participant observes it.
Together with `InteractionOver.run`, this is the canonical whole-protocol runner
for two-party role-decorated strategies.
-/
@[expose, implicit_reducible]
def _root_.Interaction.InteractionOver.TwoParty.pairedTypeTree (m : Type u → Type u) [Monad m] :
    InteractionOver
      (PFunctor.Lens.id TypeTree.basePFunctor) Participant.{u} (fun _ => Role)
      (SyntaxOver.TwoParty.pairedTypeTree m) m :=
  InteractionOver.TwoParty.paired (PFunctor.Lens.id TypeTree.basePFunctor) m

/-- The paired role/monad two-party local syntax specialized to plain type trees,
using the identity lens on `TypeTree.basePFunctor` and `RolePairedMonadContext`
as node metadata. -/
@[expose]
def _root_.Interaction.SyntaxOver.TwoParty.pairedMonadicTypeTree :
    SyntaxOver
      (PFunctor.Lens.id TypeTree.basePFunctor) Participant.{u} RolePairedMonadContext :=
  SyntaxOver.TwoParty.pairedMonadic (PFunctor.Lens.id TypeTree.basePFunctor)

/-- Functorial shape for paired role/monad two-party syntax over plain type trees. -/
@[expose]
def _root_.Interaction.ShapeOver.TwoParty.pairedMonadicTypeTree :
    ShapeOver
      (PFunctor.Lens.id TypeTree.basePFunctor) Participant.{u} RolePairedMonadContext :=
  ShapeOver.TwoParty.pairedMonadic (PFunctor.Lens.id TypeTree.basePFunctor)

/--
One-participant syntax for the focal side of a role-decorated tree with
per-node monads.

At sender nodes the focal participant owns the move and returns a message
together with the continuation in the node monad. At receiver nodes it observes
the counterpart's message and returns the continuation in the node monad.
-/
@[expose]
def _root_.Interaction.SyntaxOver.TwoParty.Focal.monadicTypeTree :
    SyntaxOver
      (PFunctor.Lens.id TypeTree.basePFunctor) PUnit RoleMonadContext :=
  SyntaxOver.comap RoleMonadContext.diagonal
    (SyntaxOver.forAgent SyntaxOver.TwoParty.pairedMonadicTypeTree
      (Participant.focal : Participant.{u}))

/--
Functorial shape for the focal side of a role-decorated tree with per-node
monads.

The local node syntax is `SyntaxOver.TwoParty.Focal.monadicTypeTree`; the map operation transports
only recursive continuations, leaving the role, node monad, and selected move
unchanged.
-/
@[expose]
def _root_.Interaction.ShapeOver.TwoParty.Focal.monadicTypeTree :
    ShapeOver
      (PFunctor.Lens.id TypeTree.basePFunctor) PUnit RoleMonadContext :=
  ShapeOver.comap RoleMonadContext.diagonal
    (ShapeOver.forAgent ShapeOver.TwoParty.pairedMonadicTypeTree
      (Participant.focal : Participant.{u}))

/--
One-participant syntax for the counterpart side of a role-decorated tree with
per-node monads.

At sender nodes the counterpart observes the focal participant's move. At
receiver nodes it owns the move and returns a message together with the
continuation in the node monad.
-/
@[expose]
def _root_.Interaction.SyntaxOver.TwoParty.Counterpart.monadicTypeTree :
    SyntaxOver
      (PFunctor.Lens.id TypeTree.basePFunctor) PUnit RoleMonadContext :=
  SyntaxOver.comap RoleMonadContext.diagonal
    (SyntaxOver.forAgent SyntaxOver.TwoParty.pairedMonadicTypeTree
      (Participant.counterpart : Participant.{u}))

/--
Functorial shape for the counterpart side of a role-decorated tree with
per-node monads.

The local node syntax is `SyntaxOver.TwoParty.Counterpart.monadicTypeTree`; the map operation
transports only recursive continuations, preserving the role, node monad, and
message/challenge choice.
-/
@[expose]
def _root_.Interaction.ShapeOver.TwoParty.Counterpart.monadicTypeTree :
    ShapeOver
      (PFunctor.Lens.id TypeTree.basePFunctor) PUnit RoleMonadContext :=
  ShapeOver.comap RoleMonadContext.diagonal
    (ShapeOver.forAgent ShapeOver.TwoParty.pairedMonadicTypeTree
      (Participant.counterpart : Participant.{u}))

theorem _root_.Interaction.SyntaxOver.TwoParty.pairedMonadicTypeTree_eq_ownerBased :
    SyntaxOver.TwoParty.pairedMonadicTypeTree =
      TypeTree.Ownership.syntaxOver
        (fun γ agent => typeTreePerspective γ.1 agent) (fun {X} γ agent =>
          match agent, γ with
          | .focal, ⟨_, ⟨bmP, _⟩⟩ => TypeTree.Ownership.LocalView.monadic bmP X
          | .counterpart, ⟨_, ⟨_, bmC⟩⟩ => TypeTree.Ownership.LocalView.monadic bmC X) := by
  apply congrArg Interaction.SyntaxOver.mk
  funext agent X γ Cont
  cases agent <;> cases γ with
      | mk role bms =>
          cases role <;>
            simp [PFunctor.Lens.id, TypeTree.Ownership.LocalView.node, perspective,
              typeTreePerspective, TypeTree.Ownership.LocalView.monadic]

/-- Functorial output map for role-dependent strategies. -/
@[implicit_reducible]
def _root_.Interaction.StrategyOver.TwoParty.Focal.mapOutput {m : Type u → Type u} [Functor m] :
    {spec : TypeTree.{u}} → {roles : RoleDecoration spec} →
    {A B : PFunctor.FreeM.Path spec → Type u} →
    (∀ tr, A tr → B tr) →
      StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal spec roles A →
      StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal spec roles B :=
    fun {spec} {roles} {A} {B} f =>
    ShapeOver.mapOutput (ShapeOver.TwoParty.pairedTypeTree m)
      (agent := Participant.focal)
      (spec := spec)
      (ctxs := roles)
      (A := A) (B := B)
      f

/-- Pointwise identity on outputs is the identity on role-dependent strategies. -/
@[simp]
theorem _root_.Interaction.StrategyOver.TwoParty.Focal.mapOutput_id
    {m : Type u → Type u} [Functor m] [LawfulFunctor m]
    {spec : TypeTree} {roles : RoleDecoration spec} {A : PFunctor.FreeM.Path spec → Type u}
    (σ : StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal spec roles A) :
    StrategyOver.TwoParty.Focal.mapOutput (fun _ x => x) σ = σ := by
  match spec, roles with
  | .done, roles =>
      cases roles
      rfl
  | .node X rest, ⟨.sender, rRest⟩ =>
      let F :
          ((x : X) × StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal
            (rest x) (rRest x) (fun p => A ⟨x, p⟩)) →
          ((x : X) × StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal
            (rest x) (rRest x) (fun p => A ⟨x, p⟩)) :=
        fun xc => ⟨xc.1,
          StrategyOver.TwoParty.Focal.mapOutput
            (fun (p : PFunctor.FreeM.Path (rest xc.1)) (y : A ⟨xc.1, p⟩) => y) xc.2⟩
      have hpair : F = id := by
        funext xc
        cases xc with
        | mk x σ' =>
            simp only [F]
            have h :
                StrategyOver.TwoParty.Focal.mapOutput
                  (fun (p : PFunctor.FreeM.Path (rest x)) (y : A ⟨x, p⟩) => y) σ' = σ' := by
              simpa using
                (@StrategyOver.TwoParty.Focal.mapOutput_id m _ _
                  (rest x) (rRest x) (fun p => A ⟨x, p⟩) σ')
            exact Sigma.ext rfl (heq_of_eq h)
      simp only [StrategyOver.TwoParty.Focal.mapOutput, ShapeOver.mapOutput,
        ShapeOver.TwoParty.pairedTypeTree, ShapeOver.TwoParty.paired, PFunctor.Lens.id]
      change F <$> σ = σ
      simp_all
  | .node _ rest, ⟨.receiver, rRest⟩ =>
      funext x
      have hid : ∀ s : StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal
            (rest x) (rRest x) (fun p => A ⟨x, p⟩),
          StrategyOver.TwoParty.Focal.mapOutput
            (fun (p : PFunctor.FreeM.Path (rest x)) (y : A ⟨x, p⟩) => y) s = s :=
        fun s =>
          @StrategyOver.TwoParty.Focal.mapOutput_id m _ _
            (rest x) (rRest x) (fun p => A ⟨x, p⟩) s
      simp only [StrategyOver.TwoParty.Focal.mapOutput, ShapeOver.mapOutput,
        ShapeOver.TwoParty.pairedTypeTree, ShapeOver.TwoParty.paired, PFunctor.Lens.id]
      calc (StrategyOver.TwoParty.Focal.mapOutput
              (fun (p : PFunctor.FreeM.Path (rest x)) (y : A ⟨x, p⟩) => y) ·) <$> σ x
          = id <$> σ x := by congr 1; funext s; exact hid s
        _ = σ x := LawfulFunctor.id_map (σ x)

/-- Functorial output map for counterparts. -/
@[implicit_reducible]
def _root_.Interaction.StrategyOver.TwoParty.Counterpart.mapOutput
    {m : Type u → Type u} [Functor m] :
    {spec : TypeTree.{u}} → {roles : RoleDecoration spec} →
    {A B : PFunctor.FreeM.Path spec → Type u} →
    (∀ tr, A tr → B tr) →
      StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart spec roles A →
      StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart spec roles B :=
    fun {spec} {roles} {A} {B} f =>
    ShapeOver.mapOutput (ShapeOver.TwoParty.pairedTypeTree m)
      (agent := Participant.counterpart)
      (spec := spec)
      (ctxs := roles)
      (A := A) (B := B)
      f

namespace PublicCoinCounterpart

/-- Counterpart syntax with replayable public-coin receiver nodes.

An ordinary `StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart`
represents a receiver node as one opaque monadic action that returns both the sampled challenge
and the continuation. That shape suits execution, but it does not support Fiat-Shamir on the
counterpart side: given a prescribed challenge `x`, the continuation for `x` cannot be recovered
unless the syntax gives it separately.

`SyntaxOver.TwoParty.PublicCoinCounterpart.counterpart` factors each receiver node into:
- `sample : m X`: how the counterpart samples the next public challenge;
- `next : (x : X) → ...`: how the rest of the counterpart depends on that challenge.

This is the extra structure needed to replay a prescribed path through the counterpart. -/
@[expose]
def counterpartSyntax (m : Type u → Type u) :
    SyntaxOver
      (PFunctor.Lens.id TypeTree.basePFunctor) PUnit (fun _ => Role) :=
  SyntaxOver.TwoParty.PublicCoinCounterpart.counterpart (PFunctor.Lens.id TypeTree.basePFunctor) m

/--
Local syntax-forgetting map from replayable public-coin counterparts to
ordinary executable counterparts.

At sender nodes the translated continuation is returned with `pure`. At receiver nodes
the ordinary monadic action samples a challenge and returns its translated continuation.
-/
def toCounterpartHom {m : Type u → Type u} [Monad m] :
    StrategyOver.Hom (counterpartSyntax m) PUnit.unit
      (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart :=
  StrategyOver.TwoParty.PublicCoinCounterpart.toCounterpartHom
    (PFunctor.Lens.id TypeTree.basePFunctor)

/-- Functorial output map for public-coin counterparts. The challenge samplers
are unchanged; only the terminal output carried by continuations is mapped. -/
def mapOutput {m : Type u → Type u} :
    {spec : TypeTree.{u}} → {roles : RoleDecoration spec} →
    {A B : PFunctor.FreeM.Path spec → Type u} →
    (∀ tr, A tr → B tr) →
    StrategyOver (counterpartSyntax m) PUnit.unit spec roles A →
    StrategyOver (counterpartSyntax m) PUnit.unit spec roles B :=
  fun {spec} {roles} {A} {B} f =>
    ShapeOver.mapOutput
      (ShapeOver.TwoParty.PublicCoinCounterpart.counterpart
        (PFunctor.Lens.id TypeTree.basePFunctor) m)
      (agent := PUnit.unit) (spec := spec) roles
      (A := A) (B := B) f

/-- Forget the public-coin factorization and recover the ordinary executable
counterpart. -/
def toCounterpart {m : Type u → Type u} [Monad m] :
    {spec : TypeTree.{u}} → {roles : RoleDecoration spec} →
    {Output : PFunctor.FreeM.Path spec → Type u} →
    StrategyOver (counterpartSyntax m) PUnit.unit spec roles Output →
    StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart spec roles Output :=
    fun {spec} {roles} {Output} =>
      StrategyOver.map toCounterpartHom
        (spec := spec) (ctxs := roles)
        (A := Output) (B := Output) (fun _ out => out)

/-- Replay a prescribed path through a public-coin counterpart. Sender
messages are read from the path; receiver samplers are ignored and the
stored continuation family is followed at the recorded challenge. -/
@[expose]
def replay {m : Type u → Type u} :
    {spec : TypeTree.{u}} → {roles : RoleDecoration spec} →
    {Output : PFunctor.FreeM.Path spec → Type u} →
    StrategyOver (counterpartSyntax m) PUnit.unit spec roles Output →
    (tr : PFunctor.FreeM.Path spec) → Output tr
  | .done, _, _, c, _ => c
  | .node _ _, ⟨.sender, _⟩, _, observe, ⟨x, tr⟩ =>
      replay (observe x) tr
  | .node _ _, ⟨.receiver, _⟩, _, ⟨_, next⟩, ⟨x, tr⟩ =>
      replay (next x) tr

end PublicCoinCounterpart

/-- Pointwise identity on outputs is the identity on counterparts. -/
@[simp]
theorem _root_.Interaction.StrategyOver.TwoParty.Counterpart.mapOutput_id
    {m : Type u → Type u} [Functor m] [LawfulFunctor m]
    {spec : TypeTree} {roles : RoleDecoration spec} {A : PFunctor.FreeM.Path spec → Type u}
    (c : StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart spec roles A) :
    StrategyOver.TwoParty.Counterpart.mapOutput (fun _ x => x) c = c := by
  match spec, roles with
  | .done, roles =>
      cases roles
      simp [StrategyOver.TwoParty.Counterpart.mapOutput, ShapeOver.mapOutput]
  | .node _ rest, ⟨.sender, rRest⟩ =>
      funext x
      have hid : ∀ c' : StrategyOver
            (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart
            (rest x) (rRest x) (fun p => A ⟨x, p⟩),
          StrategyOver.TwoParty.Counterpart.mapOutput
            (fun (p : PFunctor.FreeM.Path (rest x)) (y : A ⟨x, p⟩) => y) c' = c' :=
        fun c' =>
          @StrategyOver.TwoParty.Counterpart.mapOutput_id m _ _
            (rest x) (rRest x) (fun p => A ⟨x, p⟩) c'
      simp only [StrategyOver.TwoParty.Counterpart.mapOutput, ShapeOver.mapOutput,
        ShapeOver.TwoParty.pairedTypeTree, ShapeOver.TwoParty.paired, PFunctor.Lens.id]
      change
        (StrategyOver.TwoParty.Counterpart.mapOutput
          (fun (p : PFunctor.FreeM.Path (rest x)) (y : A ⟨x, p⟩) => y)) <$> c x = c x
      calc (StrategyOver.TwoParty.Counterpart.mapOutput (fun p y => y) ·) <$> c x
          = id <$> c x := by congr 1; funext c'; exact hid c'
        _ = c x := LawfulFunctor.id_map (c x)
  | .node X rest, ⟨.receiver, rRest⟩ =>
      let F :
          ((x : X) × StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart
            (rest x) (rRest x) (fun p => A ⟨x, p⟩)) →
          ((x : X) × StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart
            (rest x) (rRest x) (fun p => A ⟨x, p⟩)) :=
        fun xc => ⟨xc.1,
          StrategyOver.TwoParty.Counterpart.mapOutput
            (fun (p : PFunctor.FreeM.Path (rest xc.1)) (y : A ⟨xc.1, p⟩) => y) xc.2⟩
      have hpair :
          F = id := by
        funext xc
        cases xc with
        | mk x c' =>
            simp only [F]
            have h :
                StrategyOver.TwoParty.Counterpart.mapOutput
                  (fun (p : PFunctor.FreeM.Path (rest x)) (y : A ⟨x, p⟩) => y) c' = c' := by
              simpa using
                (@StrategyOver.TwoParty.Counterpart.mapOutput_id m _ _
                  (rest x) (rRest x) (fun p => A ⟨x, p⟩) c')
            exact Sigma.ext rfl (heq_of_eq h)
      simp only [StrategyOver.TwoParty.Counterpart.mapOutput, ShapeOver.mapOutput,
        ShapeOver.TwoParty.pairedTypeTree, ShapeOver.TwoParty.paired, PFunctor.Lens.id]
      change F <$> c = c
      simp_all

/-- Lift a deterministic counterpart into any monad.

At sender nodes the observational branch structure is unchanged. At receiver
nodes the chosen move and continuation are simply wrapped in `pure`. This is a
generic utility for reusing deterministic environments inside monadic execution
machinery built from `InteractionOver.run`. -/
def _root_.Interaction.StrategyOver.TwoParty.Counterpart.liftId {m : Type u → Type u} [Monad m] :
    {spec : TypeTree} → {roles : RoleDecoration spec} →
    {Output : PFunctor.FreeM.Path spec → Type u} →
    StrategyOver
      (SyntaxOver.TwoParty.pairedTypeTree Id) Participant.counterpart spec roles Output →
      StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart spec roles Output
  | .done, _, _, c => c
  | .node _ _, ⟨.sender, _⟩, _, observe =>
      fun x => pure <| liftId (observe x)
  | .node _ _, ⟨.receiver, _⟩, _, ⟨x, c⟩ =>
      pure ⟨x, liftId c⟩

@[simp]
theorem _root_.Interaction.StrategyOver.TwoParty.Counterpart.liftId_done
    {m : Type u → Type u} [Monad m]
    {Output : PFunctor.FreeM.Path TypeTree.done → Type u} (out : Output PUnit.unit) :
    StrategyOver.TwoParty.Counterpart.liftId (m := m) (spec := TypeTree.done)
      (roles := PUnit.unit) out = out := by
  simp only [StrategyOver.TwoParty.Counterpart.liftId]

@[simp]
theorem _root_.Interaction.StrategyOver.TwoParty.Counterpart.liftId_sender
    {m : Type u → Type u} [Monad m]
    {X : Type u} {rest : X → TypeTree} {rRest : (x : X) → RoleDecoration (rest x)}
    {Output : PFunctor.FreeM.Path (TypeTree.node X rest) → Type u}
    (observe : (x : X) → StrategyOver (SyntaxOver.TwoParty.pairedTypeTree Id)
      Participant.counterpart (rest x) (rRest x) (fun tr => Output ⟨x, tr⟩)) :
    StrategyOver.TwoParty.Counterpart.liftId (m := m) (spec := TypeTree.node X rest)
      (roles := ⟨.sender, rRest⟩) observe =
        fun x => pure (StrategyOver.TwoParty.Counterpart.liftId (observe x)) := by
  simp only [StrategyOver.TwoParty.Counterpart.liftId]

@[simp]
theorem _root_.Interaction.StrategyOver.TwoParty.Counterpart.liftId_receiver
    {m : Type u → Type u} [Monad m]
    {X : Type u} {rest : X → TypeTree} {rRest : (x : X) → RoleDecoration (rest x)}
    {Output : PFunctor.FreeM.Path (TypeTree.node X rest) → Type u}
    (choice : (x : X) × StrategyOver (SyntaxOver.TwoParty.pairedTypeTree Id)
      Participant.counterpart (rest x) (rRest x) (fun tr => Output ⟨x, tr⟩)) :
    StrategyOver.TwoParty.Counterpart.liftId (m := m) (spec := TypeTree.node X rest)
      (roles := ⟨.receiver, rRest⟩) choice =
        pure ⟨choice.1, StrategyOver.TwoParty.Counterpart.liftId choice.2⟩ := by
  simp only [StrategyOver.TwoParty.Counterpart.liftId]

/-- The participant-indexed output family for a two-party run.

The focal participant carries `OutputP`, while the counterpart carries
`OutputC`. Naming this family gives the runner, profiles, and computation
rules a single canonical shape for participant outputs, which keeps dependent
function arguments definitionally aligned. -/
@[expose, implicit_reducible]
def participantOutputFamily
    {spec : TypeTree} (OutputP OutputC : PFunctor.FreeM.Path spec → Type u)
    (agent : Participant.{u}) (tr : PFunctor.FreeM.Path spec) : Type u :=
  match agent with
  | .focal => OutputP tr
  | .counterpart => OutputC tr

/-- Collect the two participant-indexed outputs into the result pair of a
two-party run. -/
@[expose, implicit_reducible]
def collectParticipantOutputs
    {spec : TypeTree} {OutputP OutputC : PFunctor.FreeM.Path spec → Type u} :
    (tr : PFunctor.FreeM.Path spec) →
      ((agent : Participant.{u}) → participantOutputFamily OutputP OutputC agent tr) →
      OutputP tr × OutputC tr :=
  fun _ out => (out Participant.focal, out Participant.counterpart)

/-- Assemble the focal strategy and counterpart strategy into a
participant-indexed profile for the generic runner. -/
@[expose, implicit_reducible]
def participantProfile
    {m : Type u → Type u} {spec : TypeTree} {roles : RoleDecoration spec}
    {OutputP OutputC : PFunctor.FreeM.Path spec → Type u}
    (strat : StrategyOver
      (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal spec roles OutputP)
    (cpt : StrategyOver
      (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart spec roles OutputC) :
    (agent : Participant.{u}) →
      StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) agent spec roles
        (participantOutputFamily OutputP OutputC agent)
  | .focal => strat
  | .counterpart => cpt

/-- Execute a focal/counterpart pair over a role-decorated interaction tree.

This is the generic `InteractionOver.run` specialized to
`SyntaxOver.TwoParty.pairedTypeTree`, with the two participant fibers assembled
by `participantProfile` and collected by `collectParticipantOutputs`.
-/
@[expose]
def run {m : Type u → Type u} [Monad m]
    (spec : TypeTree) (roles : RoleDecoration spec)
    {OutputP : PFunctor.FreeM.Path spec → Type u}
    {OutputC : PFunctor.FreeM.Path spec → Type u}
    (strat : StrategyOver
      (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal spec roles OutputP)
    (cpt : StrategyOver
      (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart spec roles OutputC) :
    m ((tr : PFunctor.FreeM.Path spec) × OutputP tr × OutputC tr) :=
  InteractionOver.runTypeTree
    (I := InteractionOver.TwoParty.pairedTypeTree m) roles (participantProfile strat cpt)
    collectParticipantOutputs

@[simp]
theorem _root_.Interaction.InteractionOver.TwoParty.run_paired_done
    {m : Type u → Type u} [Monad m]
    {OutputP OutputC : PFunctor.FreeM.Path TypeTree.done → Type u}
    (outP : OutputP ⟨⟩) (outC : OutputC ⟨⟩) :
    InteractionOver.runTypeTree
      (I := InteractionOver.TwoParty.pairedTypeTree m) (spec := TypeTree.done) (ctxs := PUnit.unit)
      (participantProfile outP outC) collectParticipantOutputs =
      (pure ⟨⟨⟩, outP, outC⟩ :
        m ((tr : PFunctor.FreeM.Path TypeTree.done) × OutputP tr × OutputC tr)) :=
  rfl

@[simp]
theorem _root_.Interaction.InteractionOver.TwoParty.run_paired_sender
    {m : Type u → Type u} [Monad m]
    {X : Type u} {rest : X → TypeTree} {rRest : (x : X) → RoleDecoration (rest x)}
    {OutputP OutputC : PFunctor.FreeM.Path (TypeTree.node X rest) → Type u}
    (send :
      m ((x : X) × StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal
        (rest x) (rRest x) (fun tr => OutputP ⟨x, tr⟩)))
    (dualFn : (x : X) → m (StrategyOver
      (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart
        (rest x) (rRest x) (fun tr => OutputC ⟨x, tr⟩))) :
    InteractionOver.runTypeTree
      (I := InteractionOver.TwoParty.pairedTypeTree m) (spec := TypeTree.node X rest)
      (ctxs := ⟨.sender, rRest⟩)
      (participantProfile
        (show StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal
          (TypeTree.node X rest) ⟨.sender, rRest⟩ OutputP from send)
        (show StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart
          (TypeTree.node X rest) ⟨.sender, rRest⟩ OutputC from dualFn))
      collectParticipantOutputs = (do
      let xc ← send
      let dualNext ← dualFn xc.1
      let tailOut ← InteractionOver.runTypeTree
        (I := InteractionOver.TwoParty.pairedTypeTree m) (spec := rest xc.1)
        (ctxs := rRest xc.1)
        (participantProfile xc.2 dualNext) collectParticipantOutputs
      pure ⟨⟨xc.1, tailOut.1⟩, tailOut.2⟩) := by
  simp only [InteractionOver.runTypeTree, InteractionOver.TwoParty.pairedTypeTree,
    SyntaxOver.TwoParty.pairedTypeTree, participantOutputFamily, participantProfile,
    collectParticipantOutputs]
  apply congrArg (fun k => send >>= k)
  funext xc
  apply congrArg (fun k => dualFn xc.1 >>= k)
  funext dualNext
  rfl

@[simp]
theorem _root_.Interaction.InteractionOver.TwoParty.run_paired_receiver
    {m : Type u → Type u} [Monad m]
    {X : Type u} {rest : X → TypeTree} {rRest : (x : X) → RoleDecoration (rest x)}
    {OutputP OutputC : PFunctor.FreeM.Path (TypeTree.node X rest) → Type u}
    (respond : (x : X) → m (StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal
      (rest x) (rRest x) (fun tr => OutputP ⟨x, tr⟩)))
    (dualSample :
      m ((x : X) × StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart
        (rest x) (rRest x) (fun tr => OutputC ⟨x, tr⟩))) :
    InteractionOver.runTypeTree
      (I := InteractionOver.TwoParty.pairedTypeTree m) (spec := TypeTree.node X rest)
      (ctxs := ⟨.receiver, rRest⟩)
      (participantProfile
        (show StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal
          (TypeTree.node X rest) ⟨.receiver, rRest⟩ OutputP from respond)
        (show StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart
          (TypeTree.node X rest) ⟨.receiver, rRest⟩ OutputC from dualSample))
      collectParticipantOutputs = (do
      let xc ← dualSample
      let next ← respond xc.1
      let tailOut ← InteractionOver.runTypeTree
        (I := InteractionOver.TwoParty.pairedTypeTree m) (spec := rest xc.1)
        (ctxs := rRest xc.1)
        (participantProfile next xc.2) collectParticipantOutputs
      pure ⟨⟨xc.1, tailOut.1⟩, tailOut.2⟩) := by
  simp only [InteractionOver.runTypeTree, InteractionOver.TwoParty.pairedTypeTree,
    SyntaxOver.TwoParty.pairedTypeTree, participantOutputFamily, participantProfile,
    collectParticipantOutputs]
  apply congrArg (fun k => dualSample >>= k)
  funext xc
  apply congrArg (fun k => respond xc.1 >>= k)
  funext next
  rfl

/-- Running a paired profile after mapping both participant outputs is the same
as running first and mapping the final triple. -/
theorem _root_.Interaction.InteractionOver.TwoParty.run_paired_mapOutput_mapOutput
    {m : Type u → Type u} [Monad m] [LawfulMonad m]
    {spec : TypeTree} {roles : RoleDecoration spec}
    {OutputP OutputP' OutputC OutputC' : PFunctor.FreeM.Path spec → Type u}
    (fP : ∀ tr, OutputP tr → OutputP' tr)
    (fC : ∀ tr, OutputC tr → OutputC' tr)
    (strat : StrategyOver
      (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal spec roles OutputP)
    (cpt : StrategyOver
      (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart spec roles OutputC) :
    InteractionOver.runTypeTree
      (I := InteractionOver.TwoParty.pairedTypeTree m) (spec := spec) (ctxs := roles)
      (participantProfile
        (StrategyOver.TwoParty.Focal.mapOutput fP strat)
        (StrategyOver.TwoParty.Counterpart.mapOutput fC cpt))
      collectParticipantOutputs =
      (fun z => ⟨z.1, fP z.1 z.2.1, fC z.1 z.2.2⟩) <$>
        InteractionOver.runTypeTree
          (I := InteractionOver.TwoParty.pairedTypeTree m) (spec := spec) (ctxs := roles)
          (participantProfile strat cpt) collectParticipantOutputs := by
  let rec go
      (spec : TypeTree) (roles : RoleDecoration spec)
      {OutputP OutputP' OutputC OutputC' : PFunctor.FreeM.Path spec → Type u}
      (fP : ∀ tr, OutputP tr → OutputP' tr)
      (fC : ∀ tr, OutputC tr → OutputC' tr)
      (strat : StrategyOver
        (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal spec roles OutputP)
      (cpt : StrategyOver
        (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart spec roles OutputC) :
      InteractionOver.runTypeTree
        (I := InteractionOver.TwoParty.pairedTypeTree m) (spec := spec) (ctxs := roles)
        (participantProfile
        (StrategyOver.TwoParty.Focal.mapOutput fP strat)
        (StrategyOver.TwoParty.Counterpart.mapOutput fC cpt))
        collectParticipantOutputs =
        (fun z => ⟨z.1, fP z.1 z.2.1, fC z.1 z.2.2⟩) <$>
          InteractionOver.runTypeTree
            (I := InteractionOver.TwoParty.pairedTypeTree m) (spec := spec) (ctxs := roles)
            (participantProfile strat cpt) collectParticipantOutputs := by
    match spec, roles with
    | .done, roles =>
        cases roles
        simp [StrategyOver.TwoParty.Focal.mapOutput,
          StrategyOver.TwoParty.Counterpart.mapOutput, ShapeOver.mapOutput,
          InteractionOver.runTypeTree,
          participantProfile, collectParticipantOutputs]
    | .node X rest, ⟨.sender, rRest⟩ =>
        simp only [StrategyOver.TwoParty.Focal.mapOutput,
          StrategyOver.TwoParty.Counterpart.mapOutput]
        simp only [InteractionOver.runTypeTree, InteractionOver.TwoParty.pairedTypeTree,
          InteractionOver.TwoParty.paired, SyntaxOver.TwoParty.pairedTypeTree,
          participantOutputFamily, participantProfile, collectParticipantOutputs, bind_pure_comp]
        refine (bind_map_left
          (fun xc =>
            (⟨xc.1, StrategyOver.TwoParty.Focal.mapOutput (fun p => fP ⟨xc.1, p⟩) xc.2⟩ :
              (x : X) × StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal
                (rest x) (rRest x) (fun tr => OutputP' ⟨x, tr⟩)))
          strat _).trans ?_
        simp only [map_bind, Functor.map_map]
        refine congrArg (fun k => strat >>= k) ?_
        funext xc
        refine (bind_map_left
          (fun cNext =>
            StrategyOver.TwoParty.Counterpart.mapOutput (fun p => fC ⟨xc.1, p⟩) cNext)
          (cpt xc.1) _).trans ?_
        refine congrArg (fun k => cpt xc.1 >>= k) ?_
        funext cNext
        let addPrefix :
            ((tr : PFunctor.FreeM.Path (rest xc.1)) × (fun tr => OutputP' ⟨xc.1, tr⟩) tr ×
              (fun tr => OutputC' ⟨xc.1, tr⟩) tr) →
            ((tr : PFunctor.FreeM.Path (TypeTree.node _ rest)) × OutputP' tr × OutputC' tr) :=
          fun a => ⟨⟨xc.1, a.1⟩, a.2.1, a.2.2⟩
        have h := congrArg (fun z => addPrefix <$> z)
          (go (rest xc.1) (rRest xc.1) (fun tr => fP ⟨xc.1, tr⟩) (fun tr => fC ⟨xc.1, tr⟩)
            xc.2 cNext)
        rw [Functor.map_map] at h
        exact h
    | .node X rest, ⟨.receiver, rRest⟩ =>
        simp only [StrategyOver.TwoParty.Focal.mapOutput,
          StrategyOver.TwoParty.Counterpart.mapOutput]
        simp only [InteractionOver.runTypeTree, InteractionOver.TwoParty.pairedTypeTree,
          InteractionOver.TwoParty.paired, SyntaxOver.TwoParty.pairedTypeTree,
          participantOutputFamily, participantProfile, collectParticipantOutputs, bind_pure_comp]
        refine (bind_map_left
          (fun xc =>
            (⟨xc.1, StrategyOver.TwoParty.Counterpart.mapOutput
              (fun p => fC ⟨xc.1, p⟩) xc.2⟩ :
              (x : X) × StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart
                (rest x) (rRest x) (fun tr => OutputC' ⟨x, tr⟩)))
          cpt _).trans ?_
        simp only [map_bind, Functor.map_map]
        refine congrArg (fun k => cpt >>= k) ?_
        funext xc
        refine (bind_map_left
          (fun next => StrategyOver.TwoParty.Focal.mapOutput (fun p => fP ⟨xc.1, p⟩) next)
          (strat xc.1) _).trans ?_
        refine congrArg (fun k => strat xc.1 >>= k) ?_
        funext next
        let addPrefix :
            ((tr : PFunctor.FreeM.Path (rest xc.1)) × (fun tr => OutputP' ⟨xc.1, tr⟩) tr ×
              (fun tr => OutputC' ⟨xc.1, tr⟩) tr) →
            ((tr : PFunctor.FreeM.Path (TypeTree.node _ rest)) × OutputP' tr × OutputC' tr) :=
          fun a => ⟨⟨xc.1, a.1⟩, a.2.1, a.2.2⟩
        have h := congrArg (fun z => addPrefix <$> z)
          (go (rest xc.1) (rRest xc.1) (fun tr => fP ⟨xc.1, tr⟩) (fun tr => fC ⟨xc.1, tr⟩)
            next xc.2)
        rw [Functor.map_map] at h
        exact h
  exact go spec roles fP fC strat cpt

@[simp]
theorem run_done {m : Type u → Type u} [Monad m]
    {OutputP OutputC : PFunctor.FreeM.Path TypeTree.done → Type u}
    (outP : OutputP ⟨⟩) (outC : OutputC ⟨⟩) :
    run .done PUnit.unit outP outC =
      (pure ⟨⟨⟩, outP, outC⟩ :
        m ((tr : PFunctor.FreeM.Path TypeTree.done) × OutputP tr × OutputC tr)) :=
  rfl

@[simp]
theorem run_sender {m : Type u → Type u} [Monad m]
    {X : Type u} {rest : X → TypeTree} {rRest : (x : X) → RoleDecoration (rest x)}
    {OutputP OutputC : PFunctor.FreeM.Path (TypeTree.node X rest) → Type u}
    (send :
      m ((x : X) × StrategyOver
        (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal (rest x) (rRest x)
        (fun tr => OutputP ⟨x, tr⟩)))
    (dualFn : (x : X) → m (StrategyOver
      (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart
        (rest x) (rRest x) (fun tr => OutputC ⟨x, tr⟩))) :
    run (@Bind.bind (PFunctor.FreeM TypeTree.basePFunctor) _ (no_index _) _
        (@PFunctor.FreeM.lift TypeTree.basePFunctor X) rest)
        (⟨.sender, rRest⟩ : Role × ((x : X) → RoleDecoration (rest x))) send dualFn = (do
      let xc ← send
      let dualNext ← dualFn xc.1
      let tailOut ← run (rest xc.1) (rRest xc.1) xc.2 dualNext
      pure ⟨⟨xc.1, tailOut.1⟩, tailOut.2⟩) := by
  simpa [run] using InteractionOver.TwoParty.run_paired_sender send dualFn

@[simp]
theorem run_receiver {m : Type u → Type u} [Monad m]
    {X : Type u} {rest : X → TypeTree} {rRest : (x : X) → RoleDecoration (rest x)}
    {OutputP OutputC : PFunctor.FreeM.Path (TypeTree.node X rest) → Type u}
    (respond : (x : X) → m (StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal
      (rest x) (rRest x) (fun tr => OutputP ⟨x, tr⟩)))
    (dualSample :
      m ((x : X) × StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart
        (rest x) (rRest x) (fun tr => OutputC ⟨x, tr⟩))) :
    run (@Bind.bind (PFunctor.FreeM TypeTree.basePFunctor) _ (no_index _) _
        (@PFunctor.FreeM.lift TypeTree.basePFunctor X) rest)
        (⟨.receiver, rRest⟩ : Role × ((x : X) → RoleDecoration (rest x))) respond dualSample = (do
      let xc ← dualSample
      let next ← respond xc.1
      let tailOut ← run (rest xc.1) (rRest xc.1) next xc.2
      pure ⟨⟨xc.1, tailOut.1⟩, tailOut.2⟩) := by
  simpa [run] using InteractionOver.TwoParty.run_paired_receiver respond dualSample

/-- Running after mapping the focal and counterpart outputs is the same as running first and
mapping the two outputs in the result. -/
theorem run_mapOutput_mapOutput
    {m : Type u → Type u} [Monad m] [LawfulMonad m]
    {spec : TypeTree} {roles : RoleDecoration spec}
    {OutputP OutputP' OutputC OutputC' : PFunctor.FreeM.Path spec → Type u}
    (fP : ∀ tr, OutputP tr → OutputP' tr)
    (fC : ∀ tr, OutputC tr → OutputC' tr)
    (strat : StrategyOver
      (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal spec roles OutputP)
    (cpt : StrategyOver
      (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart spec roles OutputC) :
    run spec roles (StrategyOver.TwoParty.Focal.mapOutput fP strat)
      (StrategyOver.TwoParty.Counterpart.mapOutput fC cpt) =
      (fun z => ⟨z.1, fP z.1 z.2.1, fC z.1 z.2.2⟩) <$>
        run spec roles strat cpt := by
  simpa [run] using
    (InteractionOver.TwoParty.run_paired_mapOutput_mapOutput (m := m)
      fP fC strat cpt)

/--
View a strategy over a constant monad decoration as an ordinary single-monad
role strategy.
-/
def _root_.Interaction.StrategyOver.TwoParty.Focal.ofConstantMonads
    {m : Type u → Type u} [Monad m]
    (spec : TypeTree.{u}) (roles : RoleDecoration spec)
    {Output : PFunctor.FreeM.Path spec → Type u} :
    StrategyOver SyntaxOver.TwoParty.Focal.monadicTypeTree PUnit.unit spec
      (RoleDecoration.withMonads roles
        (TypeTree.MonadDecoration.constant ⟨m, inferInstance⟩ spec))
      Output →
    StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal spec roles Output :=
  match spec, roles with
  | .done, _ => fun strat => strat
  | .node _ rest, ⟨.sender, rRest⟩ =>
      fun strat =>
        Functor.map
          (fun msgAndRest =>
            ⟨msgAndRest.1,
              ofConstantMonads
                (rest msgAndRest.1) (rRest msgAndRest.1) msgAndRest.2⟩)
          strat
  | .node _ rest, ⟨.receiver, rRest⟩ =>
      fun strat x =>
        Functor.map (ofConstantMonads (rest x) (rRest x)) (strat x)

/--
View an ordinary single-monad role strategy as a strategy over a constant monad
decoration.
-/
@[expose]
def _root_.Interaction.StrategyOver.TwoParty.Focal.toConstantMonadsHom
    {m : Type u → Type u} [Monad m] [LawfulFunctor m] :
    StrategyOver.ShapeContextHom
      (ShapeOver.TwoParty.pairedTypeTree m) (Participant.focal : Participant.{u})
      ShapeOver.TwoParty.Focal.monadicTypeTree PUnit.unit
      (RoleContext.withMonad ⟨m, inferInstance⟩) where
  mapNode := by
    intro X role A B f node
    cases role
    · simp only [ShapeOver.TwoParty.Focal.monadicTypeTree,
        ShapeOver.comap, SyntaxOver.comap, ShapeOver.forAgent, SyntaxOver.forAgent,
        ShapeOver.TwoParty.pairedMonadicTypeTree, ShapeOver.TwoParty.pairedMonadic,
        SyntaxOver.TwoParty.pairedMonadic]
      exact (ShapeOver.TwoParty.pairedTypeTree m).map
        (agent := Participant.focal) (γ := Role.sender) f node
    · simp only [ShapeOver.TwoParty.Focal.monadicTypeTree,
        ShapeOver.comap, SyntaxOver.comap, ShapeOver.forAgent, SyntaxOver.forAgent,
        ShapeOver.TwoParty.pairedMonadicTypeTree, ShapeOver.TwoParty.pairedMonadic,
        SyntaxOver.TwoParty.pairedMonadic]
      exact (ShapeOver.TwoParty.pairedTypeTree m).map
        (agent := Participant.focal) (γ := Role.receiver) f node
  mapNode_map := by
    intro X role A B C D f₁ f₂ g₁ g₂ comm node
    cases role
    · have hfun :
          (fun dx : (d : (PFunctor.Lens.id TypeTree.basePFunctor).toFunA X) × A d =>
            Sigma.mk dx.1 (g₁ dx.1 (f₁ dx.1 dx.2))) =
          (fun dx : (d : (PFunctor.Lens.id TypeTree.basePFunctor).toFunA X) × A d =>
            Sigma.mk dx.1 (g₂ dx.1 (f₂ dx.1 dx.2))) := by grind
      simpa [ShapeOver.TwoParty.Focal.monadicTypeTree, SyntaxOver.TwoParty.Focal.monadicTypeTree,
        ShapeOver.comap, SyntaxOver.comap, ShapeOver.forAgent, SyntaxOver.forAgent,
        ShapeOver.TwoParty.pairedTypeTree, ShapeOver.TwoParty.paired,
        SyntaxOver.TwoParty.pairedTypeTree, SyntaxOver.TwoParty.paired,
        RoleMonadContext.diagonal, TypeTree.Node.Context.extendMap, TypeTree.Node.ContextHom.id,
        ShapeOver.TwoParty.pairedMonadicTypeTree, ShapeOver.TwoParty.pairedMonadic,
        SyntaxOver.TwoParty.pairedMonadicTypeTree, SyntaxOver.TwoParty.pairedMonadic,
        Functor.map_map]
        using congrArg (fun h => h <$> node) hfun
    · funext x
      have hfun : (fun y : A x => g₁ x (f₁ x y)) = (fun y : A x => g₂ x (f₂ x y)) := by grind
      simpa [ShapeOver.TwoParty.Focal.monadicTypeTree, SyntaxOver.TwoParty.Focal.monadicTypeTree,
        ShapeOver.comap, SyntaxOver.comap, ShapeOver.forAgent, SyntaxOver.forAgent,
        ShapeOver.TwoParty.pairedTypeTree, ShapeOver.TwoParty.paired,
        SyntaxOver.TwoParty.pairedTypeTree, SyntaxOver.TwoParty.paired,
        RoleMonadContext.diagonal, TypeTree.Node.Context.extendMap, TypeTree.Node.ContextHom.id,
        ShapeOver.TwoParty.pairedMonadicTypeTree, ShapeOver.TwoParty.pairedMonadic,
        SyntaxOver.TwoParty.pairedMonadicTypeTree, SyntaxOver.TwoParty.pairedMonadic,
        Functor.map_map]
        using congrArg (fun h => h <$> node x) hfun

/--
View an ordinary single-monad role strategy as a monadic focal strategy by
structurally pairing every role label with the same bundled monad.
-/
def _root_.Interaction.StrategyOver.TwoParty.Focal.toConstantMonads
    {m : Type u → Type u} [Monad m] [LawfulFunctor m]
    (spec : TypeTree.{u}) (roles : RoleDecoration spec)
    {Output : PFunctor.FreeM.Path spec → Type u} :
    StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal spec roles Output →
    StrategyOver ShapeOver.TwoParty.Focal.monadicTypeTree.toSyntaxOver PUnit.unit spec
      (Decoration.map (RoleContext.withMonad ⟨m, inferInstance⟩) spec roles)
      Output :=
  StrategyOver.mapContext
    StrategyOver.TwoParty.Focal.toConstantMonadsHom.toContextHom
    (spec := spec) (ctxs := roles)

/--
Lifting an ordinary role strategy into a constant monad decoration commutes
with output maps.

This is the naturality property of `StrategyOver.TwoParty.Focal.toConstantMonads`. It lets a
single-monad strategy and its output map move together into the setting of nodewise monad
decorations.
-/
theorem _root_.Interaction.StrategyOver.TwoParty.Focal.toConstantMonads_mapOutput
    {m : Type u → Type u} [Monad m] [LawfulFunctor m]
    (spec : TypeTree.{u}) (roles : RoleDecoration spec)
    {Output Output' : PFunctor.FreeM.Path spec → Type u}
    (f : ∀ tr, Output tr → Output' tr)
    (strat : StrategyOver
      (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal spec roles Output) :
    StrategyOver.TwoParty.Focal.toConstantMonads spec roles
        (StrategyOver.TwoParty.Focal.mapOutput f strat) =
      ShapeOver.mapOutput ShapeOver.TwoParty.Focal.monadicTypeTree
        (agent := PUnit.unit)
        (spec := spec)
        (ctxs := Decoration.map (RoleContext.withMonad ⟨m, inferInstance⟩) spec roles)
        f
        (StrategyOver.TwoParty.Focal.toConstantMonads spec roles strat) :=
  StrategyOver.mapContext_mapOutput StrategyOver.TwoParty.Focal.toConstantMonadsHom
    (ctxs := roles) f strat

/--
Retarget a monadic focal strategy along a nodewise monad homomorphism.

This traverses the strategy tree structurally, applying the supplied lift at
each node and recursing through the selected continuation.
-/
def _root_.Interaction.StrategyOver.TwoParty.Focal.mapMonadDecoration
    (spec : TypeTree.{u}) (roles : RoleDecoration spec)
    {md₁ md₂ : TypeTree.MonadDecoration spec}
    (hom : TypeTree.MonadDecoration.Hom spec md₁ md₂)
    {Output : PFunctor.FreeM.Path spec → Type u} :
    StrategyOver SyntaxOver.TwoParty.Focal.monadicTypeTree PUnit.unit spec
      (RoleDecoration.withMonads roles md₁) Output →
    StrategyOver SyntaxOver.TwoParty.Focal.monadicTypeTree PUnit.unit spec
      (RoleDecoration.withMonads roles md₂) Output :=
  match spec, roles, md₁, md₂, hom with
  | .done, _, _, _, _ => fun strat => strat
  | .node _ rest, ⟨.sender, rRest⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨lift, homRest⟩ =>
      fun strat =>
        lift <| Functor.map
          (fun msgAndRest =>
            ⟨msgAndRest.1,
              mapMonadDecoration (rest msgAndRest.1) (rRest msgAndRest.1)
                (homRest msgAndRest.1) msgAndRest.2⟩)
          strat
  | .node _ rest, ⟨.receiver, rRest⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨lift, homRest⟩ =>
      fun strat x =>
        lift <| Functor.map
          (mapMonadDecoration (rest x) (rRest x) (homRest x)) (strat x)

/--
Retarget a monadic counterpart along a nodewise monad homomorphism.

This traverses the counterpart tree structurally, applying the supplied lift at
each node and recursing through the selected continuation.
-/
def _root_.Interaction.StrategyOver.TwoParty.Counterpart.mapMonadDecoration
    (spec : TypeTree.{u}) (roles : RoleDecoration spec)
    {md₁ md₂ : TypeTree.MonadDecoration spec}
    (hom : TypeTree.MonadDecoration.Hom spec md₁ md₂)
    {Output : PFunctor.FreeM.Path spec → Type u} :
    StrategyOver SyntaxOver.TwoParty.Counterpart.monadicTypeTree PUnit.unit spec
      (RoleDecoration.withMonads roles md₁) Output →
    StrategyOver SyntaxOver.TwoParty.Counterpart.monadicTypeTree PUnit.unit spec
      (RoleDecoration.withMonads roles md₂) Output :=
  match spec, roles, md₁, md₂, hom with
  | .done, _, _, _, _ => fun cpt => cpt
  | .node _ rest, ⟨.sender, rRest⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨lift, homRest⟩ =>
      fun cpt x =>
        lift <| Functor.map
          (mapMonadDecoration (rest x) (rRest x) (homRest x)) (cpt x)
  | .node _ rest, ⟨.receiver, rRest⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨lift, homRest⟩ =>
      fun cpt =>
        lift <| Functor.map
          (fun msgAndRest =>
            ⟨msgAndRest.1,
              mapMonadDecoration (rest msgAndRest.1) (rRest msgAndRest.1)
                (homRest msgAndRest.1) msgAndRest.2⟩)
          cpt

/-- One-step execution law for paired monadic two-party profiles.

At each node, the participant that owns the move runs in its decorated monad.
The supplied lifts embed the focal and counterpart node monads into the common
execution monad `m`; the resulting continuations are then passed to the generic
tree runner. -/
def _root_.Interaction.InteractionOver.TwoParty.pairedMonadicTypeTree
    {m : Type u → Type u} [Monad m]
    (liftStrat : ∀ (bm : BundledMonad.{u, u}) {α : Type u}, bm.M α → m α)
    (liftCpt : ∀ (bm : BundledMonad.{u, u}) {α : Type u}, bm.M α → m α) :
    InteractionOver
      (PFunctor.Lens.id TypeTree.basePFunctor) Participant.{u} RolePairedMonadContext
      SyntaxOver.TwoParty.pairedMonadicTypeTree m :=
  InteractionOver.TwoParty.pairedMonadic
    (PFunctor.Lens.id TypeTree.basePFunctor) liftStrat liftCpt

end TwoParty
end Interaction
