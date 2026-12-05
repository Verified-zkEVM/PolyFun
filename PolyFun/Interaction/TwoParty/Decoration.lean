/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

-- import all: unfolds `constant`
import all PolyFun.Interaction.Basic.MonadDecoration
public import PolyFun.Interaction.Basic.TypeTree
public import PolyFun.Interaction.Basic.Decoration
public import PolyFun.Interaction.Basic.MonadDecoration
public import PolyFun.Interaction.TwoParty.Role
/-!
# Role decorations and role-based node contexts

This file labels the nodes of an interaction tree with roles. A `RoleDecoration spec` is a
`Decoration` with fiber `fun _ => Role`: each internal node is labeled sender or receiver. It adds
two-party control information to an ordinary interaction tree and reuses the `TypeTree`
infrastructure (`Path`, `append` and so on). The file also defines the common role-based node
contexts of two-party interaction, with and without monads attached at each node.

These contexts are ordinary inputs to `StrategyOver`: roles say which party chooses the move, and
monad decorations say which effect each participant uses at the node.

## Main definitions

* `Interaction.TwoParty.RoleDecoration`: a sender or receiver label at each node of a
  `TypeTree`.
* `Interaction.TwoParty.RoleDecoration.swap`: exchange sender and receiver at every node.
* `Interaction.TwoParty.RoleContext`, `Interaction.TwoParty.RoleSchema`: the plain role node
  context and the singleton schema that presents it.
* `Interaction.TwoParty.RoleMonadContext`: a role with one bundled monad at each node.
* `Interaction.TwoParty.RolePairedMonadContext`: a role with paired focal and counterpart monads
  at each node.
* `Interaction.TwoParty.RolePairedMonadContext.fst`,
  `Interaction.TwoParty.RolePairedMonadContext.snd`: forget one side of a paired monadic
  context.
* `Interaction.TwoParty.RoleDecoration.withMonads`,
  `Interaction.TwoParty.RoleDecoration.withPairedMonads`: pack roles together with one monad or
  a pair of monads per node.
* `Interaction.TwoParty.RoleDecorationOver`: the same role labels on a free tree over any
  polynomial `P`, with the matching `swap`, `withMonads` and `withPairedMonads`.

## Implementation notes

Only the plain role layer is exposed as a schema. The monadic extensions are given as realized
node contexts, because `BundledMonad` lives in a higher universe than `Role`, while
`TypeTree.Node.Schema` uses one fixed universe for all staged fields.
-/

public section

universe u uA uB t

namespace Interaction
open PFunctor.FreeM.Displayed (Decoration)
namespace TwoParty

open PFunctor

variable {P : PFunctor.{uA, uB}} {α : Type t}

/-! ## Generic role contexts -/

/-- The generic role-labeled node context for a polynomial control tree. -/
-- A constant context family: the same role data is attached at every position, so the
-- `P.A` argument is intentionally ignored.
abbrev RoleContextOver (P : PFunctor.{uA, uB}) : P.A → Type :=
  fun _ => Role

/-- Generic role context extended by one bundled monad field. -/
-- Constant context family; the `P.A` argument is intentionally ignored.
abbrev RoleMonadContextOver (P : PFunctor.{uA, uB}) : P.A → Type (u + 1) :=
  fun _ => Σ _ : Role, BundledMonad.{u, u}

/-- Generic role context extended by a pair of bundled monads. -/
-- Constant context family; the `P.A` argument is intentionally ignored.
abbrev RolePairedMonadContextOver (P : PFunctor.{uA, uB}) : P.A → Type (u + 1) :=
  fun _ => Σ _ : Role, BundledMonad.{u, u} × BundledMonad.{u, u}

namespace RoleMonadContextOver

/-- Duplicate one generic role/monad context into paired focal/counterpart monads. -/
abbrev diagonal :
    ∀ pos, RoleMonadContextOver P pos → RolePairedMonadContextOver P pos :=
  fun _ ⟨role, bm⟩ => ⟨role, (bm, bm)⟩

end RoleMonadContextOver

namespace RolePairedMonadContextOver

/-- Forget the counterpart monad from a generic paired role/monad context. -/
abbrev fst :
    ∀ pos, RolePairedMonadContextOver P pos → RoleMonadContextOver P pos :=
  fun _ ⟨role, bms⟩ => ⟨role, bms.1⟩

/-- Forget the focal monad from a generic paired role/monad context. -/
abbrev snd :
    ∀ pos, RolePairedMonadContextOver P pos → RoleMonadContextOver P pos :=
  fun _ ⟨role, bms⟩ => ⟨role, bms.2⟩

end RolePairedMonadContextOver

/-- Generic per-node sender/receiver assignment on a polynomial free tree. -/
abbrev RoleDecorationOver :=
  Decoration (P := P) (α := α) (RoleContextOver P)

/-- Swap sender and receiver at each node of a generic role decoration. -/
def RoleDecorationOver.swap {s : PFunctor.FreeM P α} (roles : RoleDecorationOver (P := P) s) :
    RoleDecorationOver (P := P) s :=
  Decoration.map (P := P) (α := α) (fun _ => Role.swap) s roles

namespace RoleDecorationOver

/-- View a generic monad decoration as one displayed layer over a role decoration. -/
@[expose]
def monadsOver :
    (s : PFunctor.FreeM P α) → (roles : RoleDecorationOver (P := P) s) →
    (md : MonadDecoration (P := P) (α := α) s) →
    Decoration.Over (P := P) (α := α) (RoleContextOver P)
      (fun _ (_ : Role) => BundledMonad.{u, u}) s roles
  | .pure _, _, _ => ⟨⟩
  | .liftBind _ rest, ⟨_, rRest⟩, ⟨bm, mRest⟩ =>
      ⟨bm, fun b => monadsOver (rest b) (rRest b) (mRest b)⟩

/-- Pack roles together with one bundled monad per node generically. -/
def withMonads {s : PFunctor.FreeM P α}
    (roles : RoleDecorationOver (P := P) s) (md : MonadDecoration (P := P) (α := α) s) :
    Decoration (P := P) (α := α) (RoleMonadContextOver P) s :=
  Decoration.ofOver (P := P) (α := α) s roles
    (monadsOver (P := P) (α := α) s roles md)

/-- View paired monad decorations as one displayed layer over a role decoration. -/
def pairedMonadsOver :
    (s : PFunctor.FreeM P α) → (roles : RoleDecorationOver (P := P) s) →
    (stratDeco : MonadDecoration (P := P) (α := α) s) →
    (cptDeco : MonadDecoration (P := P) (α := α) s) →
    Decoration.Over (P := P) (α := α) (RoleContextOver P)
      (fun _ (_ : Role) => BundledMonad.{u, u} × BundledMonad.{u, u}) s roles
  | .pure _, _, _, _ => ⟨⟩
  | .liftBind _ rest, ⟨_, rRest⟩, ⟨bmS, mRestS⟩, ⟨bmC, mRestC⟩ =>
      ⟨(bmS, bmC), fun b => pairedMonadsOver (rest b) (rRest b) (mRestS b) (mRestC b)⟩

/-- Pack roles together with paired focal/counterpart monads generically. -/
def withPairedMonads {s : PFunctor.FreeM P α}
    (roles : RoleDecorationOver (P := P) s)
    (stratDeco : MonadDecoration (P := P) (α := α) s)
    (cptDeco : MonadDecoration (P := P) (α := α) s) :
    Decoration (P := P) (α := α) (RolePairedMonadContextOver P) s :=
  Decoration.ofOver (P := P) (α := α) s roles
    (pairedMonadsOver (P := P) (α := α) s roles stratDeco cptDeco)

@[simp]
theorem withPairedMonads_map_fst :
    {s : PFunctor.FreeM P α} → {roles : RoleDecorationOver (P := P) s} →
    {stratDeco cptDeco : MonadDecoration (P := P) (α := α) s} →
    Decoration.map (P := P) (α := α) (RolePairedMonadContextOver.fst (P := P)) s
        (withPairedMonads (P := P) (α := α) roles stratDeco cptDeco) =
      withMonads (P := P) (α := α) roles stratDeco
  | .pure _, _, _, _ => rfl
  | .liftBind _ rest, ⟨role, rRest⟩, ⟨bmS, mRestS⟩, ⟨bmC, mRestC⟩ => by
      simp only [withPairedMonads, withMonads, monadsOver, pairedMonadsOver,
        Decoration.ofOver]
      exact Prod.ext rfl (funext fun b => withPairedMonads_map_fst
        (s := rest b) (roles := rRest b) (stratDeco := mRestS b) (cptDeco := mRestC b))

@[simp]
theorem withPairedMonads_map_snd :
    {s : PFunctor.FreeM P α} → {roles : RoleDecorationOver (P := P) s} →
    {stratDeco cptDeco : MonadDecoration (P := P) (α := α) s} →
    Decoration.map (P := P) (α := α) (RolePairedMonadContextOver.snd (P := P)) s
        (withPairedMonads (P := P) (α := α) roles stratDeco cptDeco) =
      withMonads (P := P) (α := α) roles cptDeco
  | .pure _, _, _, _ => rfl
  | .liftBind _ rest, ⟨role, rRest⟩, ⟨bmS, mRestS⟩, ⟨bmC, mRestC⟩ => by
      simp only [withPairedMonads, withMonads, monadsOver, pairedMonadsOver,
        Decoration.ofOver]
      exact Prod.ext rfl (funext fun b => withPairedMonads_map_snd
        (s := rest b) (roles := rRest b) (stratDeco := mRestS b) (cptDeco := mRestC b))

end RoleDecorationOver

/-! ## Plain-tree role contexts -/

/-- The plain role-labeled node context. -/
abbrev RoleContext : TypeTree.Node.Context := fun _ => Role

/-- The singleton schema presenting `RoleContext`. -/
abbrev RoleSchema : TypeTree.Node.Schema RoleContext :=
  .singleton RoleContext

/-- Role context extended by one bundled monad field. -/
abbrev RoleMonadContext : TypeTree.Node.Context.{u, u + 1} :=
  fun _ => Σ _ : Role, BundledMonad.{u, u}

/-- Role context extended by a pair of bundled monads. -/
abbrev RolePairedMonadContext : TypeTree.Node.Context.{u, u + 1} :=
  fun _ => Σ _ : Role, BundledMonad.{u, u} × BundledMonad.{u, u}

namespace RoleContext

/-- Pair a plain role context with one fixed bundled monad at every node. -/
abbrev withMonad (bm : BundledMonad.{u, u}) :
    TypeTree.Node.ContextHom RoleContext RoleMonadContext :=
  fun _ role => ⟨role, bm⟩

end RoleContext

namespace RoleMonadContext

/-- Duplicate one role/monad context into paired focal/counterpart monads. -/
abbrev diagonal : TypeTree.Node.ContextHom RoleMonadContext RolePairedMonadContext :=
  TypeTree.Node.Context.extendMap
    (TypeTree.Node.ContextHom.id RoleContext)
    (fun _ _ (bm : BundledMonad.{u, u}) => (bm, bm))

end RoleMonadContext

namespace RolePairedMonadContext

/-- Forget the counterpart monad from a paired role/monad context. -/
abbrev fst : TypeTree.Node.ContextHom RolePairedMonadContext RoleMonadContext :=
  TypeTree.Node.Context.extendMap
    (TypeTree.Node.ContextHom.id RoleContext)
    (fun _ _ (bms : BundledMonad.{u, u} × BundledMonad.{u, u}) => bms.1)

/-- Forget the focal monad from a paired role/monad context. -/
abbrev snd : TypeTree.Node.ContextHom RolePairedMonadContext RoleMonadContext :=
  TypeTree.Node.Context.extendMap
    (TypeTree.Node.ContextHom.id RoleContext)
    (fun _ _ (bms : BundledMonad.{u, u} × BundledMonad.{u, u}) => bms.2)

end RolePairedMonadContext

/-- Per-node sender/receiver assignment on a `TypeTree`. -/
abbrev RoleDecoration := Decoration (P := TypeTree.basePFunctor)
  (α := PUnit.{u+1}) (fun _ => Role)

/-- Swap sender and receiver at each node of a role decoration. -/
def RoleDecoration.swap {spec : TypeTree} (roles : RoleDecoration spec) :
    RoleDecoration spec :=
  Decoration.map (fun _ => Role.swap) spec roles

namespace RoleDecoration

/-- View a plain monad decoration as one displayed layer over a given role decoration. -/
@[expose]
def monadsOver :
    (spec : TypeTree.{u}) → (roles : RoleDecoration spec) → (md : TypeTree.MonadDecoration spec) →
    Decoration.Over (fun _ => Role) (fun _ (_ : Role) => BundledMonad.{u, u}) spec roles
  | .done, _, _ => ⟨⟩
  | .node _ rest, ⟨_, rRest⟩, ⟨bm, mRest⟩ =>
      ⟨bm, fun x => monadsOver (rest x) (rRest x) (mRest x)⟩

/-- Pack roles together with one bundled monad per node into `RoleMonadContext`. -/
@[expose]
def withMonads {spec : TypeTree.{u}}
    (roles : RoleDecoration spec) (md : TypeTree.MonadDecoration spec) :
    Decoration RoleMonadContext spec :=
  Decoration.ofOver spec roles (monadsOver spec roles md)

/--
Adding the same bundled monad at every role-labeled node is just the structural
decoration map that pairs each role with that bundled monad.
-/
theorem withMonads_constant_eq_map
    (bm : BundledMonad.{u, u}) :
    (spec : TypeTree.{u}) → (roles : RoleDecoration spec) →
    RoleDecoration.withMonads roles (TypeTree.MonadDecoration.constant bm spec) =
      Decoration.map (RoleContext.withMonad bm) spec roles
  | .done, _ => rfl
  | .node _ rest, ⟨role, rRest⟩ => by
      simp only [RoleDecoration.withMonads, RoleDecoration.monadsOver,
        TypeTree.MonadDecoration.constant, MonadDecoration.constant,
        Decoration.ofOver]
      change
        (⟨⟨role, bm⟩,
          fun x =>
            RoleDecoration.withMonads (rRest x)
              (TypeTree.MonadDecoration.constant bm (rest x))⟩ :
          Decoration RoleMonadContext (TypeTree.node _ rest)) =
          ⟨⟨role, bm⟩,
            fun x => Decoration.map (RoleContext.withMonad bm) (rest x) (rRest x)⟩
      congr
      funext x
      exact withMonads_constant_eq_map bm (rest x) (rRest x)

/-- View a pair of monad decorations as one displayed layer over a given role decoration. -/
def pairedMonadsOver :
    (spec : TypeTree.{u}) → (roles : RoleDecoration spec) →
    (stratDeco : TypeTree.MonadDecoration spec) → (cptDeco : TypeTree.MonadDecoration spec) →
    Decoration.Over
      (fun _ => Role) (fun _ (_ : Role) => BundledMonad.{u, u} × BundledMonad.{u, u}) spec roles
  | .done, _, _, _ => ⟨⟩
  | .node _ rest, ⟨_, rRest⟩, ⟨bmS, mRestS⟩, ⟨bmC, mRestC⟩ =>
      ⟨(bmS, bmC), fun x => pairedMonadsOver (rest x) (rRest x) (mRestS x) (mRestC x)⟩

/-- Pack roles together with paired focal/counterpart monads into `RolePairedMonadContext`. -/
def withPairedMonads {spec : TypeTree.{u}}
    (roles : RoleDecoration spec) (stratDeco : TypeTree.MonadDecoration spec)
    (cptDeco : TypeTree.MonadDecoration spec) :
    Decoration RolePairedMonadContext spec :=
  Decoration.ofOver spec roles (pairedMonadsOver spec roles stratDeco cptDeco)

@[simp]
theorem withPairedMonads_map_fst :
    {spec : TypeTree.{u}} → {roles : RoleDecoration spec} →
    {stratDeco cptDeco : TypeTree.MonadDecoration spec} →
    Decoration.map RolePairedMonadContext.fst spec
        (RoleDecoration.withPairedMonads roles stratDeco cptDeco) =
      RoleDecoration.withMonads roles stratDeco
  | .done, _, _, _ => rfl
  | .node _ rest, ⟨role, rRest⟩, ⟨bmS, mRestS⟩, ⟨bmC, mRestC⟩ => by
      simp only [RoleDecoration.withPairedMonads, RoleDecoration.withMonads,
        RoleDecoration.monadsOver, RoleDecoration.pairedMonadsOver,
        RolePairedMonadContext.fst]
      exact Prod.ext rfl (funext fun x => withPairedMonads_map_fst
        (spec := rest x) (roles := rRest x) (stratDeco := mRestS x) (cptDeco := mRestC x))

@[simp]
theorem withPairedMonads_map_snd :
    {spec : TypeTree.{u}} → {roles : RoleDecoration spec} →
    {stratDeco cptDeco : TypeTree.MonadDecoration spec} →
    Decoration.map RolePairedMonadContext.snd spec
        (RoleDecoration.withPairedMonads roles stratDeco cptDeco) =
      RoleDecoration.withMonads roles cptDeco
  | .done, _, _, _ => rfl
  | .node _ rest, ⟨role, rRest⟩, ⟨bmS, mRestS⟩, ⟨bmC, mRestC⟩ => by
      simp only [RoleDecoration.withPairedMonads, RoleDecoration.withMonads,
        RoleDecoration.monadsOver, RoleDecoration.pairedMonadsOver,
        RolePairedMonadContext.snd]
      exact Prod.ext rfl (funext fun x => withPairedMonads_map_snd
        (spec := rest x) (roles := rRest x) (stratDeco := mRestS x) (cptDeco := mRestC x))

end RoleDecoration

end TwoParty
end Interaction
