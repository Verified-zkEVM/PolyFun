/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

-- import all: unfolds `Action`, `bot`, `basePFunctor`
import all PolyFun.Interaction.Multiparty.Observation
public import PolyFun.Interaction.Basic.Decoration
public import PolyFun.Interaction.Basic.StrategyOver
public import PolyFun.Interaction.Basic.TypeTree
public import PolyFun.Interaction.Multiparty.Observation

/-!
# View modes: per-participant local views for multiparty interactions

In a two-party protocol each participant either chooses the next move or receives the chosen
move. In adversarial and multiparty protocols a participant may also observe nothing, or only a
quotient or projection of the chosen move. For example, a party might learn that a message was
delivered on a given channel without learning the payload. A `ViewMode X` records how one fixed
participant sees the chosen move `x : X` at one node, and `ViewMode.Action` is the type of that
participant's node object. This file builds on the observation kernels `Multiparty.Observation` of
`PolyFun/Interaction/Multiparty/Observation.lean`.

The definitions are local and minimal. They do not fix a global communication model: neither
broadcast interaction, where one party chooses and all others observe, nor directed point-to-point
interaction, where one party sends, one receives and the others are hidden or partly informed.
Such models come from choosing node decorations and resolvers, as in
`PolyFun/Interaction/Multiparty/Broadcast.lean` and `PolyFun/Interaction/Multiparty/Directed.lean`.

## Main definitions

* `Interaction.Multiparty.ViewMode`: how one participant sees the move at a node: it picks the
  move, observes it, sees nothing, or reacts to an observation of it.
* `Interaction.Multiparty.ViewMode.Action`: the participant's node object for a view mode.
* `Interaction.Multiparty.ViewMode.toObservation`: the observation kernel of a view mode, which
  forgets the shape of the node object.
* `Interaction.Multiparty.Observation.toViewMode`: an observation kernel as a view mode, through
  the `react` constructor.
* `Interaction.Multiparty.localSyntax`: the local syntax whose node objects are the `Action` of
  the view mode at the node.
* `Interaction.Multiparty.Strategy`: the whole-tree strategy of one participant, from any node
  data and a map that resolves it to view modes.

## Implementation notes

A `ViewMode` carries information along two independent axes:

* an information axis: what the participant observes. A single projection `toObs : X → Obs`
  together with its codomain `Obs`, that is an `Observation X`, captures it fully. Ordering by
  informativeness gives a preorder with bottom `Observation.bot X` (no information) and top
  `Observation.top X = ⟨X, id⟩` (full information). The order is defined in
  `PolyFun/Interaction/Multiparty/Observation.lean`.
* an operational axis: how the participant handles that observation in continuation-passing
  style. It chooses the move (an effectful choice), waits for it (a function from `X`), or commits
  in advance to a continuation for every move (a function into the continuations). The four
  constructors `pick`, `observe`, `hidden` and `react` encode this, and each specializes `Action`
  to a definitionally simpler type.

A smaller presentation would separate the two axes completely: a two-constructor
`pick | react Observation`, with `observe` and `hidden` as `react (Observation.top X)` and
`react (Observation.bot X)`. That presentation carries the same information, because `observe` and
`hidden` are the two extremes of the information lattice on `X`. The file keeps all four
constructors because the specialized node objects are not definitionally equal to their `react`
encodings:

```text
ViewMode.Action .observe m Cont   = (x : X) → m (Cont x)
Observation.Action ⟨X, id⟩ m Cont = (o : X) → m ((x : X) → x = o → Cont x)

ViewMode.Action .hidden m Cont                    = m ((x : X) → Cont x)
Observation.Action ⟨PUnit, fun _ => unit⟩ m Cont
                = (_ : PUnit) → m ((x : X) → unit = unit → Cont x)
```

Example endpoint computations reduce to the specialized forms by `rfl`. The four constructors are
therefore the two operational extremes of the information lattice (`observe` is the top and
`hidden` the bottom), one mode in which the participant chooses the move (`pick`, a dependent pair
over `X`), and the universal mode for an arbitrary observation (`react`).

This file does not record who authors a move. That is
`Interaction.Concurrent.NodeAuthority.controllers : X → List Party`, which credits each possible
move `x : X` with the parties, possibly several, that choose it. The choice between
`ViewMode.pick` and `ViewMode.observe` is a decision about the node shape (an effectful dependent
pair over `X`, or a function from `X`), not an attribution of authorship.

The file introduces no global multiparty protocol syntax: `Interaction.TypeTree` already captures
the global branching structure. The multiparty layer only describes how one fixed participant sees
each node of a type tree. `docs/guides/interaction.md` explains the design of the split between
information and operational shape.

## References

The kernel form `Σ Obs : Type, X → Obs` (here `Multiparty.Observation`) arises in three
independent traditions; the module docstring of `PolyFun/Interaction/Multiparty/Observation.lean`
gives the citations. The closest type-theoretic ancestor of the four-constructor operational shape
is Hancock and Setzer [HS00], *Interactive Programs in Dependent Type Theory*, whose
command/response interfaces with embedded observation modes mirror the `pick`, `observe`, `hidden`
and `react` cases. See `REFERENCES.md`.
-/

public section

universe u v

namespace Interaction
namespace Multiparty

/--
`ViewMode X` is the local observation mode of one fixed participant at one
protocol node whose move space is `X`.

It answers the following question:

> Once a global protocol node has been fixed, how does the chosen participant
> locally experience the actual chosen move `x : X` of that node?

The possibilities are:
* `pick`: this participant locally selects the next move (effectful
  Σ-of-X shape for `Action`);
* `observe`: this participant is told the full chosen move and continues
  after seeing it (function-from-X shape for `Action`); informationally, this
  is the top of the observation lattice on `X`;
* `hidden`: this participant is not told the chosen move at the node itself.
  Any future behavior depending on that move must therefore already be prepared
  uniformly over all possible moves. Informationally, this is the bottom of
  the observation lattice;
* `react k`: the participant is told only the observation `k.2 x : k.1`
  exposed by the universal kernel `k : Observation X`. This is the universal
  `Action`-shape and subsumes all observation patterns not captured by
  `observe`/`hidden`.

These four constructors carry information along **two separate axes**:
* **operational**: they pick out four definitionally distinct `Action`
  shapes (see `ViewMode.Action`), enabling `rfl` reductions for common
  patterns;
* **observational**: they all collapse to a single observation kernel
  `X → Obs` packaged with its codomain (see `ViewMode.toObservation`).

Note that `observe` and `hidden` are operationally specialized cases of
`react`: morally `observe = react (Observation.top X)` and `hidden =
react (Observation.bot X)`. They are kept as separate constructors because
their specialized `Action` shapes are *not* definitionally equal to the
universal `react` form (see the file docstring), and protocol examples want
to land on the specialized shapes by `rfl`.

The operational distinction between `pick` and `observe` is **not** a
canonical authorship attribution. Authorship-of-move is recorded by
`Concurrent.NodeAuthority.controllers : X → List Party`, a *per-move* and
possibly *multi-controller* assignment. `ViewMode.pick` indicates only that a
participant chooses *locally* in its endpoint type; whether it is the
protocol-level controller of a particular move is recorded separately.

`ViewMode` is intentionally local. It does not describe the global
communication discipline that produced it, nor who else sees the move.

For protocols whose participants make arbitrary observations not captured by
the `pick` / `observe` / `hidden` patterns, prefer `react` (or build an
`Observation` directly and lift via `Observation.toViewMode`).
-/
inductive ViewMode (X : Type u) : Type (u + 1) where
  | pick
  | observe
  | hidden
  | react (k : Observation X)

namespace ViewMode

/--
`ObsType view` is the type of concrete observations made by a participant with
local view `view` when some actual move `x` occurs.

Reading by cases:
* for `pick` and `observe`, the participant learns the full move (the
  observation type is `X` itself, the top of the information lattice);
* for `hidden`, the participant learns nothing (`PUnit`, the bottom);
* for `react ⟨Obs, toObs⟩`, the participant learns the kernel observation
  `Obs`.

This packages the information content of a `ViewMode` independently from the
more structured endpoint semantics of `ViewMode.Action`.
-/
@[expose]
def ObsType {X : Type u} : ViewMode X → Type u
  | .pick => X
  | .observe => X
  | .hidden => PUnit
  | .react ⟨Obs, _⟩ => Obs

/--
`obsOf view x` is the concrete observation exposed by local view `view` when
the actual move was `x`.

This forgets any control or continuation structure and keeps only the
information that is revealed:
* `pick` and `observe` reveal the full move;
* `hidden` reveals nothing;
* `react ⟨_, toObs⟩` reveals `toObs x`.
-/
@[expose]
def obsOf {X : Type u} : (view : ViewMode X) → X → view.ObsType
  | .pick, x => x
  | .observe, x => x
  | .hidden, _ => PUnit.unit
  | .react ⟨_, toObs⟩, x => toObs x

/--
`ViewMode.Action view m Cont` is the canonical local node type for a fixed
participant with local view `view` at a node whose move space is `X`.

Interpretation by cases:
* if `view = pick`, the participant effectfully selects a move `x : X` and
  produces the matching continuation;
* if `view = observe`, the participant waits for the externally chosen move
  and then produces the continuation for that move;
* if `view = hidden`, the participant does not observe the chosen move at this
  node, so it must effectfully prepare an entire family of continuations, one
  for each possible move;
* if `view = react ⟨Obs, toObs⟩`, the participant is told only an observation
  `o : Obs`; it must then effectfully provide continuations for every move
  whose observation agrees with `o`. This is the universal shape.

This is the native multiparty analogue of `Interaction.TwoParty.Role.Action` from the
two-party layer, extended by hidden and partial-observation cases.
-/
@[expose]
def Action {X : Type u} (view : ViewMode X) (m : Type u → Type u)
    (Cont : X → Type u) : Type u :=
  match view with
  | .pick => m ((x : X) × Cont x)
  | .observe => (x : X) → m (Cont x)
  | .hidden => m ((x : X) → Cont x)
  | .react ⟨Obs, toObs⟩ => (o : Obs) → m ((x : X) → toObs x = o → Cont x)

/--
`toObservation v` is the canonical kernel form of `v`: it forgets the
operational `Action` shape and keeps only the observation type `Obs` and
projection `toObs : X → Obs`.

By construction:
* `.pick` and `.observe` both map to `Observation.top X = ⟨X, id⟩` (full
  information, top of the observation lattice);
* `.hidden` maps to `Observation.bot X = ⟨PUnit, fun _ => PUnit.unit⟩` (zero
  information, bottom of the lattice);
* `.react k` maps to `k`.

`.pick` and `.observe` collapse to the same observation because they differ
only in operational `Action` shape (effectful Σ-of-X vs function-from-X), not
in observation content. The "this party authors the move" semantics that one
might expect from `.pick` lives instead in
`Concurrent.NodeAuthority.controllers`.
-/
@[expose]
def toObservation {X : Type u} : ViewMode X → Observation X
  | .pick => Observation.top X
  | .observe => Observation.top X
  | .hidden => Observation.bot X
  | .react k => k

@[simp] theorem toObservation_pick {X : Type u} :
    toObservation (X := X) .pick = Observation.top X := rfl

@[simp] theorem toObservation_observe {X : Type u} :
    toObservation (X := X) .observe = Observation.top X := rfl

@[simp] theorem toObservation_hidden {X : Type u} :
    toObservation (X := X) .hidden = Observation.bot X := rfl

@[simp] theorem toObservation_react {X : Type u} (k : Observation X) :
    toObservation (.react k) = k := rfl

/--
The `ObsType` of a `ViewMode` agrees definitionally with the first projection
of its observation form, by case analysis.
-/
@[simp] theorem ObsType_eq_toObservation_fst {X : Type u} (v : ViewMode X) :
    v.ObsType = (toObservation v).1 := by
  cases v with
  | react k => rcases k with ⟨_, _⟩; rfl
  | _ => rfl

/--
The observation `obsOf v x` agrees with the kernel projection
`(toObservation v).snd x` (modulo the type identification of
`ObsType_eq_toObservation_fst`, hence stated as `HEq`).
-/
theorem obsOf_eq_toObservation_snd {X : Type u} (v : ViewMode X) (x : X) :
    HEq (obsOf v x) ((toObservation v).2 x) := by
  cases v with
  | react k => rcases k with ⟨_, _⟩; rfl
  | _ => rfl

/--
The `Action` shape of `.react ⟨Obs, toObs⟩` coincides definitionally with
the universal `Observation.Action` of the corresponding kernel.

This makes `.react` the universal `Action` shape: any protocol that builds
its endpoint with `Observation.Action` can equivalently work with
`ViewMode.Action (.react ⟨..⟩)`.
-/
@[simp] theorem Action_react_eq_Observation_Action {X : Type u}
    (k : Observation X)
    (m : Type u → Type u) (Cont : X → Type u) :
    ViewMode.Action (.react k) m Cont
      = Observation.Action k m Cont := by
  rcases k with ⟨_, _⟩; rfl

end ViewMode

namespace Observation

/--
`k.toViewMode` canonically embeds an observation kernel `k = ⟨Obs, toObs⟩`
into `ViewMode` via the universal `.react` constructor.

`toViewMode` is a one-sided inverse of `ViewMode.toObservation`:
`(k.toViewMode).toObservation = k`. The reverse round-trip
`(v.toObservation).toViewMode` only equals `v` when `v` is itself a `.react`;
for `.pick` / `.observe` / `.hidden`, the round-trip lands on the
corresponding `.react` (those constructors carry operational shape
information that the kernel form deliberately discards, but their
information content is preserved as `Observation.top` / `Observation.bot`).
-/
@[expose]
def toViewMode {X : Type u} (k : Observation X) : ViewMode X :=
  .react k

@[simp] theorem toViewMode_eq_react {X : Type u} (k : Observation X) :
    toViewMode k = .react k := rfl

@[simp] theorem toObservation_toViewMode {X : Type u} (k : Observation X) :
    (toViewMode k).toObservation = k := rfl

end Observation

/--
`ViewModeContext` is the plain node context whose metadata at each node is
just one `ViewMode` of that node's move space.

This is the direct multiparty local-view analogue of the two-party
`Interaction.TwoParty.RoleContext`.
More structured multiparty models usually decorate nodes by richer metadata
and then project that metadata to `ViewMode` via `SyntaxOver.comap`.
-/
abbrev ViewModeContext : TypeTree.Node.Context.{u, u + 1} := fun X : Type u => ViewMode X

/--
`localSyntax m` is the fundamental local syntax for one fixed participant when
the node metadata already is that participant's `ViewMode`.

At a node with move space `X`, view `v : ViewMode X`, and continuation family
`Cont : X → Type`, the local node object is exactly `v.Action m Cont`.

This syntax uses the singleton agent type `PUnit`, because it describes the
endpoint of one fixed participant viewpoint rather than a whole participant
profile.
-/
def localSyntax (m : Type u → Type u) :
    SyntaxOver
      (PFunctor.Lens.id TypeTree.basePFunctor) (PUnit : Type) (fun X : Type u => ViewMode X) where
  Node _ _ view Cont := view.Action m Cont

/--
`Strategy m resolve spec ctxs Output` is the whole-tree local endpoint type for
one fixed participant in a multiparty interaction.

Inputs:
* `Γ` is any chosen node-local metadata context;
* `resolve : Γ → ViewMode` explains how the fixed participant locally sees a
  node carrying metadata `γ : Γ X`;
* `ctxs : PFunctor.FreeM.Displayed.Decoration Γ spec` supplies that metadata across the protocol
  tree.

The endpoint type is then obtained by reusing `localSyntax m` through
`SyntaxOver.comap resolve`.

So a `Strategy` here is **not** a global profile of all participants.
It is the projected local behavior of one chosen participant viewpoint.
Different multiparty communication models are recovered by choosing different
metadata contexts `Γ`, decorations `ctxs`, and resolvers `resolve`.
-/
abbrev Strategy
    (m : Type u → Type u)
    {Γ : TypeTree.Node.Context.{u, v}}
    (resolve : TypeTree.Node.ContextHom Γ (fun X : Type u => ViewMode X))
    (spec : TypeTree) (ctxs : PFunctor.FreeM.Displayed.Decoration Γ spec)
    (Output : PFunctor.FreeM.Path spec → Type u) :=
  StrategyOver ((localSyntax m).comap resolve) PUnit.unit spec ctxs Output

end Multiparty
end Interaction
