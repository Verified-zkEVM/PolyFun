/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Concurrent.Frontier
public import PolyFun.Interaction.Multiparty.Core

/-!
# Per-party observation profiles for concurrent interaction

A profile says what each party observes when a frontier event of a concurrent specification is
scheduled. It attaches a `Interaction.Multiparty.ViewMode` for every party to every atomic node of
the specification. At a `par`, a party's observation also records which side fired. Profiles are
the observation layer of distributed and adversarial semantics: the specification says which
residual subprotocols are live, and the profile says what each party learns from each event.

Profiles record observations only. Control ownership is in
`PolyFun/Interaction/Concurrent/Control.lean`, and the dynamic process semantics with per-party
views is in `PolyFun/Interaction/Concurrent/Process.lean`.

## Main definitions

* `Interaction.Concurrent.Profile`: per-party views on every atomic node of a specification.
* `Interaction.Concurrent.Profile.residual`: the profile after one frontier event.
* `Interaction.Concurrent.Profile.ObsType`: the type of a party's observation of the current
  frontier.
* `Interaction.Concurrent.Profile.observe`: the observation a party makes of one frontier event.
* `Interaction.Concurrent.Profile.frontierView`: the whole current frontier as a single
  `Interaction.Multiparty.ViewMode` on frontier events.
-/

public section

universe u

namespace Interaction
namespace Concurrent

/--
`Profile Party S` is a structural per-party local-view assignment for the
concurrent spec `S`.

Constructors mirror the concurrent syntax itself:

* `done`: no further metadata is needed for a terminated concurrent spec;
* `node views cont`: for an atomic node, each party is assigned a local view
  of the move type, together with continuation profiles for each residual
  branch;
* `par leftProfile rightProfile`: a parallel spec carries one profile for each
  concurrently live component.

This is the concurrent analogue of decorating every node of a sequential type tree,
but phrased directly over the structural concurrent syntax.
-/
inductive Profile (Party : Type u) : Spec → Type (u + 1) where
  | /-- Profile of a terminated concurrent spec. -/
    done : Profile Party .done
  | /-- Profile of an atomic node: each party gets a local view of the move
    type, and the continuation records residual profiles for each chosen move. -/
    node {Moves : Type u} {rest : Moves → Spec}
      (views : Party → Multiparty.ViewMode Moves)
      (cont : (x : Moves) → Profile Party (rest x)) :
      Profile Party (.node Moves rest)
  | /-- Profile of a parallel concurrent spec. -/
    par {left right : Spec}
      (leftProfile : Profile Party left)
      (rightProfile : Profile Party right) :
      Profile Party (.par left right)

namespace Profile

/--
`residual profile event` is the profile that remains after scheduling the
frontier event `event`.

This mirrors `Concurrent.residual` structurally:
* at an atomic node, follow the continuation profile for the chosen move;
* at a parallel node, update only the side from which the event came.
-/
def residual {Party : Type u} :
    {S : Spec} → Profile Party S → (event : Front S) → Profile Party (Concurrent.residual event)
  | .done, .done, event => nomatch event
  | .node _ _, .node _ cont, .move x => cont x
  | .par _ _, .par leftProfile rightProfile, .left event =>
      .par (residual leftProfile event) rightProfile
  | .par _ _, .par leftProfile rightProfile, .right event =>
      .par leftProfile (residual rightProfile event)

/--
`ObsType me profile` is the type of observations available to the fixed party
`me` at the *current* frontier of `profile`.

At an atomic node, this is exactly the observation type of `me`'s local view at
that node.
At a parallel node, current observations are a sum: a scheduled frontier event
comes from the left or the right component, and the observation records which
side fired together with the observation from that side.
-/
@[expose]
def ObsType {Party : Type u} (me : Party) :
    {S : Spec} → Profile Party S → Type u
  | .done, .done => PUnit
  | .node _ _, .node views _ => (views me).ObsType
  | .par _ _, .par leftProfile rightProfile =>
      Sum (ObsType me leftProfile) (ObsType me rightProfile)

/--
`observe me profile event` is the concrete observation exposed to the fixed
party `me` by the scheduled frontier event `event`.

This is computed structurally:
* at an atomic node, use the underlying `Multiparty.ViewMode.obsOf`;
* at a parallel node, tag observations by whether the event came from the left
  or right concurrent component.
-/
@[expose]
def observe {Party : Type u} (me : Party) :
    {S : Spec} → (profile : Profile Party S) → (event : Front S) → ObsType me profile
  | .done, .done, event => nomatch event
  | .node _ _, .node views _, .move x => (views me).obsOf x
  | .par _ _, .par leftProfile _, .left event => .inl (observe me leftProfile event)
  | .par _ _, .par _ rightProfile, .right event => .inr (observe me rightProfile event)

/--
`frontierView me profile` packages the entire current frontier of `profile`
into a single `Multiparty.ViewMode`.

This is useful when one wants to treat the current scheduled frontier event as a
single global move:
* atomic nodes reuse the party's underlying atomic local view, with `pick`
  collapsing to `observe` because the scheduled frontier event itself is already
  fixed;
* parallel nodes expose a `react`-form view whose observations are exactly
  `ObsType me profile`.

`frontierView` is an observation-level local view only. It gives no local process
semantics for the participant.
-/
def frontierView {Party : Type u} (me : Party) :
    {S : Spec} → (profile : Profile Party S) → Multiparty.ViewMode (Front S)
  | .done, .done => .hidden
  | .node _ _, .node views _ =>
      match views me with
      | .pick | .observe => .observe
      | .hidden => .hidden
      | .react ⟨Obs, toObs⟩ =>
          .react ⟨PLift Obs, fun
            | .move x => ⟨toObs x⟩⟩
  | .par _ _, profile =>
      .react ⟨PLift (ObsType me profile), fun e => ⟨observe me profile e⟩⟩

end Profile
end Concurrent
end Interaction
