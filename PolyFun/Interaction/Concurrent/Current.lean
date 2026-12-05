/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Concurrent.Control
public import PolyFun.Interaction.Concurrent.Profile

/-!
# Current local views of concurrent frontier events

The current local view of a party says how that party takes part in the next frontier event of a
concurrent specification: it chooses the event, or it observes some part of it. The file computes
this view from the control tree (`Interaction.Concurrent.Control`), which records who decides, and
the observation profile (`Interaction.Concurrent.Profile`), which records what each party sees:

* the party that controls the next decision gets the view `pick`;
* every other party gets the observation view that the profile gives for the current frontier.

At a `par` with two live sides, the scheduler picks the whole frontier event `Front S`. When only
one side is live, control and views pass to that side. Together these say who chooses next and
what everyone else learns, one event at a time.

## Main definitions

* `Interaction.Concurrent.Current.view`: the current local view of one party on the next frontier
  event.
* `Interaction.Concurrent.Current.ObsType`: the type of that party's current observation.
* `Interaction.Concurrent.Current.observe`: the observation that party makes of one frontier
  event.
* `Interaction.Concurrent.Current.residualView`: the party's local view after one frontier event.
-/

public section

universe u

namespace Interaction
namespace Concurrent
namespace Current

/-- The party currently controlling the next decision in the concurrent control
tree. This is just `Control.current?`, re-exported here because the present
module treats `Control` and `Profile` together as the current-step interface. -/
abbrev controller? {Party : Type u} {S : Spec} (control : Control Party S) : Option Party :=
  Control.current? control

/-- The party currently controlling a genuine scheduling choice between two live
concurrent components, when such a choice exists. This is just
`Control.scheduler?`, re-exported here for the combined current-step interface. -/
abbrev scheduler? {Party : Type u} {S : Spec} (control : Control Party S) : Option Party :=
  Control.scheduler? control

/--
If a concurrent control tree is not live, then its frontier type is empty: the
tree is live exactly when its spec is (`Control.isLive_iff`), and a spec that is
not live has no frontier event (`isEmpty_of_not_live`).
-/
private theorem isEmpty_front_of_not_isLive {Party : Type u} {S : Spec}
    (control : Control Party S) (h : ¬ control.IsLive) : IsEmpty (Front S) :=
  ⟨isEmpty_of_not_live ((Control.isLive_iff control).not.mp h)⟩

/--
Lift a local view on the left frontier into the full frontier of a parallel
spec whose right side is known to have no enabled events.

This preserves the meaning of the local view while avoiding a spurious right
branch tag in the observation when the right side is dead.
-/
private def liftLeftView {left right : Spec} (rightEmpty : IsEmpty (Front right)) :
    Multiparty.ViewMode (Front left) → Multiparty.ViewMode (Front (.par left right))
  | .pick => .pick
  | .observe => .observe
  | .hidden => .hidden
  | .react ⟨Obs, toObs⟩ =>
      .react ⟨Obs, fun
        | .left event => toObs event
        | .right event => False.elim (rightEmpty.false event)⟩

/--
Lift a local view on the right frontier into the full frontier of a parallel
spec whose left side is known to have no enabled events.

This preserves the meaning of the local view while avoiding a spurious left
branch tag in the observation when the left side is dead.
-/
private def liftRightView {left right : Spec} (leftEmpty : IsEmpty (Front left)) :
    Multiparty.ViewMode (Front right) → Multiparty.ViewMode (Front (.par left right))
  | .pick => .pick
  | .observe => .observe
  | .hidden => .hidden
  | .react ⟨Obs, toObs⟩ =>
      .react ⟨Obs, fun
        | .left event => False.elim (leftEmpty.false event)
        | .right event => toObs event⟩

/--
`view me control profile` is the current local view of the next frontier event
for the fixed party `me`.

It is computed from both control and observation structure:

* at an atomic node, the owner recorded by `control` gets `pick`, while every
  other party gets the frontier observation induced by `profile`;
* at a parallel node with two live sides, the scheduler recorded by `control`
  gets `pick` on the full frontier event type, while every other party gets
  the profile-induced frontier observation;
* at a parallel node with exactly one live side, control collapses to that
  side's current local view and is then lifted back to the full frontier type
  without introducing a spurious branch tag from the dead side;
* at `done`, and at a parallel node with no live side, everyone is `hidden`.
-/
def view {Party : Type u} [DecidableEq Party] (me : Party) :
    {S : Spec} → Control Party S → Profile Party S → Multiparty.ViewMode (Front S)
  | .done, .done, .done => .hidden
  | .node _ _, .node owner _, profile =>
      if me = owner then .pick else Profile.frontierView me profile
  | .par left right, .par scheduler leftControl rightControl,
      profile@(.par leftProfile rightProfile) =>
      if hLeft : leftControl.IsLive then
        if hRight : rightControl.IsLive then
          if me = scheduler then .pick else Profile.frontierView me profile
        else
          let rightEmpty : IsEmpty (Front right) :=
            isEmpty_front_of_not_isLive rightControl hRight
          liftLeftView rightEmpty (view me leftControl leftProfile)
      else
        if rightControl.IsLive then
          let leftEmpty : IsEmpty (Front left) :=
            isEmpty_front_of_not_isLive leftControl hLeft
          liftRightView leftEmpty (view me rightControl rightProfile)
        else .hidden

/--
`ObsType me control profile` is the type of the current local observation
available to the fixed party `me` for the next frontier event.

This is just the observation type of `Current.view me control profile`.
-/
abbrev ObsType {Party : Type u} [DecidableEq Party] (me : Party) {S : Spec}
    (control : Control Party S) (profile : Profile Party S) : Type (u + 1) :=
  (view me control profile).ObsType

/--
`observe me control profile event` is the current local observation exposed to
the fixed party `me` by the concrete frontier event `event`.

If `me` is currently the active controller, this returns the full frontier event
itself. Otherwise, it returns the profile-induced observation of that frontier
event.
-/
def observe {Party : Type u} [DecidableEq Party] (me : Party) :
    {S : Spec} → (control : Control Party S) → (profile : Profile Party S) →
      (event : Front S) → ObsType me control profile
  | _, control, profile, event => (view me control profile).obsOf event

/--
`residualView me control profile event` is the current local view of the fixed
party `me` after scheduling the frontier event `event`.

This is defined by first transporting both control and profile through the
event, then recomputing the current local view of the residual concurrent
interaction.
-/
def residualView {Party : Type u} [DecidableEq Party] (me : Party) :
    {S : Spec} → (control : Control Party S) → (profile : Profile Party S) →
      (event : Front S) → Multiparty.ViewMode (Front (Concurrent.residual event))
  | _, control, profile, event =>
      view me (Control.residual control event) (Profile.residual profile event)

end Current
end Concurrent
end Interaction
