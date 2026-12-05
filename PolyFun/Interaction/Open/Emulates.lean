/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Open.OpenTheory.PlugFactorization

/-!
# Contextual emulation relative to an observation

This module compares abstract open systems through observations of their closed composites.
An `Observation T` is an equivalence relation on the closed systems of an open theory `T`.
`Emulates real ideal Obs` says that every closing context sees `real` and `ideal` as related
by `Obs`. `UCSecure` weakens this to an existential simulator over a supplied simulator space
and context transformer. A cryptographic interpretation additionally needs probability or
computational observations and their adequacy laws, which this module does not supply.

The canonical `Observation.eq T` instantiates the framework with perfect
syntactic equality on closed systems. Other observations, for example open-process
equivalences or asymptotic computational indistinguishability, are separate
`Observation` constructions.

## Main definitions

* `Interaction.Open.Observation`: a relation on closed systems bundled with a proof that it is
  an equivalence relation.
* `Interaction.Open.Emulates`: `real` emulates `ideal` when, for every plug (context), the
  resulting closed systems are related by `Obs.rel`.
* `Interaction.Open.Observation.RespectsPlugComm`: `Obs` cannot see a closed system's two halves
  exchanging roles.
* `Interaction.Open.Observation.RespectsFactorization`: `Obs` also cannot see one component of a
  `par` or `wire` composite being absorbed into the context.
* `Interaction.Open.UCSecure`: some simulator transforms every context so that the closed ideal
  system is `Obs.rel`-related to the closed real system.

## Main statements

* `Interaction.Open.Emulates.refl`, `Interaction.Open.Emulates.symm` and
  `Interaction.Open.Emulates.trans`: emulation is an equivalence, from the bundled proof in
  `Observation`.
* `Interaction.Open.Emulates.map_invariance`: adapting both sides along the same boundary
  morphism preserves emulation, in a theory with lawful `plug`.
* `Interaction.Open.Emulates.plug_invariance`: plugging both sides with the same context gives
  related closed systems.
* `Interaction.Open.Emulates.par_compose`: parallel composition preserves emulation, for an
  observation that respects factorization.
* `Interaction.Open.Emulates.wire_compose`: wired composition preserves emulation, for an
  observation that respects factorization.
* `Interaction.Open.Emulates.plug_compose`: if the protocol and the environment each emulate
  their ideal, the closed real and ideal systems are related, for an observation that respects
  plug commutation.
* `Interaction.Open.respectsFactorization_of_hasPlugFactorization`: in a theory with plug
  factorization every observation respects factorization.
* `Interaction.Open.Emulates.toUCSecure`: emulation gives UC security with the identity
  simulator.

## Implementation notes

The composition theorems take their structural input from the observation rather than from
the theory. `plug_right` and `plug_compose` need only `Observation.RespectsPlugComm`, and the
`par` and `wire` theorems need `Observation.RespectsFactorization`, which adds the `Obs.rel`
readings of `close_par_left`, `close_par_right`, `close_wire_left`, and `close_wire_right`.
A theory with plug factorization (`OpenTheory.HasPlugFactorization`, supplied
in particular by `OpenTheory.HasPlugWireFactor`) satisfies both for *every*
observation, via `respectsFactorization_of_hasPlugFactorization`, so the free
models (`Expr.theory`, `Interp.theory`) are unaffected. Stating the laws on
the observation lets a model whose coherences hold only up to a quotient take part:
the process-backed `openTheory`, whose composites differ by scheduler nodes.

Read as a family indexed by boundary, `Emulates · · Obs` is itself
closed under exactly these motions: `par_compose` and `wire_left` are the
parallel and sequential closure conditions one would assume of an abstract
indistinguishability relation. The classes make that closure the interface
instead of a consequence.

`Observation` requires a full `Equivalence`. Bundling the equivalence proof lets every UC
theorem quantify over a single parameter `Obs : Observation T` rather than threading
a relation plus separate `hRefl`/`hTrans`/`hSymm` hypotheses. The cost is
that observation relations which are *not* equivalences cannot be packaged as
`Observation T`. An example is the fixed-`ε` computational distinguishability relation
`fun c₁ c₂ => distAdvantage (sem c₁) (sem c₂) ≤ ε`, which fails transitivity
because the triangle inequality only gives `2ε`. The intended bridge from computational
security to abstract `Emulates` therefore lives at the asymptotic level (where negligible
distance is closed under sums and is a genuine equivalence), not at the
fixed-`ε` level.
-/

public section

universe u

namespace Interaction
namespace Open

variable {T : OpenTheory.{u}}

/--
`Observation T` bundles a binary relation on the closed systems of an open
theory `T` together with a proof that it is an equivalence relation.

This is the parameter slot through which different security flavors
(perfect, statistical, asymptotic computational) plug into the abstract UC
judgments `Emulates` and `UCSecure`.
-/
structure Observation (T : OpenTheory.{u}) where
  /-- The underlying binary relation on closed systems. -/
  rel : T.Closed → T.Closed → Prop
  /-- The relation is an equivalence (reflexive, symmetric, transitive). -/
  equiv : Equivalence rel

namespace Observation

/-- Perfect syntactic equality on closed systems is an observation relation. -/
def eq (T : OpenTheory.{u}) : Observation T where
  rel := Eq
  equiv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

@[simp]
theorem eq_rel {T : OpenTheory.{u}} {c₁ c₂ : T.Closed} :
    (Observation.eq T).rel c₁ c₂ ↔ c₁ = c₂ := Iff.rfl

end Observation

/--
`Emulates real ideal Obs` asserts that `real` contextually emulates
`ideal` in the open-composition theory `T`, judged by the observation
relation `Obs : Observation T`.

For every plug `K : T.Plug Δ`, the closed compositions `T.close real K`
and `T.close ideal K` are related by `Obs.rel`.

This is the definitional core of UC security: no environment can
distinguish `real` from `ideal` under the chosen observation.
-/
structure Emulates {Δ : PortBoundary} (real ideal : T.Obj Δ) (Obs : Observation T) : Prop where
  compare : ∀ K : T.Plug Δ, Obs.rel (T.close real K) (T.close ideal K)

namespace Emulates

/-- Every open system emulates itself. -/
theorem refl {Δ : PortBoundary} (Obs : Observation T) (W : T.Obj Δ) : Emulates W W Obs :=
  ⟨fun _ => Obs.equiv.refl _⟩

/-- Emulation is symmetric. -/
theorem symm {Δ : PortBoundary} {Obs : Observation T} {W₁ W₂ : T.Obj Δ}
    (h : Emulates W₁ W₂ Obs) : Emulates W₂ W₁ Obs :=
  ⟨fun K => Obs.equiv.symm (h.compare K)⟩

/-- Emulation composes transitively. -/
theorem trans {Δ : PortBoundary} {Obs : Observation T} {W₁ W₂ W₃ : T.Obj Δ}
    (h₁₂ : Emulates W₁ W₂ Obs) (h₂₃ : Emulates W₂ W₃ Obs) : Emulates W₁ W₃ Obs :=
  ⟨fun K => Obs.equiv.trans (h₁₂.compare K) (h₂₃.compare K)⟩

/--
Adapting both sides of an emulation along the same boundary morphism
preserves the emulation, provided the theory has lawful `map` and `plug`.

The key identity used is `plug (map f W) K = plug W (map (swap f) K)`,
which is the `map_plug` naturality law.
-/
theorem map_invariance [OpenTheory.IsLawfulPlug T] {Δ₁ Δ₂ : PortBoundary} {Obs : Observation T}
    (f : PortBoundary.Hom Δ₁ Δ₂) {real ideal : T.Obj Δ₁} (h : Emulates real ideal Obs) :
    Emulates (T.map f real) (T.map f ideal) Obs :=
  ⟨fun K => by
    simp only [OpenTheory.close,
      OpenTheory.map_plug f real K, OpenTheory.map_plug f ideal K]
    exact h.compare _⟩

/--
Plugging both sides of an emulation with the same additional context
preserves the emulation.

If `real` emulates `ideal` and we close both against the same plug `K`,
the resulting closed systems are still observationally equivalent. This is
immediate from the definition.
-/
theorem plug_invariance {Δ : PortBoundary} {Obs : Observation T} {real ideal : T.Obj Δ}
    (h : Emulates real ideal Obs) (K : T.Plug Δ) : Obs.rel (T.close real K) (T.close ideal K) :=
  h.compare K

end Emulates


/-! ## Observation-level factorization laws

The composition theorems below all move a component across the divide between
the system under test and its context. In a theory with plug factorization,
that motion is an equality (`close_par_left` and its siblings), and the
theorems can rewrite with it. The concrete process model `openTheory` does
not have those equalities on the nose: every binary composition prepends a
scheduler node, so regrouping one is a delay bisimulation rather than an
identity.

The classes here name the same motions as properties of the *observation*
instead of the theory. A model that cannot offer strict coherence can still
prove these exact observation-level laws directly and then gets the full
composition suite. Strict factorization is the degenerate case, recorded by
`respectsFactorization_of_hasPlugFactorization`: every theory with plug
factorization keeps the full suite.

Splitting the laws across two classes follows the same principle as the
`IsMonoidal → IsTraced → IsCompactClosed` chain in `OpenTheory`: a model
declares exactly the strength it can honestly satisfy. `RespectsPlugComm`
alone already supports `Emulates.plug_right` and `Emulates.plug_compose`.
-/

/--
`Obs.RespectsPlugComm` states that `Obs` cannot distinguish a closed system
from the same system with the roles of its two halves exchanged.

This is the weaker of the two layers. It is exactly what
`Emulates.plug_right` and `Emulates.plug_compose` consume. For a process model,
the proof must preserve every packet, action, sampler effect, or other datum
that the observation exposes; a structural activation equivalence alone does
not establish this law.
-/
class Observation.RespectsPlugComm {T : OpenTheory.{u}} (Obs : Observation T) : Prop where
  /-- Exchanging a system with its context is invisible to `Obs`. -/
  plug_comm : ∀ {Δ : PortBoundary} (W : T.Obj Δ) (K : T.Obj (PortBoundary.swap Δ)),
    Obs.rel (T.plug W K) (T.plug K W)

/--
`Obs.RespectsFactorization` states that `Obs` additionally cannot see one
component of a `par` or `wire` composite being absorbed into the context.

These are the `Obs.rel` readings of `close_par_left`, `close_par_right`,
`close_wire_left`, and `close_wire_right`. Together with the inherited
`plug_comm` they are the whole structural input to the UC composition
theorems, which is why the theorems below take this class rather than
`OpenTheory.HasPlugFactorization`.

Deliberately *not* an extension of `OpenTheory.IsCompactClosed`: the concrete
process model registers `HasUnit` and `HasIdWire`, but it instantiates only
`OpenTheory.IsLawful`: each binary composition adds a scheduler node, so the
monoidal and compact-closed laws do not hold as equalities. Requiring them here
would put the class out of its reach for no gain.
-/
class Observation.RespectsFactorization {T : OpenTheory.{u}} (Obs : Observation T) : Prop
    extends Obs.RespectsPlugComm where
  /-- Absorbing the right component of a `par` into the context is invisible
  to `Obs`. -/
  close_par_left : ∀ {Δ₁ Δ₂ : PortBoundary} (W₁ : T.Obj Δ₁) (W₂ : T.Obj Δ₂)
      (K : T.Plug (PortBoundary.tensor Δ₁ Δ₂)),
    Obs.rel (T.close (T.par W₁ W₂) K) (T.close W₁ (T.parContextLeft W₂ K))
  /-- Absorbing the left component of a `par` into the context is invisible
  to `Obs`. -/
  close_par_right : ∀ {Δ₁ Δ₂ : PortBoundary} (W₁ : T.Obj Δ₁) (W₂ : T.Obj Δ₂)
      (K : T.Plug (PortBoundary.tensor Δ₁ Δ₂)),
    Obs.rel (T.close (T.par W₁ W₂) K) (T.close W₂ (T.parContextRight W₁ K))
  /-- Absorbing the right factor of a `wire` into the context is invisible to
  `Obs`. -/
  close_wire_left : ∀ {Δ₁ Γ Δ₂ : PortBoundary} (W₁ : T.Obj (PortBoundary.tensor Δ₁ Γ))
      (W₂ : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂))
      (K : T.Plug (PortBoundary.tensor Δ₁ Δ₂)),
    Obs.rel (T.close (T.wire W₁ W₂) K) (T.close W₁ (T.wireContextLeft W₂ K))
  /-- Absorbing the left factor of a `wire` into the context is invisible to
  `Obs`. -/
  close_wire_right : ∀ {Δ₁ Γ Δ₂ : PortBoundary} (W₁ : T.Obj (PortBoundary.tensor Δ₁ Γ))
      (W₂ : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂))
      (K : T.Plug (PortBoundary.tensor Δ₁ Δ₂)),
    Obs.rel (T.close (T.wire W₁ W₂) K) (T.close W₂ (T.wireContextRight W₁ K))

/-- Every observation over a theory with plug factorization respects it, since
each law holds as an equality and `Obs.rel` is reflexive. Theories with
`HasPlugWireFactor`, including the free syntax models, are instances through
`OpenTheory.hasPlugFactorization_of_hasPlugWireFactor`, so they stay on the
full composition suite. -/
instance respectsFactorization_of_hasPlugFactorization [OpenTheory.HasPlugFactorization T]
    (Obs : Observation T) : Obs.RespectsFactorization where
  plug_comm W K := by rw [OpenTheory.plug_comm]; exact Obs.equiv.refl _
  close_par_left W₁ W₂ K := by rw [OpenTheory.close_par_left]; exact Obs.equiv.refl _
  close_par_right W₁ W₂ K := by rw [OpenTheory.close_par_right]; exact Obs.equiv.refl _
  close_wire_left W₁ W₂ K := by rw [OpenTheory.close_wire_left]; exact Obs.equiv.refl _
  close_wire_right W₁ W₂ K := by rw [OpenTheory.close_wire_right]; exact Obs.equiv.refl _

/-- Respecting plug commutation transfers along observations with the same
relation. -/
theorem Observation.RespectsPlugComm.of_rel_iff {Obs Obs' : Observation T}
    [Obs'.RespectsPlugComm] (h : ∀ c₁ c₂ : T.Closed, Obs.rel c₁ c₂ ↔ Obs'.rel c₁ c₂) :
    Obs.RespectsPlugComm where
  plug_comm W K := (h _ _).mpr (Observation.RespectsPlugComm.plug_comm (Obs := Obs') W K)

/-- Respecting factorization transfers along observations with the same
relation. -/
theorem Observation.RespectsFactorization.of_rel_iff {Obs Obs' : Observation T}
    [Obs'.RespectsFactorization] (h : ∀ c₁ c₂ : T.Closed, Obs.rel c₁ c₂ ↔ Obs'.rel c₁ c₂) :
    Obs.RespectsFactorization where
  toRespectsPlugComm := Observation.RespectsPlugComm.of_rel_iff h
  close_par_left W₁ W₂ K :=
    (h _ _).mpr (Observation.RespectsFactorization.close_par_left (Obs := Obs') W₁ W₂ K)
  close_par_right W₁ W₂ K :=
    (h _ _).mpr (Observation.RespectsFactorization.close_par_right (Obs := Obs') W₁ W₂ K)
  close_wire_left W₁ W₂ K :=
    (h _ _).mpr (Observation.RespectsFactorization.close_wire_left (Obs := Obs') W₁ W₂ K)
  close_wire_right W₁ W₂ K :=
    (h _ _).mpr (Observation.RespectsFactorization.close_wire_right (Obs := Obs') W₁ W₂ K)

/-! ## UC composition theorems -/

namespace Emulates

/-- Replacing the left component of a parallel composition preserves
emulation, with the right component and environment held fixed. -/
theorem par_left {Δ₁ Δ₂ : PortBoundary} {Obs : Observation T} [Obs.RespectsFactorization]
    {real₁ ideal₁ : T.Obj Δ₁} (h₁ : Emulates real₁ ideal₁ Obs) (W₂ : T.Obj Δ₂) :
    Emulates (T.par real₁ W₂) (T.par ideal₁ W₂) Obs :=
  ⟨fun K => Obs.equiv.trans
    (Observation.RespectsFactorization.close_par_left real₁ W₂ K)
    (Obs.equiv.trans (h₁.compare _)
      (Obs.equiv.symm (Observation.RespectsFactorization.close_par_left ideal₁ W₂ K)))⟩

/-- Replacing the right component of a parallel composition preserves
emulation, with the left component and environment held fixed. -/
theorem par_right {Δ₁ Δ₂ : PortBoundary} {Obs : Observation T} [Obs.RespectsFactorization]
    (W₁ : T.Obj Δ₁) {real₂ ideal₂ : T.Obj Δ₂} (h₂ : Emulates real₂ ideal₂ Obs) :
    Emulates (T.par W₁ real₂) (T.par W₁ ideal₂) Obs :=
  ⟨fun K => Obs.equiv.trans
    (Observation.RespectsFactorization.close_par_right W₁ real₂ K)
    (Obs.equiv.trans (h₂.compare _)
      (Obs.equiv.symm (Observation.RespectsFactorization.close_par_right W₁ ideal₂ K)))⟩

/-- **UC composition theorem for `par`**: if each component emulates its
ideal, then their parallel composition emulates the parallel composition
of ideals.

The proof uses a hybrid argument through `T.par ideal₁ real₂`, with
each step reducing to emulation of a single component via
`close_par_left` / `close_par_right`. -/
theorem par_compose {Δ₁ Δ₂ : PortBoundary} {Obs : Observation T} [Obs.RespectsFactorization]
    {real₁ ideal₁ : T.Obj Δ₁}
    {real₂ ideal₂ : T.Obj Δ₂} (h₁ : Emulates real₁ ideal₁ Obs) (h₂ : Emulates real₂ ideal₂ Obs) :
    Emulates (T.par real₁ real₂) (T.par ideal₁ ideal₂) Obs :=
  Emulates.trans (par_left h₁ real₂) (par_right ideal₁ h₂)

/-- Replacing the left factor of a wiring preserves emulation. -/
theorem wire_left {Δ₁ Γ Δ₂ : PortBoundary} {Obs : Observation T} [Obs.RespectsFactorization]
    {real₁ ideal₁ : T.Obj (PortBoundary.tensor Δ₁ Γ)} (h₁ : Emulates real₁ ideal₁ Obs)
    (W₂ : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂)) :
    Emulates (T.wire real₁ W₂) (T.wire ideal₁ W₂) Obs :=
  ⟨fun K => Obs.equiv.trans
    (Observation.RespectsFactorization.close_wire_left real₁ W₂ K)
    (Obs.equiv.trans (h₁.compare _)
      (Obs.equiv.symm (Observation.RespectsFactorization.close_wire_left ideal₁ W₂ K)))⟩

/-- Replacing the right factor of a wiring preserves emulation. -/
theorem wire_right {Δ₁ Γ Δ₂ : PortBoundary} {Obs : Observation T} [Obs.RespectsFactorization]
    (W₁ : T.Obj (PortBoundary.tensor Δ₁ Γ))
    {real₂ ideal₂ : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂)}
    (h₂ : Emulates real₂ ideal₂ Obs) : Emulates (T.wire W₁ real₂) (T.wire W₁ ideal₂) Obs :=
  ⟨fun K => Obs.equiv.trans
    (Observation.RespectsFactorization.close_wire_right W₁ real₂ K)
    (Obs.equiv.trans (h₂.compare _)
      (Obs.equiv.symm (Observation.RespectsFactorization.close_wire_right W₁ ideal₂ K)))⟩

/-- **UC composition theorem for `wire`**: if each factor emulates its
ideal, then their wired composition emulates the wired ideal. -/
theorem wire_compose {Δ₁ Γ Δ₂ : PortBoundary} {Obs : Observation T} [Obs.RespectsFactorization]
    {real₁ ideal₁ : T.Obj (PortBoundary.tensor Δ₁ Γ)}
    {real₂ ideal₂ : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂)}
    (h₁ : Emulates real₁ ideal₁ Obs) (h₂ : Emulates real₂ ideal₂ Obs) :
    Emulates (T.wire real₁ real₂) (T.wire ideal₁ ideal₂) Obs :=
  Emulates.trans (wire_left h₁ real₂) (wire_right ideal₁ h₂)

/-- Replacing the plug (environment) while keeping the protocol fixed
preserves observational equivalence, using `plug_comm` to swap
the protocol/environment roles.

Only `RespectsPlugComm` is needed: no factorization of `par` or `wire` is
involved. -/
theorem plug_right {Δ : PortBoundary} {Obs : Observation T} [Obs.RespectsPlugComm]
    (W : T.Obj Δ) {K₁ K₂ : T.Obj (PortBoundary.swap Δ)} (hK : Emulates K₁ K₂ Obs) :
    Obs.rel (T.close W K₁) (T.close W K₂) :=
  Obs.equiv.trans (Observation.RespectsPlugComm.plug_comm W K₁)
    (Obs.equiv.trans (hK.compare W)
      (Obs.equiv.symm (Observation.RespectsPlugComm.plug_comm W K₂)))

/-- **UC composition theorem for `plug`**: if the protocol emulates its
ideal and the environment emulates its ideal, then the closed real-world
execution is observationally equivalent to the closed ideal-world
execution.

The proof uses a hybrid through `T.close ideal K_real`:
step 1 is `plug_invariance` (same environment, different protocol) and
step 2 is `plug_right` (same protocol, different environment). -/
theorem plug_compose {Δ : PortBoundary} {Obs : Observation T} [Obs.RespectsPlugComm]
    {real ideal : T.Obj Δ}
    {K_real K_ideal : T.Obj (PortBoundary.swap Δ)} (hProt : Emulates real ideal Obs)
    (hEnv : Emulates K_real K_ideal Obs) : Obs.rel (T.close real K_real) (T.close ideal K_ideal) :=
  Obs.equiv.trans
    (hProt.plug_invariance K_real)
    (plug_right ideal hEnv)

end Emulates

/--
`UCSecure protocol ideal Obs SimSpace simulate` is the UC security statement
with an existential simulator.

There exists a simulator parameter `s : SimSpace` such that for every
context `K`, the closed real-world execution `T.close protocol K` is
related (under `Obs.rel`) to the closed ideal-world execution
`T.close ideal (simulate s K)`.

The simulator `simulate s` transforms the context rather than the ideal
functionality, following the standard UC convention: the simulator acts as
a wrapper around the honest context to make the ideal world look like the
real world.
-/
def UCSecure {Δ : PortBoundary} (protocol ideal : T.Obj Δ) (Obs : Observation T) (SimSpace : Type*)
    (simulate : SimSpace → T.Plug Δ → T.Plug Δ) : Prop :=
  ∃ s : SimSpace, ∀ K : T.Plug Δ,
    Obs.rel (T.close protocol K) (T.close ideal (simulate s K))

/--
Emulation implies UC security with the trivial (identity) simulator.
-/
theorem Emulates.toUCSecure {Δ : PortBoundary} {protocol ideal : T.Obj Δ} {Obs : Observation T}
    (h : Emulates protocol ideal Obs) : UCSecure protocol ideal Obs PUnit (fun _ K => K) :=
  ⟨⟨⟩, h.compare⟩

/--
UC security with identity simulation recovers emulation.
-/
theorem UCSecure.toEmulates_id {Δ : PortBoundary} {protocol ideal : T.Obj Δ} {Obs : Observation T}
    (hSec : UCSecure protocol ideal Obs PUnit (fun _ K => K)) : Emulates protocol ideal Obs :=
  let ⟨_, h⟩ := hSec; ⟨h⟩

end Open
end Interaction
