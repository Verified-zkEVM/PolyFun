/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Open.OpenSyntax.Interp
public import PolyFun.Interaction.Open.OpenSyntax.Raw

/-!
# Quotiented free model of open composition

This module defines `Expr`, the initial (quotiented) free model of
`OpenTheory`.

`Expr Atom Δ` is the quotient of the raw syntax tree `Raw Atom Δ` by the
equivalence relation `Raw.Equiv`, which identifies raw expressions that
should be equal according to the `OpenTheory` equations (functoriality of
`map`, naturality of `par`, `wire`, and `plug`, and the monoidal, wiring,
zig-zag and plug-factorization laws).

The quotient construction yields every class of the law hierarchy up to
`OpenTheory.HasPlugWireFactor` by construction: each law holds because it is a
constructor of `Raw.Equiv`.

## Main definitions

* `Interaction.Open.OpenSyntax.Expr`: quotient of `Raw` by `Raw.Equiv`.
* `Interaction.Open.OpenSyntax.Expr.mk`: canonical projection from `Raw` to `Expr`.
* `Interaction.Open.OpenSyntax.Expr.map`, `Interaction.Open.OpenSyntax.Expr.par`,
  `Interaction.Open.OpenSyntax.Expr.wire`, `Interaction.Open.OpenSyntax.Expr.plug`: lifted
  operations.
* `Interaction.Open.OpenSyntax.Expr.interpret`: interpretation into any
  `OpenTheory.HasPlugWireFactor` theory, lifted from `Raw.interpret`.
* `Interaction.Open.OpenSyntax.Expr.theory`: the free lawful `OpenTheory` over `Atom`.
* `Interaction.Open.OpenSyntax.Expr.toInterp`: embedding into the tagless-final `Interp` model.

## Main statements

* `Interaction.Open.OpenSyntax.Expr.theory_eq_quotient`: `Expr.theory` is the generic quotient
  of `Raw.theory` by `Raw.congruence`.
* `Interaction.Open.OpenSyntax.Expr.hasPlugWireFactor`: `Expr.theory` satisfies the whole law
  hierarchy strictly.
-/

public section

universe u

namespace Interaction
namespace Open
namespace OpenSyntax

/--
`Expr Atom Δ` is the free open-system expression of boundary `Δ`, generated
by primitive atoms `Atom`.

This is the quotient of `Raw Atom Δ` by the `OpenTheory` equations. Unlike the
raw syntax tree, `Expr` satisfies `map_id`, `map_comp`, and the naturality
laws, so it forms a lawful `OpenTheory`.

For pattern matching on the underlying syntax, project to `Raw` via
`Quotient.liftOn` or work with `Raw` directly.
-/
@[expose]
def Expr (Atom : PortBoundary → Type u) (Δ : PortBoundary) : Type (u + 1) :=
  Quotient (Raw.setoid Atom Δ)

namespace Expr

/--
Project a raw expression into the quotiented `Expr`.
-/
@[expose]
def mk {Atom : PortBoundary → Type u} {Δ : PortBoundary}
    (e : Raw Atom Δ) : Expr Atom Δ :=
  Quotient.mk _ e

/--
Inject a primitive open component.
-/
@[expose]
def atom {Atom : PortBoundary → Type u} {Δ : PortBoundary}
    (a : Atom Δ) : Expr Atom Δ :=
  mk (.atom a)

/--
Adapt the exposed boundary along a structural morphism.
-/
@[expose]
def map {Atom : PortBoundary → Type u} {Δ₁ Δ₂ : PortBoundary}
    (f : PortBoundary.Hom Δ₁ Δ₂)
    (e : Expr Atom Δ₁) : Expr Atom Δ₂ :=
  Quotient.liftOn e (fun r => mk (.map f r))
    (fun _ _ h => Quotient.sound (Raw.Equiv.congr_map h))

/--
Place two open systems side by side.
-/
@[expose]
def par {Atom : PortBoundary → Type u} {Δ₁ Δ₂ : PortBoundary}
    (e₁ : Expr Atom Δ₁) (e₂ : Expr Atom Δ₂) :
    Expr Atom (PortBoundary.tensor Δ₁ Δ₂) :=
  Quotient.liftOn₂ e₁ e₂ (fun r₁ r₂ => mk (.par r₁ r₂))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (Raw.Equiv.congr_par h₁ h₂))

/--
Connect one shared boundary between two open systems.
-/
@[expose]
def wire {Atom : PortBoundary → Type u} {Δ₁ Γ Δ₂ : PortBoundary}
    (e₁ : Expr Atom (PortBoundary.tensor Δ₁ Γ))
    (e₂ : Expr Atom (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂)) :
    Expr Atom (PortBoundary.tensor Δ₁ Δ₂) :=
  Quotient.liftOn₂ e₁ e₂ (fun r₁ r₂ => mk (.wire r₁ r₂))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (Raw.Equiv.congr_wire h₁ h₂))

/--
The identity wire (coevaluation) on boundary `Γ`.
-/
@[expose]
def idWire {Atom : PortBoundary → Type u} (Γ : PortBoundary) :
    Expr Atom (PortBoundary.tensor (PortBoundary.swap Γ) Γ) :=
  mk (.idWire Γ)

/--
Close an open system against a matching context.
Derived from `wire` and `map`, mirroring `Raw.plug`.
-/
@[expose]
def plug {Atom : PortBoundary → Type u} {Δ : PortBoundary}
    (e : Expr Atom Δ) (k : Expr Atom (PortBoundary.swap Δ)) :
    Expr Atom PortBoundary.empty :=
  Expr.map (PortBoundary.Equiv.tensorEmptyLeft PortBoundary.empty).toHom
    (Expr.wire
      (Expr.map (PortBoundary.Equiv.tensorEmptyLeft Δ).symm.toHom e)
      (Expr.map (PortBoundary.Equiv.tensorEmptyRight
        (PortBoundary.swap Δ)).symm.toHom k))

/--
The monoidal unit (closed system with no boundary).
Derived from `idWire` and `map`, mirroring `Raw.unit`.
-/
@[expose]
def unit {Atom : PortBoundary → Type u} : Expr Atom PortBoundary.empty :=
  Expr.map (PortBoundary.Equiv.tensorEmptyLeft PortBoundary.empty).toHom
    (Expr.idWire PortBoundary.empty)

/--
Interpret a quotiented expression in a target theory with the full
plug-wire factorization structure.

Well-defined on the quotient because `Raw.Equiv.interpret_eq` shows that
equivalent raw expressions interpret the same way in any such theory.
-/
@[expose]
def interpret {Atom : PortBoundary → Type u} {Δ : PortBoundary}
    (e : Expr Atom Δ)
    (T : OpenTheory)
    [hT : OpenTheory.HasPlugWireFactor T]
    (interp : ∀ {Δ : PortBoundary}, Atom Δ → T.Obj Δ) :
    T.Obj Δ :=
  Quotient.liftOn e
    (fun r => r.interpret T interp OpenTheory.HasIdWire.idWire)
    (fun _ _ h => Raw.Equiv.interpret_eq h T interp)

@[simp]
theorem interpret_mk {Atom : PortBoundary → Type u} {Δ : PortBoundary}
    (r : Raw Atom Δ)
    (T : OpenTheory)
    [OpenTheory.HasPlugWireFactor T]
    (interp : ∀ {Δ : PortBoundary}, Atom Δ → T.Obj Δ) :
    (mk r).interpret T interp =
      r.interpret T interp OpenTheory.HasIdWire.idWire :=
  rfl

@[simp]
theorem interpret_atom {Atom : PortBoundary → Type u} {Δ : PortBoundary}
    (a : Atom Δ)
    (T : OpenTheory)
    [OpenTheory.HasPlugWireFactor T]
    (interp : ∀ {Δ : PortBoundary}, Atom Δ → T.Obj Δ) :
    (Expr.atom a).interpret T interp = interp a :=
  rfl

@[simp]
theorem interpret_map {Atom : PortBoundary → Type u} {Δ₁ Δ₂ : PortBoundary}
    (f : PortBoundary.Hom Δ₁ Δ₂)
    (e : Expr Atom Δ₁)
    (T : OpenTheory)
    [OpenTheory.HasPlugWireFactor T]
    (interp : ∀ {Δ : PortBoundary}, Atom Δ → T.Obj Δ) :
    (Expr.map f e).interpret T interp = T.map f (e.interpret T interp) :=
  Quotient.inductionOn e fun _ => rfl

@[simp]
theorem interpret_par {Atom : PortBoundary → Type u} {Δ₁ Δ₂ : PortBoundary}
    (e₁ : Expr Atom Δ₁)
    (e₂ : Expr Atom Δ₂)
    (T : OpenTheory)
    [OpenTheory.HasPlugWireFactor T]
    (interp : ∀ {Δ : PortBoundary}, Atom Δ → T.Obj Δ) :
    (Expr.par e₁ e₂).interpret T interp =
      T.par (e₁.interpret T interp) (e₂.interpret T interp) :=
  Quotient.inductionOn₂ e₁ e₂ fun _ _ => rfl

@[simp]
theorem interpret_wire {Atom : PortBoundary → Type u}
    {Δ₁ Γ Δ₂ : PortBoundary}
    (e₁ : Expr Atom (PortBoundary.tensor Δ₁ Γ))
    (e₂ : Expr Atom (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂))
    (T : OpenTheory)
    [OpenTheory.HasPlugWireFactor T]
    (interp : ∀ {Δ : PortBoundary}, Atom Δ → T.Obj Δ) :
    (Expr.wire e₁ e₂).interpret T interp =
      T.wire (e₁.interpret T interp) (e₂.interpret T interp) :=
  Quotient.inductionOn₂ e₁ e₂ fun _ _ => rfl

@[simp]
theorem interpret_idWire {Atom : PortBoundary → Type u}
    (Γ : PortBoundary)
    (T : OpenTheory)
    [OpenTheory.HasPlugWireFactor T]
    (interp : ∀ {Δ : PortBoundary}, Atom Δ → T.Obj Δ) :
    (Expr.idWire Γ : Expr Atom _).interpret T interp =
      OpenTheory.HasIdWire.idWire (T := T) Γ :=
  rfl

@[simp]
theorem interpret_plug {Atom : PortBoundary → Type u} {Δ : PortBoundary}
    (e : Expr Atom Δ)
    (k : Expr Atom (PortBoundary.swap Δ))
    (T : OpenTheory)
    [OpenTheory.HasPlugWireFactor T]
    (interp : ∀ {Δ : PortBoundary}, Atom Δ → T.Obj Δ) :
    (Expr.plug e k).interpret T interp =
      T.plug (e.interpret T interp) (k.interpret T interp) := by
  simp only [Expr.plug, interpret_map, interpret_wire]
  exact (OpenTheory.plug_eq_wire _ _).symm

@[simp]
theorem interpret_unit {Atom : PortBoundary → Type u}
    (T : OpenTheory)
    [OpenTheory.HasPlugWireFactor T]
    (interp : ∀ {Δ : PortBoundary}, Atom Δ → T.Obj Δ) :
    (Expr.unit : Expr Atom _).interpret T interp =
      OpenTheory.HasUnit.unit (T := T) := by
  simp only [Expr.unit]
  exact OpenTheory.unit_eq.symm

/-! ## The free lawful theory as a quotient -/

/-- The free lawful theory on `Atom`, with its carrier and basic operations
presented through the `Expr` API. It is definitionally the quotient of
`Raw.theory` by `Raw.congruence`; plugging agrees with the derived `Expr.plug`
operation by `theory_plug`. -/
abbrev theory (Atom : PortBoundary → Type u) : OpenTheory.{u + 1} where
  Obj := Expr Atom
  map := Expr.map
  par := Expr.par
  wire := Expr.wire
  plug := ((Raw.theory Atom).quotient (Raw.congruence Atom)).plug

/-- The expression theory is the generic quotient of the raw theory. -/
theorem theory_eq_quotient (Atom : PortBoundary → Type u) :
    theory Atom = (Raw.theory Atom).quotient (Raw.congruence Atom) :=
  rfl

/-! The law instances follow the class hierarchy from data to derived laws.
`inferInstanceAs` then reuses the earlier unit and identity-wire instances in
each stronger class, so consumers see the same data along every instance path. -/

instance lawfulMap (Atom : PortBoundary → Type u) :
    OpenTheory.IsLawfulMap (theory Atom) :=
  inferInstanceAs (OpenTheory.IsLawfulMap ((Raw.theory Atom).quotient (Raw.congruence Atom)))

instance lawfulPar (Atom : PortBoundary → Type u) :
    OpenTheory.IsLawfulPar (theory Atom) :=
  inferInstanceAs (OpenTheory.IsLawfulPar ((Raw.theory Atom).quotient (Raw.congruence Atom)))

instance lawfulWire (Atom : PortBoundary → Type u) :
    OpenTheory.IsLawfulWire (theory Atom) :=
  inferInstanceAs (OpenTheory.IsLawfulWire ((Raw.theory Atom).quotient (Raw.congruence Atom)))

instance lawfulPlug (Atom : PortBoundary → Type u) :
    OpenTheory.IsLawfulPlug (theory Atom) :=
  inferInstanceAs (OpenTheory.IsLawfulPlug ((Raw.theory Atom).quotient (Raw.congruence Atom)))

instance lawful (Atom : PortBoundary → Type u) :
    OpenTheory.IsLawful (theory Atom) :=
  inferInstanceAs (OpenTheory.IsLawful ((Raw.theory Atom).quotient (Raw.congruence Atom)))

instance hasUnit (Atom : PortBoundary → Type u) :
    OpenTheory.HasUnit (theory Atom) :=
  inferInstanceAs (OpenTheory.HasUnit ((Raw.theory Atom).quotient (Raw.congruence Atom)))

instance hasIdWire (Atom : PortBoundary → Type u) :
    OpenTheory.HasIdWire (theory Atom) :=
  inferInstanceAs (OpenTheory.HasIdWire ((Raw.theory Atom).quotient (Raw.congruence Atom)))

instance isMonoidal (Atom : PortBoundary → Type u) :
    OpenTheory.IsMonoidal (theory Atom) :=
  inferInstanceAs (OpenTheory.IsMonoidal ((Raw.theory Atom).quotient (Raw.congruence Atom)))

instance isTraced (Atom : PortBoundary → Type u) :
    OpenTheory.IsTraced (theory Atom) :=
  inferInstanceAs (OpenTheory.IsTraced ((Raw.theory Atom).quotient (Raw.congruence Atom)))

instance isCompactClosed (Atom : PortBoundary → Type u) :
    OpenTheory.IsCompactClosed (theory Atom) :=
  inferInstanceAs (OpenTheory.IsCompactClosed ((Raw.theory Atom).quotient (Raw.congruence Atom)))

instance hasPlugWireFactor (Atom : PortBoundary → Type u) :
    OpenTheory.HasPlugWireFactor (theory Atom) :=
  inferInstanceAs (OpenTheory.HasPlugWireFactor ((Raw.theory Atom).quotient (Raw.congruence Atom)))

/-! The operations of the quotient theory are the lifted operations on classes.
The statements quantify over the theory's own objects so that they rewrite
goals phrased in terms of the theory, as the sub-theory fields are. -/

@[simp]
theorem theory_map {Atom : PortBoundary → Type u} {Δ₁ Δ₂ : PortBoundary}
    (f : PortBoundary.Hom Δ₁ Δ₂) (e : (theory Atom).Obj Δ₁) :
    (theory Atom).map f e = Expr.map f e :=
  rfl

@[simp]
theorem theory_par {Atom : PortBoundary → Type u} {Δ₁ Δ₂ : PortBoundary}
    (e₁ : (theory Atom).Obj Δ₁) (e₂ : (theory Atom).Obj Δ₂) :
    (theory Atom).par e₁ e₂ = Expr.par e₁ e₂ :=
  rfl

@[simp]
theorem theory_wire {Atom : PortBoundary → Type u} {Δ₁ Γ Δ₂ : PortBoundary}
    (e₁ : (theory Atom).Obj (PortBoundary.tensor Δ₁ Γ))
    (e₂ : (theory Atom).Obj (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂)) :
    (theory Atom).wire e₁ e₂ = Expr.wire e₁ e₂ :=
  rfl

@[simp]
theorem theory_plug {Atom : PortBoundary → Type u} {Δ : PortBoundary}
    (e : (theory Atom).Obj Δ) (k : (theory Atom).Obj (PortBoundary.swap Δ)) :
    (theory Atom).plug e k = Expr.plug e k :=
  Quotient.inductionOn₂' e k fun _ _ => rfl

@[simp]
theorem theory_unit {Atom : PortBoundary → Type u} :
    OpenTheory.HasUnit.unit (T := theory Atom) = Expr.unit :=
  rfl

@[simp]
theorem theory_idWire {Atom : PortBoundary → Type u} (Γ : PortBoundary) :
    OpenTheory.HasIdWire.idWire (T := theory Atom) Γ = Expr.idWire Γ :=
  rfl

/-! ## Bridge: Expr → Interp -/

/--
Embed a quotiented expression into the tagless-final representation.

Well-defined on the quotient because equivalent raw expressions interpret the
same way in every `HasPlugWireFactor` theory (which is exactly what `Interp.ext`
requires).
-/
@[expose]
def toInterp {Atom : PortBoundary → Type u} {Δ : PortBoundary}
    (e : Expr Atom Δ) : Interp Atom Δ :=
  Quotient.liftOn e
    (fun r => ⟨fun T hCC interp => r.interpret T interp hCC.idWire⟩)
    (fun _ _ h => Interp.ext (fun T hCC interp =>
      @Raw.Equiv.interpret_eq _ _ _ _ h T hCC interp))

@[simp]
theorem toInterp_mk {Atom : PortBoundary → Type u} {Δ : PortBoundary}
    (r : Raw Atom Δ) :
    (mk r).toInterp = (⟨fun T hCC interp =>
      r.interpret T interp hCC.idWire⟩ : Interp Atom Δ) :=
  rfl

@[simp]
theorem toInterp_atom {Atom : PortBoundary → Type u} {Δ : PortBoundary}
    (a : Atom Δ) :
    (Expr.atom a).toInterp = Interp.atom (Atom := Atom) a := by
  ext T hT interp; rfl

@[simp]
theorem toInterp_map {Atom : PortBoundary → Type u} {Δ₁ Δ₂ : PortBoundary}
    (f : PortBoundary.Hom Δ₁ Δ₂) (e : Expr Atom Δ₁) :
    (Expr.map f e).toInterp = Interp.map f e.toInterp :=
  Quotient.inductionOn e fun _ => Interp.ext fun _ _ _ => rfl

@[simp]
theorem toInterp_par {Atom : PortBoundary → Type u} {Δ₁ Δ₂ : PortBoundary}
    (e₁ : Expr Atom Δ₁) (e₂ : Expr Atom Δ₂) :
    (Expr.par e₁ e₂).toInterp = Interp.par e₁.toInterp e₂.toInterp :=
  Quotient.inductionOn₂ e₁ e₂ fun _ _ => Interp.ext fun _ _ _ => rfl

@[simp]
theorem toInterp_wire {Atom : PortBoundary → Type u}
    {Δ₁ Γ Δ₂ : PortBoundary}
    (e₁ : Expr Atom (PortBoundary.tensor Δ₁ Γ))
    (e₂ : Expr Atom (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂)) :
    (Expr.wire e₁ e₂).toInterp = Interp.wire e₁.toInterp e₂.toInterp :=
  Quotient.inductionOn₂ e₁ e₂ fun _ _ => Interp.ext fun _ _ _ => rfl

@[simp]
theorem toInterp_idWire {Atom : PortBoundary → Type u}
    (Γ : PortBoundary) :
    (Expr.idWire Γ : Expr Atom _).toInterp = Interp.idWire Γ := by
  ext T hT interp; rfl

@[simp]
theorem toInterp_plug {Atom : PortBoundary → Type u} {Δ : PortBoundary}
    (e : Expr Atom Δ) (k : Expr Atom (PortBoundary.swap Δ)) :
    (Expr.plug e k).toInterp = Interp.plug e.toInterp k.toInterp :=
  Quotient.inductionOn₂ e k fun r₁ r₂ =>
    Interp.ext fun T hT interp => by
      change (Raw.plug r₁ r₂).interpret T interp hT.idWire =
        T.plug (r₁.interpret T interp hT.idWire) (r₂.interpret T interp hT.idWire)
      simp only [Raw.interpret]
      exact (OpenTheory.plug_eq_wire (T := T)
        (r₁.interpret T interp hT.idWire) (r₂.interpret T interp hT.idWire)).symm

@[simp]
theorem toInterp_unit {Atom : PortBoundary → Type u} :
    (Expr.unit : Expr Atom _).toInterp = Interp.unit := by
  ext T hT interp
  change (Raw.unit (Atom := Atom)).interpret T interp hT.idWire = _
  simp [Raw.interpret, Interp.unit, OpenTheory.unit_eq]

end Expr

end OpenSyntax
end Open
end Interaction
