/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.Control.Coalgebra
public import PolyFun.PFunctor.Lens.Basic

/-!
# Dynamical systems as dependent lenses

A `p`-dynamical system with states `S` is a machine that exposes a position of the interface `p`
at each state and moves to a next state when it receives a direction at that position. Following
Niu and Spivak (Chapter 4), PolyFun defines it as a dependent lens from the state monomial
`selfMonomial S` (the polynomial `S y^ S`) to `p`. `DynSystem S p` is an abbreviation of
`Lens (selfMonomial S) p`. Every `PFunctor.Lens` combinator and lemma therefore applies to
dynamical systems directly: wrapping a system along a lens is lens composition. The lens's
position map is the system's `expose`, valued in the positions `p.A`, and its direction map is
`update`, which takes a direction `p.B (expose s)` to the next state. Packaged as
`out : S → p.Obj S`, a dynamical system is a coalgebra of the extension functor of `p`
(`DynSystem.coalg`).

The file also defines the concrete steps of a system and relations between the steps of two
systems, which state how the steps of two runs must match. Moore machines,
deterministic automata and closed systems are the special cases over a monomial interface
`O y^ I` and over `y`. The file also defines three named systems of Niu and Spivak's Chapter 4:
memoryless Moore machines, halting automata over `y^ A + 1`, and the system of a graph over its
emanation polynomial.

## Main definitions

* `PFunctor.DynSystem`: a `p`-dynamical system with state type `S`.
* `PFunctor.DynSystem.expose`, `PFunctor.DynSystem.update`: the position exposed at a state, and
  the next state for a direction at that position.
* `PFunctor.DynSystem.coalg`: the system as a coalgebra of `p.Obj`.
* `PFunctor.DynSystem.Step`: a source state together with one direction available there.
* `PFunctor.DynSystem.StepRel`: a relation between the steps of two systems, with identity,
  composition, reversal and the synchronized relation `PFunctor.DynSystem.StepRel.sync`.
* `PFunctor.DynSystem.Machine`: a dynamical system with its state type bundled.
* `PFunctor.MooreMachine`: a system over `O y^ I`, with output map and transition function.
* `PFunctor.DeterministicAutomaton`: a Moore machine with a start state.
* `PFunctor.MooreMachine.memoryless`: the Moore machine of a function, whose next state is the
  function's value at the last input (Example 4.9).
* `PFunctor.HaltingAutomaton`, `PFunctor.MooreMachine.toHalting`: a system over `y^ A + 1`, and
  the halting automaton of a Moore machine with Boolean output (Example 4.21).
* `PFunctor.emanation`, `PFunctor.DynSystem.ofGraph`: the emanation polynomial of a graph and the
  system that moves along its edges (Definition 4.25, Example 4.26).
* `PFunctor.Closed`, `PFunctor.Closed.iterate`: a system over `y`, and its state after `n` steps.

The combinators that build systems out of other systems (parallel product, wrappers, wiring
diagrams) are in `PolyFun/PFunctor/Dynamical/Combinators.lean`. Runs are in
`PolyFun/PFunctor/Dynamical/Run.lean`, and behaviour trees in
`PolyFun/PFunctor/Dynamical/Trajectory.lean`.

## References

Niu and Spivak [NS24]; see `REFERENCES.md`.
-/

@[expose] public section

universe u u₁ u₂ u₃ u₄ uA uB uA₂ uB₂ uA₃ uB₃ uA₄ uB₄ uO uI

namespace PFunctor

/-- A **`p`-dynamical system with states `S`** (Niu–Spivak §4.2, Def 4.18): a dependent
lens `selfMonomial S ⟹ p`. Under the dynamical accessors this is

* `expose : S → p.A`: the position the system presents at a state (the lens's
  position map `toFunA`), and
* `update : (s : S) → p.B (expose s) → S`: the next state, given a direction at
  the exposed position (the lens's direction map `toFunB`).

Because the identification is definitional, lens combinators, lens equalities, and
the lens composition `∘ₗ` apply to dynamical systems directly. -/
abbrev DynSystem (S : Type u) (p : PFunctor.{uA, uB}) : Type _ :=
  Lens (selfMonomial S) p

namespace DynSystem

variable {S : Type u} {p : PFunctor.{uA, uB}} {q : PFunctor.{uA₂, uB₂}}

/-- The position exposed at each state (the "output" of the system): the lens's
position map under its dynamical name. -/
def expose (s : DynSystem S p) : S → p.A := s.toFunA

/-- The transition: given a direction at the exposed position, the next state.
The lens's direction map under its dynamical name. -/
def update (s : DynSystem S p) : (st : S) → p.B (s.expose st) → S := s.toFunB

/-- Build a dynamical system from its dynamical data; definitionally `Lens.mk`
(and so also writable as `expose ⇆ update`). -/
def mk' (expose : S → p.A) (update : (st : S) → p.B (expose st) → S) :
    DynSystem S p :=
  expose ⇆ update

@[simp] theorem expose_mk' (e : S → p.A) (t : (st : S) → p.B (e st) → S) :
    (mk' e t).expose = e := rfl

@[simp] theorem update_mk' (e : S → p.A) (t : (st : S) → p.B (e st) → S) :
    (mk' e t).update = t := rfl

/-- Normalize the lens position map of a dynamical system to `expose`. -/
@[simp] theorem toFunA_eq_expose (s : DynSystem S p) : s.toFunA = s.expose := rfl

/-- Normalize the lens direction map of a dynamical system to `update`. -/
@[simp] theorem toFunB_eq_update (s : DynSystem S p) : s.toFunB = s.update := rfl

/-! ## The coalgebra structure map -/

/-- The coalgebra structure map of a dynamical system: at each state, the exposed
position together with the transition function at that position. A `DynSystem S p`
is exactly a coalgebra `S → p.Obj S` of the extension functor of `p`, unpacked
into the `expose` / `update` accessors. -/
def out (s : DynSystem S p) (st : S) : p.Obj S := ⟨s.expose st, s.update st⟩

@[simp] theorem out_fst (s : DynSystem S p) (st : S) : (s.out st).1 = s.expose st := rfl

@[simp] theorem out_snd (s : DynSystem S p) (st : S) (d : p.B (s.expose st)) :
    (s.out st).2 d = s.update st d := rfl

/-- Every dynamical system is an F-coalgebra of its interface's extension functor. -/
abbrev coalg (s : DynSystem S p) : Coalg p.Obj S := ⟨s.out⟩

/-! ## Concrete steps and step relations -/

/-- A concrete step offered by `s`: its source state together with one
direction available at the position exposed by that state. The target state is
determined by `s.update`, so it is not stored separately. -/
abbrev Step (s : DynSystem S p) := Σ st : S, p.B (s.expose st)

namespace Step

/-- The source state of a concrete step. -/
abbrev source {s : DynSystem S p} (step : s.Step) : S := step.1

/-- The direction selected by a concrete step at its source state. -/
abbrev direction {s : DynSystem S p} (step : s.Step) : p.B (s.expose step.source) := step.2

/-- The target state determined by executing a concrete step. -/
def target {s : DynSystem S p} (step : s.Step) : S :=
  s.update step.source step.direction

end Step

/-- A relation between concrete steps of two dynamical systems. Unlike a
relation on bare directions, the source states are explicit first-class data. -/
abbrev StepRel {S₁ : Type u₁} {S₂ : Type u₂}
    (s₁ : DynSystem S₁ p) (s₂ : DynSystem S₂ q) :=
  s₁.Step → s₂.Step → Prop

namespace StepRel

variable {S₁ : Type u₁} {S₂ : Type u₂}
  {s₁ : DynSystem S₁ p} {s₂ : DynSystem S₂ q}

/-- Equality of concrete steps, the identity for relational composition. -/
def id (s : DynSystem S p) : StepRel s s := Eq

@[simp] theorem id_apply (s : DynSystem S p) (step₁ step₂ : s.Step) :
    id s step₁ step₂ ↔ step₁ = step₂ := Iff.rfl

/-- Relational composition of step relations: Mathlib's `Relation.Comp`. -/
def comp {S₃ : Type u₃} {r : PFunctor.{uA₃, uB₃}} {s₃ : DynSystem S₃ r}
    (first : StepRel s₁ s₂) (second : StepRel s₂ s₃) : StepRel s₁ s₃ :=
  Relation.Comp first second

@[simp] theorem comp_apply {S₃ : Type u₃} {r : PFunctor.{uA₃, uB₃}} {s₃ : DynSystem S₃ r}
    (first : StepRel s₁ s₂) (second : StepRel s₂ s₃)
    (step₁ : s₁.Step) (step₃ : s₃.Step) :
    comp first second step₁ step₃ ↔
      ∃ step₂, first step₁ step₂ ∧ second step₂ step₃ := Iff.rfl

@[simp] theorem comp_id (rel : StepRel s₁ s₂) :
    comp rel (id s₂) = rel :=
  Relation.comp_eq

@[simp] theorem id_comp (rel : StepRel s₁ s₂) :
    comp (id s₁) rel = rel :=
  Relation.eq_comp

/-- Relational composition of concrete-step relations is associative. -/
theorem comp_assoc {S₃ : Type u₃} {S₄ : Type u₄}
    {r : PFunctor.{uA₃, uB₃}} {t : PFunctor.{uA₄, uB₄}}
    {s₃ : DynSystem S₃ r} {s₄ : DynSystem S₄ t}
    (first : StepRel s₁ s₂) (second : StepRel s₂ s₃) (third : StepRel s₃ s₄) :
    comp (comp first second) third = comp first (comp second third) :=
  Relation.comp_assoc

/-- Reverse a step relation by flipping its arguments: `flip`. -/
def reverse (rel : StepRel s₁ s₂) : StepRel s₂ s₁ := flip rel

@[simp] theorem reverse_apply (rel : StepRel s₁ s₂) (step₂ : s₂.Step) (step₁ : s₁.Step) :
    reverse rel step₂ step₁ ↔ rel step₁ step₂ := Iff.rfl

@[simp] theorem reverse_reverse (rel : StepRel s₁ s₂) : reverse (reverse rel) = rel := rfl

@[simp] theorem reverse_id (s : DynSystem S p) : reverse (id s) = id s := by
  funext step₁ step₂
  exact propext eq_comm

@[simp] theorem reverse_top :
    reverse (⊤ : StepRel s₁ s₂) = (⊤ : StepRel s₂ s₁) := rfl

/-- Reversing a relational composite reverses the order of its factors. -/
theorem reverse_comp {S₃ : Type u₃} {r : PFunctor.{uA₃, uB₃}} {s₃ : DynSystem S₃ r}
    (first : StepRel s₁ s₂) (second : StepRel s₂ s₃) :
    reverse (comp first second) = comp (reverse second) (reverse first) :=
  Relation.flip_comp

@[simp] theorem reverse_inf (first second : StepRel s₁ s₂) :
    reverse (first ⊓ second) = reverse first ⊓ reverse second := rfl

/-- Synchronized concrete steps over a shared interface expose equal positions
and select equal directions up to transport along that equality. -/
def sync {S₁ : Type u₁} {S₂ : Type u₂}
    (t₁ : DynSystem S₁ p) (t₂ : DynSystem S₂ p) : StepRel t₁ t₂ :=
  fun ⟨st₁, d₁⟩ ⟨st₂, d₂⟩ => t₁.expose st₁ = t₂.expose st₂ ∧ HEq d₁ d₂

@[simp] theorem sync_apply {S₁ : Type u₁} {S₂ : Type u₂}
    (t₁ : DynSystem S₁ p) (t₂ : DynSystem S₂ p)
    (st₁ : S₁) (d₁ : p.B (t₁.expose st₁))
    (st₂ : S₂) (d₂ : p.B (t₂.expose st₂)) :
    sync t₁ t₂ ⟨st₁, d₁⟩ ⟨st₂, d₂⟩ ↔
      t₁.expose st₁ = t₂.expose st₂ ∧ HEq d₁ d₂ := Iff.rfl

end StepRel

/-! ## Bundled dynamical systems -/

/-- A dynamical system with its state type bundled. Specialized bundles such as
`DynComputation`, `Labeled`, `Ticketed`, and `SafetySpec` extend this common
core, so their underlying dynamics are uniformly available as `.toDynSystem`. -/
structure Machine (p : PFunctor.{uA, uB}) where
  /-- The state type of the machine. -/
  State : Type u
  /-- The dynamical system on the bundled state type. -/
  toDynSystem : DynSystem State p

end DynSystem

/-! ## Moore machines and deterministic automata -/

/-- A **Moore machine** with states `S`, output set `O` and input set `I`: a
dynamical system over the monomial interface `O y^ I`. Unpacking,
`expose : S → O` is the Moore output and `update : S → I → S` is the transition
function (Niu–Spivak §4.1). -/
abbrev MooreMachine (S : Type u) (O : Type uO) (I : Type uI) : Type _ :=
  DynSystem S (O y^ I)

namespace MooreMachine

variable {S : Type u} {O : Type uO} {I : Type uI}

/-- The Moore output at each state. -/
def output (m : MooreMachine S O I) : S → O := m.expose

/-- The transition function `S → I → S`. -/
def transition (m : MooreMachine S O I) : S → I → S := m.update

/-- Build a Moore machine from an output function and a transition function,
using the classical field names; definitionally `out ⇆ tr`. -/
def mk' (out : S → O) (tr : S → I → S) : MooreMachine S O I := out ⇆ tr

@[simp] theorem output_mk' (out : S → O) (tr : S → I → S) :
    (mk' out tr).output = out := rfl

@[simp] theorem transition_mk' (out : S → O) (tr : S → I → S) :
    (mk' out tr).transition = tr := rfl

/-- The **memoryless** Moore machine of a function `f : I → O` (Niu–Spivak, Example 4.9 (p. 87)).
Its states are the outputs, it exposes its state, and on input `i` it moves to `f i`, ignoring the
current state. Its next state therefore depends only on the last input it received. -/
def memoryless (f : I → O) : MooreMachine O O I := mk' id fun _ i => f i

@[simp] theorem output_memoryless (f : I → O) (o : O) : (memoryless f).output o = o := rfl

@[simp] theorem transition_memoryless (f : I → O) (o : O) (i : I) :
    (memoryless f).transition o i = f i := rfl

end MooreMachine

/-- A **deterministic automaton** over input alphabet `I` with observation set
`O` (commonly `O = Bool` for acceptance): a state machine with an output, a
transition, and a distinguished start state (Niu–Spivak §4.1.1). It induces a
`MooreMachine` via `toMooreMachine`. -/
structure DeterministicAutomaton (O : Type uO) (I : Type uI) where
  /-- The set of states. -/
  State : Type u
  /-- The output observed at each state. -/
  output : State → O
  /-- The transition function. -/
  transition : State → I → State
  /-- The initial state. -/
  start : State

namespace DeterministicAutomaton

variable {O : Type uO} {I : Type uI}

/-- The Moore machine underlying a deterministic automaton (forgetting the start state). -/
def toMooreMachine (a : DeterministicAutomaton O I) : MooreMachine a.State O I :=
  a.output ⇆ a.transition

end DeterministicAutomaton

/-! ## Halting automata -/

/-- A **halting automaton** with states `S` over the alphabet `A` (Niu–Spivak, Example 4.21
(pp. 91–92)): a dynamical system over `y^ A + 1`. A state exposing the left summand rejects and
reads a letter of `A`. A state exposing the right summand `1` accepts and has no directions, so the
automaton halts there. The book's automaton also has an initial state; here the start state is not
part of the system, and `HaltingAutomaton.Accepts` takes it as an argument. The positions of
`y^ A + 1` are in `Type`. -/
abbrev HaltingAutomaton (S : Type u) (A : Type uI) : Type _ :=
  DynSystem S ((y^ A : PFunctor.{0, uI}) + (1 : PFunctor.{0, uI}))

namespace MooreMachine

variable {S : Type u} {A : Type uI}

/-- The halting automaton of a Moore machine with Boolean output (Niu–Spivak, Example 4.21
(pp. 91–92)). The states with output `true` accept and halt. Every other state rejects and reads
a letter with the machine's transition function. -/
def toHalting (m : MooreMachine S Bool A) : HaltingAutomaton S A :=
  DynSystem.mk' (fun s => bif m.output s then Sum.inr PUnit.unit else Sum.inl PUnit.unit)
    fun s => match m.output s with
      | true => fun d => PEmpty.elim d
      | false => m.transition s

end MooreMachine

/-! ## Graphs as dynamical systems -/

/-- The **emanation polynomial** `Σ_{v ∈ V} y^{src⁻¹(v)}` of a graph with source map `src : E → V`
(Niu–Spivak, Example 4.26 (p. 93)). Its positions are the vertices. Its directions at a vertex `v`
are the edges whose source is `v`. A graph in the sense of Niu–Spivak, Definition 4.25 (p. 93), is
an edge type `E`, a vertex type `V` and source and target maps `E → V`. -/
def emanation {V : Type uA} {E : Type uB} (src : E → V) : PFunctor.{uA, uB} :=
  ⟨V, fun v => {e : E // src e = v}⟩

namespace DynSystem

variable {V : Type uA} {E : Type uB}

/-- The dynamical system of a graph with source and target maps `src tgt : E → V`
(Niu–Spivak, Example 4.26 (p. 93)). Its states are the vertices, and it exposes its state as the
position of `emanation src`. A direction at a vertex is an edge leaving it, and the system moves
along that edge to its target. -/
def ofGraph (src tgt : E → V) : DynSystem V (emanation src) :=
  mk' id fun _ e => tgt (Subtype.val e)

@[simp] theorem expose_ofGraph (src tgt : E → V) (v : V) : (ofGraph src tgt).expose v = v := rfl

@[simp] theorem update_ofGraph (src tgt : E → V) (v : V) (e : {e : E // src e = v}) :
    (ofGraph src tgt).update v e = tgt e.val := rfl

end DynSystem

/-! ## Closed systems, points, and sections -/

/-- A **point** of an interface `p` is a lens `y ⟹ p` (the book's `y ⟹ p`): it
picks a position and discards directions, so `Point p ≅ p.A`. It is the data of a
generalized element of the interface, not enough on its own to close a system. -/
abbrev Point (p : PFunctor.{uA, uB}) : Type _ := Lens y.{uA, uB} p

/-- The section `p ⟹ y` picking the direction `σ a` at each position `a`. Unpacking
a `Section p`, the position map is trivial and the direction map is `σ`. -/
def sectionLens {p : PFunctor.{uA, uB}} (σ : (a : p.A) → p.B a) : Section p :=
  Lens.toLinear (fun _ => PUnit.unit) σ

set_option linter.checkUnivs false in
/-- A **closed** dynamical system on states `S` is a `y`-system: its interface is
the composition unit, so the dynamics reduce to a pure state endofunction. -/
-- `Closed`'s universes are the composition-unit interface's independent position (`uA`) and
-- direction (`uB`) universes; kept separate for generality.
abbrev Closed (S : Type u) : Type _ := DynSystem S y.{uA, uB}

namespace Closed

variable {S : Type u}

/-- The pure state transition of a closed system. -/
def step (s : Closed S) (st : S) : S := s.update st PUnit.unit

/-- The state of a closed system after `n` steps from `st`: the `n`-fold iterate of
`step`. The closed system runs autonomously, so its behaviour is this ℕ-indexed
trajectory of states. -/
def iterate (s : Closed S) (st : S) : ℕ → S := fun n => s.step^[n] st

@[simp] theorem iterate_zero (s : Closed S) (st : S) : s.iterate st 0 = st := rfl

theorem iterate_succ (s : Closed S) (st : S) (n : ℕ) :
    s.iterate st (n + 1) = s.iterate (s.step st) n := rfl

end Closed

end PFunctor
