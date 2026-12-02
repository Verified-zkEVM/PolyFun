/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Cslib.Computability.Machines.Turing.SingleTape.Deterministic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# Encoded Polynomial-Time Computability

Cslib's `Cslib.Turing.SingleTapeTM.PolyTimeComputable` certifies polynomial-time computability
of raw string functions `List Symbol → List Symbol`. This file adds the encoding layer:
`EncPolyTime ea eb f` witnesses that a function `f : α → β` between
arbitrary types is polynomial-time computable relative to `Bool`-string encodings
`ea : α → List Bool` and `eb : β → List Bool`, by bundling a machine-computed total
string function that intertwines the encodings. The encodings are supplied by call
sites, which can pin the injective fixed-width and length-bounded families
`BitEncFam` and `StrEncFam` of `ComplexityBackends.CslibSingleTape.BitEncoding` at its
boundaries.

Besides the running time `EncPolyTime.time`, every witness has a **description size**
`EncPolyTime.size`: the state count of its machine. Cslib's `PolyTimeComputable` bounds
only the running time of a single function. A nonuniform family also needs a separate
bound on machine descriptions, because time bounds do not constrain the number of states
in a machine. `EncPolyTimeFam`, defined in `ComplexityBackends/CslibSingleTape/BitEncoding.lean`,
packages uniform polynomial bounds on both quantities. These are encoded machine certificates.
Equivalence to a circuit complexity class requires a separate characterization theorem.

## Main definitions

- `Cslib.Turing.SingleTapeTM.PolyTimeComputable.size`: the state count of a machine witness over
  `Bool`.
- `ComplexityBackends.CslibSingleTape.EncPolyTime`: a polynomial-time machine whose string
  function maps the encoding of each `a` to the encoding of `f a`.
- `ComplexityBackends.CslibSingleTape.EncPolyTime.time`,
  `ComplexityBackends.CslibSingleTape.EncPolyTime.size`: the time polynomial and the description
  size of a witness.
- `ComplexityBackends.CslibSingleTape.EncPolyTime.id`,
  `ComplexityBackends.CslibSingleTape.EncPolyTime.comp`: identity and composition of witnesses.
- `ComplexityBackends.CslibSingleTape.EncPolyTime.recode`: transport of a witness along
  string-equal encodings.

## Main statements

- `ComplexityBackends.CslibSingleTape.EncPolyTime.comp_time_eval`: the composite's time bound
  is the first witness's bound at the input length plus the second witness's bound at the
  first's output-length envelope.
- `ComplexityBackends.CslibSingleTape.EncPolyTime.size_comp`: description sizes add under
  composition.
- `ComplexityBackends.CslibSingleTape.EncPolyTime.length_le`: the encoded output length is at
  most the time bound plus the encoded input length (or one for an empty input).

## Implementation notes

Identity and composition (`EncPolyTime.id`, `EncPolyTime.comp`) lift directly from
cslib's proven `PolyTimeComputable.id` and `PolyTimeComputable.comp`. Composition
uses cslib's `PolyTimeComputable.withMonotoneBound` internally to obtain a monotone
time bound for the second machine.
-/

public section

universe u v w u' v'

namespace Cslib.Turing.SingleTapeTM

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Replace the time bound of a polynomial-time machine by the evaluation of its own
polynomial. The resulting bound is monotone. -/
def PolyTimeComputable.normalize {f : List Symbol → List Symbol}
    (h : PolyTimeComputable f) : PolyTimeComputable f where
  tm := h.tm
  timeBound n := h.poly.eval n
  outputsFunInTime a := Relation.RelatesWithinSteps.mono (h.bounds _) (h.outputsFunInTime a)
  poly := h.poly
  bounds _ := le_rfl

theorem PolyTimeComputable.monotone_normalize_timeBound {f : List Symbol → List Symbol}
    (h : PolyTimeComputable f) : Monotone h.normalize.timeBound :=
  Polynomial.monotone_eval _

/-- The description size of a machine witness over the two-symbol tape alphabet: its
number of states. Over the fixed `Bool` alphabet the transition table has exactly three
rows per state, and each target-state entry needs logarithmically many bits. Thus a
polynomial state-count bound is polynomially equivalent to a conventional transition-
table bit-size bound (rather than equal up to a constant factor). This state count is the
advice measure. `Cslib.Turing.SingleTapeTM.B d`, defined in
`ComplexityBackends/CslibSingleTape/Counting.lean`, counts the canonical machines with `d`
states. Time bounds alone do not control the number of states in a machine description.

Deliberately restricted to `Symbol := Bool`: over a family of growing alphabets the
transition table has `Fintype.card Symbol + 1` rows per state, so a bare state count
would undercount the description (a one-state machine over an alphabet of size `2 ^ n`
hides `2 ^ n` advice bits in its transition row). -/
def PolyTimeComputable.size {f : List Bool → List Bool}
    (h : PolyTimeComputable f) : ℕ := Fintype.card h.tm.State

/-- The description size is the cardinality of the witness machine's state type. -/
theorem PolyTimeComputable.size_eq_card {f : List Bool → List Bool}
    (h : PolyTimeComputable f) : h.size = Fintype.card h.tm.State := by
  simp [PolyTimeComputable.size]

@[simp] theorem PolyTimeComputable.size_normalize {f : List Bool → List Bool}
    (h : PolyTimeComputable f) : h.normalize.size = h.size := by
  simp [PolyTimeComputable.normalize, PolyTimeComputable.size]
  rfl

end Cslib.Turing.SingleTapeTM

namespace ComplexityBackends.CslibSingleTape

open Cslib.Turing.SingleTapeTM

variable {α : Type u} {β : Type v} {γ : Type w}

/-- A witness that `f : α → β` is polynomial-time computable relative to `Bool`-string
encodings of its domain and codomain: a total string function, computed by a single-tape
machine in polynomial time, that maps the encoding of `a` to the encoding of `f a`.

The string function is total: its behavior on strings outside the range of `ea` is
unconstrained. The structure imposes nothing on `ea` and `eb` themselves. For example, against a
constant codomain encoding, a machine that writes that constant inhabits it for every `f`. Its
certifying power therefore comes from the call site pinning injective encoding families
(`BitEncFam`, `StrEncFam`). -/
structure EncPolyTime (ea : α → List Bool) (eb : β → List Bool) (f : α → β) where
  /-- The total string function the machine computes. -/
  toFun : List Bool → List Bool
  /-- The machine computing `toFun`, with its polynomial time bound. -/
  polyTime : PolyTimeComputable toFun
  /-- The string function intertwines the encodings. -/
  map_encode : ∀ a, toFun (ea a) = eb (f a)

namespace EncPolyTime

variable {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}

/-- The polynomial time bound of the underlying machine. -/
def time {f : α → β} (h : EncPolyTime ea eb f) : Polynomial ℕ := h.polyTime.poly

/-- The description size (machine state count) of the underlying machine. Families of
witnesses indexed by a size parameter must bound this separately from running time;
see `EncPolyTimeFam`. -/
def size {f : α → β} (h : EncPolyTime ea eb f) : ℕ := h.polyTime.size

/-- The time accessor returns the polynomial carried by the underlying cslib witness. -/
theorem time_eq_poly {f : α → β} (h : EncPolyTime ea eb f) :
    h.time = h.polyTime.poly := by
  simp [EncPolyTime.time]

/-- The description size is the state count of the underlying cslib machine. -/
theorem size_eq_card {f : α → β} (h : EncPolyTime ea eb f) :
    h.size = Fintype.card h.polyTime.tm.State := by
  rw [EncPolyTime.size, PolyTimeComputable.size_eq_card]

/-- The identity function is polynomial-time computable relative to any encoding. -/
noncomputable def id (ea : α → List Bool) : EncPolyTime ea ea _root_.id where
  toFun := _root_.id
  polyTime := PolyTimeComputable.id
  map_encode _ := rfl

/-- The identity witness has a single machine state. -/
@[simp] theorem size_id (ea : α → List Bool) : (EncPolyTime.id ea).size = 1 :=
  Fintype.card_punit

/-- The identity witness has the constant unit time polynomial. -/
@[simp] theorem time_id (ea : α → List Bool) :
    (EncPolyTime.id ea).time = .C 1 := by
  simp [EncPolyTime.id, EncPolyTime.time, PolyTimeComputable.id]

/-- Transport a witness along a pointwise-equal function. -/
def copy {f : α → β} (h : EncPolyTime ea eb f) (f' : α → β)
    (hf : ∀ a, f a = f' a) :
    EncPolyTime ea eb f' where
  toFun := h.toFun
  polyTime := h.polyTime
  map_encode a := (h.map_encode a).trans (congrArg eb (hf a))

/-- Transporting along a pointwise-equal function preserves the machine, hence the size. -/
@[simp] theorem size_copy {f : α → β} (h : EncPolyTime ea eb f) (f' : α → β)
    (hf : ∀ a, f a = f' a) : (h.copy f' hf).size = h.size := by
  simp [EncPolyTime.copy, EncPolyTime.size]

/-- Transporting along a pointwise-equal function preserves the time polynomial. -/
@[simp] theorem time_copy {f : α → β} (h : EncPolyTime ea eb f) (f' : α → β)
    (hf : ∀ a, f a = f' a) : (h.copy f' hf).time = h.time := by
  simp [EncPolyTime.copy, EncPolyTime.time]

/-- Transport a witness along string-equal encodings on both sides: if `ea'` encodes
each `a'` exactly as `ea` encodes `φ a'`, and `eb'` encodes each `g a'` exactly as `eb`
encodes `f (φ a')`, the same machine witnesses `g` relative to `ea'`/`eb'`. The machine,
time, and size are untouched. Use it for pure re-bracketings and re-taggings of
encoded data (`cons`/append associativity, pair/sum reshuffles), which need no machine content. -/
def recode {α' : Type u'} {β' : Type v'} {ea' : α' → List Bool}
    {eb' : β' → List Bool}
    {f : α → β} (h : EncPolyTime ea eb f) (φ : α' → α) (g : α' → β')
    (hin : ∀ a', ea' a' = ea (φ a')) (hout : ∀ a', eb' (g a') = eb (f (φ a'))) :
    EncPolyTime ea' eb' g where
  toFun := h.toFun
  polyTime := h.polyTime
  map_encode a' := by rw [hin, h.map_encode, ← hout]

/-- Recoding preserves the machine's time polynomial. -/
@[simp] theorem time_recode {α' : Type u'} {β' : Type v'} {ea' : α' → List Bool}
    {eb' : β' → List Bool} {f : α → β} (h : EncPolyTime ea eb f) (φ : α' → α) (g : α' → β')
    (hin : ∀ a', ea' a' = ea (φ a')) (hout : ∀ a', eb' (g a') = eb (f (φ a'))) :
    (h.recode φ g hin hout).time = h.time := by
  simp [EncPolyTime.recode, EncPolyTime.time]

/-- Recoding preserves the machine, hence the description size. -/
@[simp] theorem size_recode {α' : Type u'} {β' : Type v'} {ea' : α' → List Bool}
    {eb' : β' → List Bool} {f : α → β} (h : EncPolyTime ea eb f) (φ : α' → α) (g : α' → β')
    (hin : ∀ a', ea' a' = ea (φ a')) (hout : ∀ a', eb' (g a') = eb (f (φ a'))) :
    (h.recode φ g hin hout).size = h.size := by
  simp [EncPolyTime.recode, EncPolyTime.size]

/-- Composition of encoded polynomial-time witnesses, from Cslib's
`PolyTimeComputable.comp`.

The composite time bound substitutes an output-length envelope into the second time
polynomial (`comp_time`). Its degree can grow multiplicatively under iteration. To bound a
polynomial-length run, add the step time bounds at bounded input lengths. Description sizes
add under composition (`size_comp`). -/
noncomputable def comp {f : α → β} {f' : β → γ}
    (h : EncPolyTime ea eb f) (h' : EncPolyTime eb ec f') :
    EncPolyTime ea ec (f' ∘ f) where
  toFun := h'.toFun ∘ h.toFun
  polyTime := h.polyTime.comp h'.polyTime
  map_encode a := by
    simp only [Function.comp_apply, h.map_encode, h'.map_encode]

/-- The polynomial time bound of a composition, unfolded: the first machine's polynomial plus
the second's evaluated at the first's output-length envelope `1 + X + h.time`. -/
theorem comp_time {f : α → β} {f' : β → γ}
    (h : EncPolyTime ea eb f) (h' : EncPolyTime eb ec f') :
    (h.comp h').time = h.time + h'.time.comp (1 + Polynomial.X + h.time) := by
  rfl

/-- Evaluation of the composed time bound: `h`'s cost at input length `k`, plus `h'`'s cost at the
length `h`'s output can reach (`1 + k + h.time.eval k`). -/
theorem comp_time_eval {f : α → β} {f' : β → γ}
    (h : EncPolyTime ea eb f) (h' : EncPolyTime eb ec f') (k : ℕ) :
    (h.comp h').time.eval k = h.time.eval k + h'.time.eval (1 + k + h.time.eval k) := by
  rw [comp_time]; simp [Polynomial.eval_comp]

/-- The composed machine is Cslib's phase-sum `compComputer`, so description sizes add. -/
theorem size_comp {f : α → β} {f' : β → γ}
    (h : EncPolyTime ea eb f) (h' : EncPolyTime eb ec f') :
    (h.comp h').size = h.size + h'.size :=
  Fintype.card_sum

/-- The output encoding of a polynomial-time computable function is at most polynomially
longer than the input encoding, by `output_length_le_input_length_add_time`. -/
theorem length_le {f : α → β} (h : EncPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ max 1 (ea a).length + h.time.eval (ea a).length := by
  rw [← h.map_encode a]
  refine le_trans (output_length_le_input_length_add_time h.polyTime.tm _ _ _
    (h.polyTime.outputsFunInTime (ea a))) ?_
  exact Nat.add_le_add_left (h.polyTime.bounds _) _

end EncPolyTime

end ComplexityBackends.CslibSingleTape
