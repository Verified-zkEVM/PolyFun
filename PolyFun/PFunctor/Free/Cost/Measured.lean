/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Path.Charge
public import PolyFun.Control.Monad.Graded

/-!
# Measured programs and budgeted carriers

A measured program `PFunctor.FreeM.MeasuredProgram Input Result ω` computes a function by a free
program whose interface depends on a view of the input:
- the view is computed outside the program, and is not charged;
- calls are answered by a deterministic answering function (`answer`);
- each operation has a price (`cost`).

`run` interprets the program through the deterministic answers, and is the output of the one path
they pick (`run_eq_output`). `Realizes f` says that the run computes `f`. `CostAtMost B` bounds
the charge of every completed path of every view's program, and the prices may be signed.
`ofFun f` computes `f` with no operations at cost `0`. `ofFamily program answer cost` presents a
family `program : Input → FreeM p Result` over one interface, with the input as its view. Its
answering function must answer every position at every input, so when some input exists, every
answer type of `p` is inhabited.

`comp outer inner` runs `inner`, computes `outer`'s view from the actual intermediate result, and
runs `outer`. It does this on the sum of the two interfaces, each operation tagged with the view it
belongs to, keeping both price lists. It computes the composite
(`run_comp`, `Realizes.comp`), and its budgets add (`CostAtMost.comp`). `contramap` precomposes an
uncharged map on inputs, and `mapCost` maps every price. A `BudgetedProgram f ω` bundles a
measured program realizing `f` with a budget, and composes the same way.

The budgeted carrier `Budgeted c B α` is the subtype of free programs within budget `B`. With
budgets graded by `Multiplicative ω`, it is a `GradedMonad`: `gbind` adds budgets.

## Main definitions

- `PFunctor.FreeM.MeasuredProgram`: a program for each input view, with deterministic answers
  and a price per operation.
- `PFunctor.FreeM.MeasuredProgram.ofFamily`: the measured program of a family of free programs
  over one interface.
- `PFunctor.FreeM.MeasuredProgram.run`: run the program with the deterministic answers.
- `PFunctor.FreeM.MeasuredProgram.CostAtMost`: every completed path for every view costs at
  most `B`.
- `PFunctor.FreeM.MeasuredProgram.comp`: run one measured program on the result of another.
- `PFunctor.FreeM.BudgetedProgram`: a measured program that realizes `f`, with a budget.
- `PFunctor.FreeM.Budgeted`: free programs within a budget. Over a canonically ordered
  additive monoid with monotone addition, they form a graded monad.

## Main statements

- `PFunctor.FreeM.MeasuredProgram.run_comp`: the composite computes the composite function.
- `PFunctor.FreeM.MeasuredProgram.CostAtMost.comp`: with monotone addition, the inner budget
  plus the outer budget bounds the composite.
-/

@[expose] public section

universe u v w w' uA uB uI uI'

namespace PFunctor.FreeM

/-! ## Measured programs -/

/-- A function computed by a free program over an interface that depends on an uncharged view of
the input, answered deterministically, with a price per operation.

Only the operations are charged. The view, the answering function and the code between calls are
free at this layer. If the input and result share a universe, `ofFun f` realizes `f` at cost `0`
and meets any budget `B` with `0 ≤ B`. Thus an unrestricted claim that some measured program
realizes `f` within `B` holds for every such `f`. A bound on a particular measured program
describes the charges of that implementation. A model that charges the view, answers or code
between calls must account for those parts separately. -/
structure MeasuredProgram (Input : Type uI) (Result : Type u) (ω : Type w) where
  /-- What the program is allowed to depend on. -/
  View : Type u
  /-- The uncharged view of an input. -/
  view : Input → View
  /-- The operations the program may call. -/
  Op : Type u
  /-- The answers to an operation, which may depend on the view. -/
  spec : View → Op → Type u
  /-- The program of each view. -/
  program : (v : View) → FreeM ⟨Op, spec v⟩ Result
  /-- The deterministic answers of each view. -/
  answer : (v : View) → (o : Op) → spec v o
  /-- The price of each operation. -/
  cost : Op → ω

namespace MeasuredProgram

variable {Input : Type uI} {Mid Result : Type u} {ω : Type w}

/-- Run the program of the input's view, answering every call deterministically. -/
def run (M : MeasuredProgram Input Result ω) (i : Input) : Result :=
  ((M.program (M.view i)).liftM fun o => (pure (M.answer (M.view i) o) : Id _)).run

/-- The run is the output of the path the answers pick. -/
theorem run_eq_output (M : MeasuredProgram Input Result ω) (i : Input) :
    M.run i = output (M.program (M.view i)) (Path.ofHandler (M.answer (M.view i)) _) :=
  (output_ofHandler _ _).symm

/-- The program computes `f`. -/
def Realizes (M : MeasuredProgram Input Result ω) (f : Input → Result) : Prop :=
  ∀ i, f i = M.run i

/-- Every completed path of every view's program costs at most `B`. -/
def CostAtMost [Add ω] [Zero ω] [LE ω] (M : MeasuredProgram Input Result ω) (B : ω) : Prop :=
  ∀ v (p : Path (M.program v)), Path.charge M.cost (M.program v) p ≤ B

/-- A cost bound holds for every larger budget. -/
theorem CostAtMost.mono [Add ω] [Zero ω] [Preorder ω] {M : MeasuredProgram Input Result ω}
    {B B' : ω} (h : M.CostAtMost B) (hB : B ≤ B') : M.CostAtMost B' :=
  fun v p => (h v p).trans hB

/-- The program with no operations that computes `f` on its whole input. Its view is the input, so
the input shares the result's universe. -/
def ofFun {Input : Type u} (f : Input → Result) : MeasuredProgram Input Result ω where
  View := Input
  view := id
  Op := PEmpty
  spec _ _ := PEmpty
  program v := pure (f v)
  answer _ o := o.elim
  cost o := o.elim

theorem realizes_ofFun {Input : Type u} (f : Input → Result) : (ofFun f (ω := ω)).Realizes f :=
  fun _ => rfl

/-- A program with no operations costs nothing. -/
theorem costAtMost_ofFun [Add ω] [Zero ω] [Preorder ω] {Input : Type u} (f : Input → Result) :
    (ofFun f (ω := ω)).CostAtMost 0 :=
  fun _ _ => le_rfl

/-- The measured program of a family of free programs over one interface `p`: the view is the
input, the operations are the positions of `p`, and their answers do not depend on the view.
`answer` is the deterministic answer to every call, which a measured program must give at every
input and position. -/
def ofFamily {p : PFunctor.{u, u}} {Input : Type u} (program : Input → FreeM p Result)
    (answer : Input → (a : p.A) → p.B a) (cost : p.A → ω) : MeasuredProgram Input Result ω where
  View := Input
  view := id
  Op := p.A
  spec _ := p.B
  program := program
  answer := answer
  cost := cost

/-- The answers of the composite interface, which does not depend on the view: each operation is
tagged with the view it belongs to, `inner`'s or `outer`'s. -/
def CompSpec (outer : MeasuredProgram Mid Result ω) (inner : MeasuredProgram Input Mid ω)
    (_ : inner.View) : (Σ _ : inner.View, inner.Op) ⊕ (Σ _ : outer.View, outer.Op) → Type u
  | .inl ⟨v, o⟩ => inner.spec v o
  | .inr ⟨v', o⟩ => outer.spec v' o

/-- The inclusion of `inner`'s interface at view `v` into the composite interface. -/
def innerLens (outer : MeasuredProgram Mid Result ω) (inner : MeasuredProgram Input Mid ω)
    (v : inner.View) : Lens ⟨inner.Op, inner.spec v⟩ ⟨_, CompSpec outer inner v⟩ :=
  ⟨fun o => Sum.inl ⟨v, o⟩, fun _ b => b⟩

/-- The inclusion of `outer`'s interface at view `v'` into the composite interface. -/
def outerLens (outer : MeasuredProgram Mid Result ω) (inner : MeasuredProgram Input Mid ω)
    (v : inner.View) (v' : outer.View) :
    Lens ⟨outer.Op, outer.spec v'⟩ ⟨_, CompSpec outer inner v⟩ :=
  ⟨fun o => Sum.inr ⟨v', o⟩, fun _ b => b⟩

/-- Run `inner`, compute `outer`'s view from the actual intermediate result without charging it,
and run `outer`, on the sum of the two interfaces, each operation tagged with its view, with both
price lists. -/
def comp (outer : MeasuredProgram Mid Result ω) (inner : MeasuredProgram Input Mid ω) :
    MeasuredProgram Input Result ω where
  View := inner.View
  view := inner.view
  Op := (Σ _ : inner.View, inner.Op) ⊕ (Σ _ : outer.View, outer.Op)
  spec := CompSpec outer inner
  program v := (inner.program v).mapLens (innerLens outer inner v) >>= fun m =>
    (outer.program (outer.view m)).mapLens (outerLens outer inner v (outer.view m))
  answer _
    | .inl ⟨v, o⟩ => inner.answer v o
    | .inr ⟨v', o⟩ => outer.answer v' o
  cost
    | .inl ⟨_, o⟩ => inner.cost o
    | .inr ⟨_, o⟩ => outer.cost o

/-- The composite computes the composite function. -/
theorem run_comp (outer : MeasuredProgram Mid Result ω) (inner : MeasuredProgram Input Mid ω)
    (i : Input) : (outer.comp inner).run i = outer.run (inner.run i) := by
  simp only [run, comp, FreeM.liftM_bind, FreeM.liftM_mapLens]
  rfl

/-- The composite realizes the composite function. -/
theorem Realizes.comp {outer : MeasuredProgram Mid Result ω} {inner : MeasuredProgram Input Mid ω}
    {f : Input → Mid} {g : Mid → Result} (hg : outer.Realizes g) (hf : inner.Realizes f) :
    (outer.comp inner).Realizes (g ∘ f) := fun i => by
  rw [run_comp, Function.comp_apply, hf i, hg]

/-- Composite budgets add: the inner budget, then the outer one. Arguments come in the order of
`comp`, outer first. -/
theorem CostAtMost.comp [AddMonoid ω] [Preorder ω] [AddLeftMono ω] [AddRightMono ω]
    {outer : MeasuredProgram Mid Result ω} {inner : MeasuredProgram Input Mid ω}
    {outerBudget innerBudget : ω} (ho : outer.CostAtMost outerBudget)
    (hi : inner.CostAtMost innerBudget) :
    (outer.comp inner).CostAtMost (innerBudget + outerBudget) := by
  intro v
  exact Path.charge_bind_mapLens_le _ _ _ _ (fun _ => rfl) (fun _ _ => rfl) (hi v)
    fun m => ho (outer.view m)

/-- Precompose with an uncharged map on inputs. -/
def contramap {Input' : Type uI'} (M : MeasuredProgram Input Result ω) (g : Input' → Input) :
    MeasuredProgram Input' Result ω :=
  { M with view := M.view ∘ g }

/-- Running the precomposed program runs the original program on the mapped input. -/
theorem run_contramap {Input' : Type uI'} (M : MeasuredProgram Input Result ω) (g : Input' → Input)
    (i : Input') : (M.contramap g).run i = M.run (g i) :=
  rfl

/-- Precomposing with `g` turns a program that computes `f` into one that computes `f ∘ g`. -/
theorem Realizes.contramap {Input' : Type uI'} {M : MeasuredProgram Input Result ω}
    {f : Input → Result} (h : M.Realizes f) (g : Input' → Input) :
    (M.contramap g).Realizes (f ∘ g) :=
  fun i => h (g i)

/-- Precomposing with an uncharged map keeps the cost bound. -/
theorem CostAtMost.contramap [Add ω] [Zero ω] [LE ω] {Input' : Type uI'}
    {M : MeasuredProgram Input Result ω} {B : ω} (h : M.CostAtMost B) (g : Input' → Input) :
    (M.contramap g).CostAtMost B :=
  h

/-- The program with every price mapped by `φ`. -/
def mapCost {ω' : Type w'} (M : MeasuredProgram Input Result ω) (φ : ω → ω') :
    MeasuredProgram Input Result ω' :=
  { M with cost := φ ∘ M.cost }

end MeasuredProgram

/-- A measured program realizing `f`, with a budget on every completed path. -/
structure BudgetedProgram {Input : Type uI} {Result : Type u} (f : Input → Result) (ω : Type w)
    [Add ω] [Zero ω] [LE ω] where
  /-- The measured program. -/
  program : MeasuredProgram Input Result ω
  /-- The bound on the charge of every completed path. -/
  budget : ω
  /-- The program computes `f`. -/
  realizes : program.Realizes f
  /-- Every completed path costs at most the budget. -/
  costAtMost : program.CostAtMost budget

namespace BudgetedProgram

variable {Input : Type uI} {Mid Result : Type u} {ω : Type w}

/-- Every function has a budgeted program with budget `0` and no operations. -/
def ofFun [Add ω] [Zero ω] [Preorder ω] {Input : Type u} (f : Input → Result) :
    BudgetedProgram f ω :=
  ⟨MeasuredProgram.ofFun f, 0, MeasuredProgram.realizes_ofFun f,
    MeasuredProgram.costAtMost_ofFun f⟩

/-- Precompose with an uncharged map on inputs. -/
def contramap [Add ω] [Zero ω] [LE ω] {Input' : Type uI'} {f : Input → Result}
    (M : BudgetedProgram f ω) (g : Input' → Input) : BudgetedProgram (f ∘ g) ω :=
  ⟨M.program.contramap g, M.budget, M.realizes.contramap g, M.costAtMost.contramap g⟩

/-- Compose budgeted programs; budgets add. -/
def comp [AddMonoid ω] [Preorder ω] [AddLeftMono ω] [AddRightMono ω] {f : Input → Mid}
    {g : Mid → Result} (outer : BudgetedProgram g ω) (inner : BudgetedProgram f ω) :
    BudgetedProgram (g ∘ f) ω :=
  ⟨outer.program.comp inner.program, inner.budget + outer.budget,
    outer.realizes.comp inner.realizes, outer.costAtMost.comp inner.costAtMost⟩

end BudgetedProgram

/-! ## Budgeted carriers -/

section Graded

variable {P : PFunctor.{uA, uB}} {ω : Type w}

/-- Free programs within budget `B`. -/
def Budgeted [Add ω] [LE ω] [Zero ω] (c : P.A → ω) (B : Multiplicative ω) (α : Type v) :
    Type (max uA uB v) :=
  {x : FreeM P α // x.IsChargeBound c (Multiplicative.toAdd B)}

variable [AddMonoid ω] [Preorder ω] [AddLeftMono ω] [AddRightMono ω] [CanonicallyOrderedAdd ω]

/-- Budgeted programs form a graded monad: sequencing adds budgets. -/
instance Budgeted.instGradedMonad (c : P.A → ω) :
    GradedMonad (Multiplicative ω) (Budgeted c) where
  gpure a := ⟨pure a, isChargeBound_pure a⟩
  gbind x f :=
    ⟨FreeM.bind x.val fun a => (f a).val, IsChargeBound.bind x.property fun a => (f a).property⟩

end Graded

end PFunctor.FreeM
