/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Charge
public import PolyFun.PFunctor.Free.Cost.Value
public import PolyFun.PFunctor.Free.Path.Execution
public import PolyFun.PFunctor.Free.Displayed.Decoration

/-!
# Charges along completed paths

`Path.charge c x p` is the total charge of the calls along the completed path `p` through `x`: the
cost of one run, once every answer is fixed. It is the additive valuation of the path's event
trace (`charge_eq_traceList_charge`).

A structural bound bounds every completed path (`charge_le_of_isChargeBound`). The converse needs
a canonical order and an answer at every reachable call (`isChargeBound_of_forall_charge_le`,
under `ProgramProgress`). A call with no answers contributes to `IsChargeBound` even though no
completed path passes through it. The worst-case cost bounds each completed path's charge.
With `ProgramProgress` and addition distributing over nonempty suprema, it is their supremum.

The bind, lens and substitution laws also apply to signed charges with monotone addition.
A prefix may overspend a budget that every completed path respects.

Charges that depend on the node rather than the operation are decorations: `Path.chargeDec`
sums the weights a `Decoration (fun _ => ω)` puts on the nodes along a path. It generalizes
`Path.charge` through the decoration `Decoration.ofCharge` (`chargeDec_ofCharge`).

## Main definitions

- `PFunctor.FreeM.Path.charge`: the total charge of the calls along a completed path.
- `PFunctor.FreeM.Path.splitBind`: split a path through a bind into a path through the first
  program and a path through the continuation chosen by its output.
- `PFunctor.FreeM.Path.joinBind`: join those two paths into a path through the bind.
- `PFunctor.FreeM.Path.bindEquiv`: the equivalence that the two form.
- `PFunctor.FreeM.Path.Demand`: each implementation can return the prescribed answer on a
  completed path, with the sum of the implementation path charges equal to the target charge.
- `PFunctor.FreeM.Path.chargeDec`: the total weight of the nodes along a completed path.
- `PFunctor.FreeM.withPathCharge`: run a program and return the charge of the completed path it
  takes.

## Main statements

- `PFunctor.FreeM.Path.charge_le_of_isChargeBound`: starting spend plus any completed path's
  charge stays within the structural bound.
- `PFunctor.FreeM.Path.isChargeBound_of_forall_charge_le`: the converse holds with a canonical
  order and `ProgramProgress`.
- `PFunctor.FreeM.Path.charge_le_cost`: the worst-case cost bounds each completed path's charge.
- `PFunctor.FreeM.Path.cost_eq_iSup_charge`: with `ProgramProgress` and addition distributing
  over nonempty suprema, the worst-case cost is the supremum of the completed path charges.
- `PFunctor.FreeM.Path.splitBind_joinBind`: splitting a joined path recovers both parts.
- `PFunctor.FreeM.Path.joinBind_splitBind`: joining the split parts recovers the path.
- `PFunctor.FreeM.withPath_bind`: a bind run with its path runs the two parts with theirs.
- `PFunctor.FreeM.Path.charge_splitBind`: a bind path's charge is the sum over the split parts.
- `PFunctor.FreeM.Path.charge_joinBind`: a joined path's charge is the sum over the given parts.
- `PFunctor.FreeM.Path.positions_joinBind`: a joined path visits the positions of its first part,
  then those of its second.
- `PFunctor.FreeM.Path.ofHandler_bind`: a fixed selector's path through a bind joins its paths
  through the parts.
- `PFunctor.FreeM.Path.positions_pullMapLens`: relabelling along a lens maps the visited positions
  forward, in order.
- `PFunctor.FreeM.Path.charge_pullMapLens`: a path's charge after relabelling equals the
  pulled-back path's charge with prices pulled back along the lens.
- `PFunctor.FreeM.Path.charge_pullMap`: mapping return values preserves path charges.
- `PFunctor.FreeM.Path.charge_mapLens_eq_map`: if target prices are the additive map of source
  prices at corresponding positions, the same map relates the charges of corresponding paths.
- `PFunctor.FreeM.Path.exists_path_liftM`: a path after substitution has the same output and
  no greater charge than some source path if every completed implementation path respects
  its call's charge.
- `PFunctor.FreeM.Path.charge_liftM_le_of_forall`: under the same premise on implementations,
  a bound on source paths also bounds paths after substitution.
- `PFunctor.FreeM.Path.charge_liftM_le_of_forall_output`: the bound transfers for paths whose
  output satisfies a given predicate.
- `PFunctor.FreeM.Path.exists_path_liftM_iff`: after substitution, a given output and charge
  occur exactly when a source path has that output and satisfies `PFunctor.FreeM.Path.Demand`
  at that charge.
- `PFunctor.FreeM.Path.forall_charge_le_iff_ofHandler`: with subsingleton answer types and a
  fixed answer selector, the bound on all completed paths reduces to the bound on its path.
- `PFunctor.FreeM.Path.chargeDec_le_length_nsmul`: node weights at most `bound`
  (`Decoration.AllLE`) bound `chargeDec` by `length • bound`.
-/

@[expose] public section

universe uA uB uA₂ uB₂ uA₃ uB₃ v v' w w'

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} {α : Type v} {ω : Type w}

/-- A program in which every reachable call has an answer has a completed path. -/
theorem ProgramProgress.nonempty_path {x : FreeM P α} (hx : x.ProgramProgress) :
    Nonempty (Path x) := by
  induction x using FreeM.rec with
  | pure a => exact ⟨PUnit.unit⟩
  | liftBind a r ih =>
    obtain ⟨⟨b⟩, hr⟩ := hx
    obtain ⟨p⟩ := ih b (hr b)
    exact ⟨⟨b, p⟩⟩

/-- Every reachable call of a restricted program has an allowed answer when `allows` admits an
answer at every position, such as the answer of a measured program. -/
theorem programProgress_restrict_of_forall_exists {allows : (a : P.A) → P.B a → Prop}
    {x : FreeM P α} (h : ∀ position, ∃ direction, allows position direction) :
    (x.restrict allows).ProgramProgress :=
  @programProgress_of_nonempty (P.restrict allows) α (fun position =>
    let ⟨direction, hdirection⟩ := h position
    ⟨(⟨direction, hdirection⟩ : {direction // allows position direction})⟩) (x.restrict allows)

/-- A restriction that admits every answer keeps an answer at every reachable call. -/
theorem ProgramProgress.restrict_of_forall {allows : (a : P.A) → P.B a → Prop}
    (hall : ∀ a b, allows a b) {x : FreeM P α} (hx : x.ProgramProgress) :
    (x.restrict allows).ProgramProgress := by
  induction x using FreeM.rec with
  | pure a => trivial
  | liftBind a r ih => exact ⟨hx.1.map fun b => ⟨b, hall a b⟩, fun b => ih b.val (hx.2 b.val)⟩

namespace Path

/-- The total charge of the calls along a completed path. -/
def charge [Add ω] [Zero ω] (c : P.A → ω) : (x : FreeM P α) → Path x → ω
  | .pure _, _ => 0
  | .liftBind a next, ⟨answer, tail⟩ => c a + charge c (next answer) tail

variable {c : P.A → ω}

@[simp]
theorem charge_pure [Add ω] [Zero ω] (a : α) (p : Path (pure a : FreeM P α)) :
    charge c (pure a) p = 0 :=
  rfl

theorem charge_liftBind [Add ω] [Zero ω] (a : P.A) (next : P.B a → FreeM P α) (answer : P.B a)
    (tail : Path (next answer)) :
    charge c (FreeM.liftBind a next) ⟨answer, tail⟩ = c a + charge c (next answer) tail :=
  rfl

/-- A zero charge costs nothing along a path. -/
@[simp]
theorem charge_const_zero [AddZeroClass ω] (x : FreeM P α) (p : Path x) :
    charge (fun _ => (0 : ω)) x p = 0 := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    rcases p with ⟨b, p⟩
    rw [charge_liftBind, ih, add_zero]

/-- The charge of a path is the valuation of its event trace by the charge of each call. -/
theorem charge_eq_traceList_charge [AddMonoid ω] (x : FreeM P α) (p : Path x) :
    charge c x p = TraceList.charge (fun i => c i.1) (trace x p) := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    rcases p with ⟨b, p⟩
    exact congrArg (c a + ·) (ih b p)

/-- The number of calls along a path is its unit charge. -/
theorem length_eq_charge_one (x : FreeM P α) (p : Path x) :
    length x p = charge (fun _ => 1) x p := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    rcases p with ⟨b, p⟩
    rw [length_liftBind, charge_liftBind, ih, add_comm]

/-- A larger charge at every call gives a larger charge along every completed path. -/
theorem charge_mono [Add ω] [Zero ω] [Preorder ω] [AddLeftMono ω] [AddRightMono ω]
    {d : P.A → ω} (h : ∀ a, c a ≤ d a) (x : FreeM P α) (p : Path x) :
    charge c x p ≤ charge d x p := by
  induction x using FreeM.rec with
  | pure a => exact le_rfl
  | liftBind a r ih =>
    rcases p with ⟨b, p⟩
    exact add_le_add (h a) (ih b p)

section Ordered

variable [AddMonoid ω] [Preorder ω] {B s : ω}

/-- A structural bound bounds the charge of every completed path. -/
theorem charge_le_of_isChargeBound {x : FreeM P α} (h : x.IsChargeBound c B s) (p : Path x) :
    s + charge c x p ≤ B := by
  induction x using FreeM.rec generalizing s with
  | pure a => simpa using h
  | liftBind a r ih =>
    rcases p with ⟨b, p⟩
    rw [charge_liftBind, ← add_assoc]
    exact ih b (h.2 b) p

/-- When every reachable call has an answer, bounding the completed paths bounds the program. -/
theorem isChargeBound_of_forall_charge_le [CanonicallyOrderedAdd ω]
    {x : FreeM P α} (hx : x.ProgramProgress) (h : ∀ p : Path x, s + charge c x p ≤ B) :
    x.IsChargeBound c B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => simpa using h PUnit.unit
  | liftBind a r ih =>
    obtain ⟨⟨b₀⟩, hr⟩ := hx
    obtain ⟨p₀⟩ := (hr b₀).nonempty_path
    have hpath : ∀ b (p : Path (r b)), (s + c a) + charge c (r b) p ≤ B := fun b p => by
      rw [add_assoc]; exact h ⟨b, p⟩
    exact ⟨le_self_add.trans (hpath b₀ p₀), fun b => ih b (hr b) (hpath b)⟩

end Ordered

/-- The worst-case cost is at least the charge of every completed path. -/
theorem charge_le_cost [AddMonoid ω] [CompleteLattice ω] [AddLeftMono ω]
    (x : FreeM P α) (p : Path x) : charge c x p ≤ cost c x := by
  induction x using FreeM.rec with
  | pure a => exact le_rfl
  | liftBind a r ih =>
    rcases p with ⟨b, p⟩
    rw [charge_liftBind, cost_liftBind]
    exact add_le_add_right ((ih b p).trans (le_iSup (fun b => cost c (r b)) b)) _

/-- When every reachable call has an answer, the worst-case cost is the supremum of the charges of
the completed paths. Without that hypothesis it fails: a call whose answer type is empty is charged
by the cost, but ends no completed path. -/
theorem cost_eq_iSup_charge [AddMonoid ω] [CompleteLattice ω] [AddLeftMono ω] [AddRightMono ω]
    [AddSupDistrib ω] {x : FreeM P α} (hx : x.ProgramProgress) :
    cost c x = ⨆ p : Path x, charge c x p := by
  refine le_antisymm ?_ (iSup_le (charge_le_cost x))
  induction x using FreeM.rec with
  | pure a => exact le_iSup (fun p : Path (FreeM.pure a : FreeM P α) => charge c _ p) PUnit.unit
  | liftBind a r ih =>
    obtain ⟨⟨b₀⟩, hr⟩ := hx
    have : Nonempty (P.B a) := ⟨b₀⟩
    rw [cost_liftBind]
    calc c a + ⨆ b, cost c (r b)
        ≤ c a + ⨆ b, ⨆ p : Path (r b), charge c (r b) p :=
          add_le_add le_rfl (iSup_mono fun b => ih b (hr b))
      _ ≤ ⨆ b, (c a + ⨆ p : Path (r b), charge c (r b) p) := add_iSup_le_iSup_add _ _
      _ ≤ ⨆ b, ⨆ p : Path (r b), (c a + charge c (r b) p) := iSup_mono fun b => by
          have := (hr b).nonempty_path
          exact add_iSup_le_iSup_add _ _
      _ ≤ ⨆ q : Path (FreeM.liftBind a r), charge c (FreeM.liftBind a r) q :=
          iSup_le fun b => iSup_le fun p =>
            le_iSup (fun q : Path (FreeM.liftBind a r) => charge c (FreeM.liftBind a r) q) ⟨b, p⟩

/-! ## The completed-path calculus -/

/-- Split a completed path through `x.bind f` into a path through `x` and a path through the
continuation at that path's output. -/
def splitBind {β : Type v'} : (x : FreeM P α) → (f : α → FreeM P β) → Path (FreeM.bind x f) →
    (p : Path x) × Path (f (output x p))
  | .pure _, _, q => ⟨⟨⟩, q⟩
  | .liftBind _ r, f, ⟨b, q⟩ =>
      let rest := splitBind (r b) f q
      ⟨⟨b, rest.1⟩, rest.2⟩

theorem output_splitBind {β : Type v'} (x : FreeM P α) (f : α → FreeM P β)
    (q : Path (FreeM.bind x f)) :
    output (FreeM.bind x f) q = output (f (output x (splitBind x f q).1)) (splitBind x f q).2 := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    rcases q with ⟨b, q⟩
    exact ih b q

theorem charge_splitBind [AddMonoid ω] {β : Type v'} (x : FreeM P α) (f : α → FreeM P β)
    (q : Path (FreeM.bind x f)) :
    charge c (FreeM.bind x f) q =
      charge c x (splitBind x f q).1 + charge c _ (splitBind x f q).2 := by
  induction x using FreeM.rec with
  | pure a => exact (zero_add _).symm
  | liftBind a r ih =>
    rcases q with ⟨b, q⟩
    change c a + charge c _ q = (c a + charge c (r b) (splitBind (r b) f q).1) + _
    rw [ih b q, add_assoc]
    rfl

/-- Join a completed path through `x` with a completed path through the continuation at its
output: the inverse of `splitBind`. -/
def joinBind {β : Type v'} : (x : FreeM P α) → (f : α → FreeM P β) → (p : Path x) →
    Path (f (output x p)) → Path (FreeM.bind x f)
  | .pure _, _, _, q => q
  | .liftBind _ r, f, ⟨b, p⟩, q => ⟨b, joinBind (r b) f p q⟩

theorem output_joinBind {β : Type v'} (x : FreeM P α) (f : α → FreeM P β) (p : Path x)
    (q : Path (f (output x p))) :
    output (FreeM.bind x f) (joinBind x f p q) = output (f (output x p)) q := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    rcases p with ⟨b, p⟩
    exact ih b p q

theorem charge_joinBind [AddMonoid ω] {β : Type v'} (x : FreeM P α) (f : α → FreeM P β)
    (p : Path x) (q : Path (f (output x p))) :
    charge c (FreeM.bind x f) (joinBind x f p q) = charge c x p + charge c _ q := by
  induction x using FreeM.rec with
  | pure a => exact (zero_add _).symm
  | liftBind a r ih =>
    rcases p with ⟨b, p⟩
    change c a + charge c _ (joinBind (r b) f p q) = (c a + charge c (r b) p) + _
    rw [ih b p q, add_assoc]
    rfl

/-- The event trace of a joined path is the trace of its first part followed by the trace of its
second. -/
theorem trace_joinBind {β : Type v'} (x : FreeM P α) (f : α → FreeM P β) (p : Path x)
    (q : Path (f (output x p))) :
    trace (FreeM.bind x f) (joinBind x f p q) = trace x p * trace _ q := by
  induction x using FreeM.rec with
  | pure a => exact (one_mul _).symm
  | liftBind a r ih =>
    rcases p with ⟨b, p⟩
    exact (congrArg (FreeMonoid.of (α := P.Idx) ⟨a, b⟩ * ·) (ih b p q)).trans
      (mul_assoc _ _ _).symm

/-- A joined path visits the positions of its first part, then those of its second. -/
theorem positions_joinBind {β : Type v'} (x : FreeM P α) (f : α → FreeM P β) (p : Path x)
    (q : Path (f (output x p))) :
    positions (FreeM.bind x f) (joinBind x f p q) = positions x p ++ positions _ q := by
  rw [positions, trace_joinBind, TraceList.positions_mul]
  rfl

/-- The path a fixed selector picks through a bind joins the paths it picks through the first
program and through the continuation at that path's output. -/
theorem ofHandler_bind {β : Type v'} (choose : (a : P.A) → P.B a) (x : FreeM P α)
    (f : α → FreeM P β) :
    ofHandler choose (FreeM.bind x f) =
      joinBind x f (ofHandler choose x) (ofHandler choose (f (output x (ofHandler choose x)))) := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    exact congrArg (fun p ↦ (⟨choose a, p⟩ : Path (FreeM.liftBind a fun b ↦ (r b).bind f)))
      (ih (choose a))

@[simp]
theorem splitBind_joinBind {β : Type v'} : (x : FreeM P α) → (f : α → FreeM P β) → (p : Path x) →
    (q : Path (f (output x p))) → splitBind x f (joinBind x f p q) = ⟨p, q⟩
  | .pure _, _, ⟨⟩, _ => rfl
  | .liftBind _ r, f, ⟨b, p⟩, q => by
      simp only [joinBind, splitBind]
      generalize hs : splitBind (r b) f (joinBind (r b) f p q) = t
      obtain rfl : t = ⟨p, q⟩ := hs.symm.trans (splitBind_joinBind (r b) f p q)
      rfl

@[simp]
theorem joinBind_splitBind {β : Type v'} : (x : FreeM P α) → (f : α → FreeM P β) →
    (q : Path (FreeM.bind x f)) → joinBind x f (splitBind x f q).1 (splitBind x f q).2 = q
  | .pure _, _, _ => rfl
  | .liftBind _ r, f, ⟨b, q⟩ => by
      simp only [splitBind, joinBind, joinBind_splitBind]
      rfl

/-- The completed paths through a bind are the pairs of a completed path through the first program
and one through the continuation at its output. -/
@[simps]
def bindEquiv {β : Type v'} (x : FreeM P α) (f : α → FreeM P β) :
    ((p : Path x) × Path (f (output x p))) ≃ Path (FreeM.bind x f) where
  toFun z := joinBind x f z.1 z.2
  invFun q := splitBind x f q
  left_inv z := splitBind_joinBind x f z.1 z.2
  right_inv q := joinBind_splitBind x f q

theorem output_pullMapLens {Q : PFunctor.{uA₂, uB₂}} (l : Lens P Q) (x : FreeM P α)
    (q : Path (x.mapLens l)) : output x (pullMapLens l x q) = output (x.mapLens l) q := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    rcases q with ⟨d, q⟩
    exact ih _ q

/-- A path through a program relabelled along a lens visits the images of the positions that the
pulled-back path visits, in the same order. -/
theorem positions_pullMapLens {Q : PFunctor.{uA₂, uB₂}} (l : Lens P Q) (x : FreeM P α)
    (q : Path (x.mapLens l)) :
    positions (x.mapLens l) q = (positions x (pullMapLens l x q)).map l.toFunA := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    rcases q with ⟨d, q⟩
    exact congrArg (List.cons (l.toFunA a)) (ih _ q)

/-- Pulling back the path that a section of the target interface selects gives the path that the
pulled-back section selects. -/
theorem pullMapLens_ofHandler {Q : PFunctor.{uA₂, uB₂}} (l : Lens P Q)
    (choose : (a : Q.A) → Q.B a) (x : FreeM P α) :
    pullMapLens l x (ofHandler choose (x.mapLens l)) =
      ofHandler (fun a => l.toFunB a (choose (l.toFunA a))) x := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    exact congrArg (Sigma.mk (β := fun b => Path (r b)) (l.toFunB a (choose (l.toFunA a)))) (ih _)

theorem charge_pullMapLens [Add ω] [Zero ω] {Q : PFunctor.{uA₂, uB₂}} (l : Lens P Q)
    {d : Q.A → ω} (x : FreeM P α) (q : Path (x.mapLens l)) :
    charge d (x.mapLens l) q = charge (d ∘ l.toFunA) x (pullMapLens l x q) := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    rcases q with ⟨e, q⟩
    exact congrArg (d (l.toFunA a) + ·) (ih _ q)

theorem charge_pullMap [Add ω] [Zero ω] {β : Type v'} (f : α → β) (x : FreeM P α)
    (q : Path (x.map f)) : charge c (x.map f) q = charge c x (pullMap f x q) := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    rcases q with ⟨b, q⟩
    exact congrArg (c a + ·) (ih b q)

/-- The charge of a path pushes forward along an additive map. -/
theorem charge_map_addMonoidHom {ω' : Type w'} [AddMonoid ω] [AddMonoid ω'] (φ : ω →+ ω')
    (x : FreeM P α) (p : Path x) : charge (φ ∘ c) x p = φ (charge c x p) := by
  induction x using FreeM.rec with
  | pure a => exact φ.map_zero.symm
  | liftBind a r ih =>
    rcases p with ⟨b, p⟩
    change φ (c a) + charge (φ ∘ c) (r b) p = φ (c a + charge c (r b) p)
    rw [ih b p, map_add]

/-- Relabelling along a lens whose target charge agrees with the source charge up to an additive
map `φ` charges every path by `φ` of the charge of its pullback. -/
theorem charge_mapLens_eq_map {ω' : Type w'} [AddMonoid ω] [AddMonoid ω']
    {Q : PFunctor.{uA₂, uB₂}} (φ : ω →+ ω') (l : Lens P Q) {d : Q.A → ω'}
    (hcd : ∀ a, d (l.toFunA a) = φ (c a)) (x : FreeM P α) (q : Path (x.mapLens l)) :
    charge d (x.mapLens l) q = φ (charge c x (pullMapLens l x q)) := by
  rw [charge_pullMapLens, ← charge_map_addMonoidHom]
  exact congrArg (charge · x _) (funext hcd)

/-- The charge of a path under a sum of charges is the sum of its charges. -/
theorem charge_finsetSum [AddCommMonoid ω] {ι : Type*} (s : Finset ι) (c : ι → P.A → ω)
    (x : FreeM P α) (p : Path x) :
    charge (fun a => ∑ i ∈ s, c i a) x p = ∑ i ∈ s, charge (c i) x p := by
  induction x using FreeM.rec with
  | pure a => exact Finset.sum_const_zero.symm
  | liftBind a r ih =>
    rcases p with ⟨b, p⟩
    change (∑ i ∈ s, c i a) + charge _ (r b) p = ∑ i ∈ s, (c i a + charge (c i) (r b) p)
    rw [ih b p, Finset.sum_add_distrib]

/-- A coordinate of a vector-valued path charge is the charge of that coordinate. -/
theorem charge_apply {ι : Type*} {ν : ι → Type w} [∀ i, AddMonoid (ν i)] (c : P.A → ∀ i, ν i)
    (x : FreeM P α) (p : Path x) (i : ι) :
    charge c x p i = charge (fun a => c a i) x p := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    rcases p with ⟨b, p⟩
    change (c a + charge c (r b) p) i = c a i + charge _ (r b) p
    rw [Pi.add_apply, ih b p]

/-- Every completed path through the relabelled program followed by the relabelled continuations
has the output of a completed path through the continuation at the output of some completed path
through the program. -/
theorem exists_output_bind_mapLens {R : PFunctor.{uA₂, uB₂}} {β : Type v'}
    {Q : α → PFunctor.{uA₃, uB₃}} (x : FreeM P α) (l : Lens P R) (y : (a : α) → FreeM (Q a) β)
    (l' : (a : α) → Lens (Q a) R)
    (q : Path (FreeM.bind (x.mapLens l) fun m => (y m).mapLens (l' m))) :
    ∃ (p : Path x) (r : Path (y (output x p))), output _ q = output (y _) r := by
  have key : ∀ m, m = output x (pullMapLens l x (splitBind (x.mapLens l) _ q).1) →
      ∀ r : Path ((y m).mapLens (l' m)),
        ∃ r' : Path (y (output x (pullMapLens l x (splitBind (x.mapLens l) _ q).1))),
          output _ r = output _ r' := by
    rintro m rfl r
    exact ⟨pullMapLens (l' _) (y _) r, (output_pullMapLens _ _ r).symm⟩
  obtain ⟨r, hr⟩ := key _ (output_pullMapLens l x _).symm (splitBind (x.mapLens l) _ q).2
  exact ⟨_, r, (output_splitBind _ _ q).trans hr⟩

/-- **Splitting relabelled sequencing.** A completed path through a program relabelled into a
common interface, followed by relabelled continuations, is a completed path through the program
and one through the continuation at its output. The outputs agree, and the charges add when the
common charge agrees with the source charges along the relabellings. -/
theorem exists_charge_bind_mapLens [AddMonoid ω] {R : PFunctor.{uA₂, uB₂}} {β : Type v'}
    {Q : α → PFunctor.{uA₃, uB₃}} (x : FreeM P α) (l : Lens P R) (y : (a : α) → FreeM (Q a) β)
    (l' : (a : α) → Lens (Q a) R) {c : P.A → ω} {d : (a : α) → (Q a).A → ω} {e : R.A → ω}
    (hc : ∀ a, e (l.toFunA a) = c a) (hd : ∀ m a, e ((l' m).toFunA a) = d m a)
    (q : Path (FreeM.bind (x.mapLens l) fun m => (y m).mapLens (l' m))) :
    ∃ (p : Path x) (r : Path (y (output x p))),
      charge e _ q = charge c x p + charge (d _) (y _) r ∧ output _ q = output (y _) r := by
  have key : ∀ m, m = output x (pullMapLens l x (splitBind (x.mapLens l) _ q).1) →
      ∀ r : Path ((y m).mapLens (l' m)),
        ∃ r' : Path (y (output x (pullMapLens l x (splitBind (x.mapLens l) _ q).1))),
          charge e _ r = charge (d _) (y _) r' ∧ output _ r = output _ r' := by
    rintro m rfl r
    refine ⟨pullMapLens (l' _) (y _) r, ?_, (output_pullMapLens _ _ r).symm⟩
    rw [charge_pullMapLens, show e ∘ (l' _).toFunA = d _ from funext (hd _)]
  obtain ⟨r, hr, ho⟩ := key _ (output_pullMapLens l x _).symm (splitBind (x.mapLens l) _ q).2
  refine ⟨_, r, ?_, (output_splitBind _ _ q).trans ho⟩
  rw [charge_splitBind, charge_pullMapLens, show e ∘ l.toFunA = c from funext hc, hr]

/-- **Sequencing relabelled programs, at reachable results.** A program relabelled into a common
interface, followed by relabelled continuations, has every completed path within the sum of the
two path budgets, when the continuation's budget holds at the outputs of completed paths through
the program and the common charge agrees with the source charges along the relabellings. -/
theorem charge_bind_mapLens_le_of_output [AddMonoid ω] [Preorder ω] [AddLeftMono ω]
    [AddRightMono ω] {R : PFunctor.{uA₂, uB₂}} {β : Type v'} {Q : α → PFunctor.{uA₃, uB₃}}
    (x : FreeM P α) (l : Lens P R) (y : (a : α) → FreeM (Q a) β) (l' : (a : α) → Lens (Q a) R)
    {c : P.A → ω} {d : (a : α) → (Q a).A → ω} {e : R.A → ω} {B₁ B₂ : ω}
    (hc : ∀ a, e (l.toFunA a) = c a) (hd : ∀ m a, e ((l' m).toFunA a) = d m a)
    (hx : ∀ p, charge c x p ≤ B₁)
    (hy : ∀ p r, charge (d (output x p)) (y (output x p)) r ≤ B₂)
    (q : Path (FreeM.bind (x.mapLens l) fun m => (y m).mapLens (l' m))) :
    charge e _ q ≤ B₁ + B₂ := by
  obtain ⟨p, r, hq, -⟩ := exists_charge_bind_mapLens x l y l' hc hd q
  exact hq.trans_le (add_le_add (hx p) (hy p r))

/-- **Sequencing relabelled programs.** A program relabelled into a common interface, followed by
relabelled continuations, has every completed path within the sum of the two path budgets, when the
common charge agrees with the source charges along the relabellings. -/
theorem charge_bind_mapLens_le [AddMonoid ω] [Preorder ω] [AddLeftMono ω] [AddRightMono ω]
    {R : PFunctor.{uA₂, uB₂}} {β : Type v'} {Q : α → PFunctor.{uA₃, uB₃}} (x : FreeM P α)
    (l : Lens P R) (y : (a : α) → FreeM (Q a) β) (l' : (a : α) → Lens (Q a) R)
    {c : P.A → ω} {d : (a : α) → (Q a).A → ω} {e : R.A → ω} {B₁ B₂ : ω}
    (hc : ∀ a, e (l.toFunA a) = c a) (hd : ∀ m a, e ((l' m).toFunA a) = d m a)
    (hx : ∀ p, charge c x p ≤ B₁) (hy : ∀ m p, charge (d m) (y m) p ≤ B₂)
    (q : Path (FreeM.bind (x.mapLens l) fun m => (y m).mapLens (l' m))) :
    charge e _ q ≤ B₁ + B₂ :=
  charge_bind_mapLens_le_of_output x l y l' hc hd hx (fun _ => hy _) q

section Refinement

variable [AddMonoid ω] [Preorder ω] [AddLeftMono ω] [AddRightMono ω] {Q : PFunctor.{uA₂, uB₂}}
  {α : Type uB}

/-- **Completed-path transfer through a free handler.** If every completed path through the
implementation of a call at `a` is charged at most `c a`, then every completed path through the
simulated program refines to a completed path through the source program with the same output
and at least its charge. No sign condition on the cost type is needed. -/
theorem exists_path_liftM (h : (a : P.A) → FreeM Q (P.B a)) {d : Q.A → ω}
    (hstep : ∀ a (r : Path (h a)), charge d (h a) r ≤ c a) (x : FreeM P α)
    (q : Path (x.liftM h)) :
    ∃ p : Path x, output x p = output (x.liftM h) q ∧ charge d (x.liftM h) q ≤ charge c x p := by
  induction x using FreeM.rec with
  | pure a => exact ⟨⟨⟩, rfl, le_rfl⟩
  | liftBind a r ih =>
    let s := splitBind (h a) (fun b => (r b).liftM h) q
    obtain ⟨p, hout, hle⟩ := ih (output (h a) s.1) s.2
    refine ⟨⟨output (h a) s.1, p⟩, ?_, ?_⟩
    · exact hout.trans (output_splitBind (h a) (fun b => (r b).liftM h) q).symm
    · exact (charge_splitBind (c := d) (h a) (fun b => (r b).liftM h) q).trans_le
        (add_le_add (hstep a s.1) hle)

/-- Completed-path bounds transfer through a free handler. -/
theorem charge_liftM_le_of_forall (h : (a : P.A) → FreeM Q (P.B a)) {d : Q.A → ω} {B : ω}
    (hstep : ∀ a (r : Path (h a)), charge d (h a) r ≤ c a) {x : FreeM P α}
    (hx : ∀ p : Path x, charge c x p ≤ B) (q : Path (x.liftM h)) :
    charge d (x.liftM h) q ≤ B := by
  obtain ⟨p, -, hle⟩ := exists_path_liftM h hstep x q
  exact hle.trans (hx p)

/-- Completed-path bounds restricted to an output predicate, such as success, transfer through a
free handler. -/
theorem charge_liftM_le_of_forall_output (h : (a : P.A) → FreeM Q (P.B a)) {d : Q.A → ω} {B : ω}
    (hstep : ∀ a (r : Path (h a)), charge d (h a) r ≤ c a) {x : FreeM P α} {S : α → Prop}
    (hx : ∀ p : Path x, S (output x p) → charge c x p ≤ B) (q : Path (x.liftM h))
    (hq : S (output (x.liftM h) q)) : charge d (x.liftM h) q ≤ B := by
  obtain ⟨p, hout, hle⟩ := exists_path_liftM h hstep x q
  exact hle.trans (hx p (by rw [hout]; exact hq))

end Refinement

section Exact

variable [AddMonoid ω] {Q : PFunctor.{uA₂, uB₂}} {α : Type uB}

/-- `Demand h d x p e`: the calls along `p` can each be answered by a completed path through its
implementation returning the answer `p` takes, with total target charge `e`. -/
def Demand (h : (a : P.A) → FreeM Q (P.B a)) (d : Q.A → ω) : (x : FreeM P α) → Path x → ω → Prop
  | .pure _, _, e => e = 0
  | .liftBind a r, ⟨b, p⟩, e => ∃ q : Path (h a), output (h a) q = b ∧
      ∃ e', Demand h d (r b) p e' ∧ e = charge d (h a) q + e'

/-- **The exact law of substitution.** The completed paths through a simulated program, read as
an output and a target charge, are exactly the completed paths through the source program
together with, for each call, a completed path through its implementation returning the answer
taken. -/
theorem exists_path_liftM_iff (h : (a : P.A) → FreeM Q (P.B a)) (d : Q.A → ω) (x : FreeM P α)
    (v : α) (e : ω) :
    (∃ q : Path (x.liftM h), output (x.liftM h) q = v ∧ charge d (x.liftM h) q = e) ↔
      ∃ p : Path x, output x p = v ∧ Demand h d x p e := by
  induction x using FreeM.rec generalizing e with
  | pure a => exact ⟨fun ⟨_, hv, he⟩ => ⟨⟨⟩, hv, he.symm⟩, fun ⟨_, hv, he⟩ => ⟨⟨⟩, hv, he.symm⟩⟩
  | liftBind a r ih =>
    constructor
    · rintro ⟨q, hv, rfl⟩
      let s := splitBind (h a) (fun b => (r b).liftM h) q
      obtain ⟨p, hp, hd⟩ := (ih (output (h a) s.1) _).1
        ⟨s.2, (output_splitBind (h a) (fun b => (r b).liftM h) q).symm.trans hv, rfl⟩
      exact ⟨⟨output (h a) s.1, p⟩, hp, s.1, rfl, _, hd,
        charge_splitBind (c := d) (h a) (fun b => (r b).liftM h) q⟩
    · rintro ⟨⟨b, p⟩, hv, q₁, rfl, e', hd, rfl⟩
      obtain ⟨q₂, hq₂, rfl⟩ := (ih (output (h a) q₁) e').2 ⟨p, hv, hd⟩
      exact ⟨joinBind (h a) (fun b => (r b).liftM h) q₁ q₂,
        (output_joinBind (h a) (fun b => (r b).liftM h) q₁ q₂).trans hq₂,
        charge_joinBind (c := d) (h a) (fun b => (r b).liftM h) q₁ q₂⟩

end Exact

/-- With subsingleton answers a program has exactly one completed path. -/
instance subsingleton [∀ a, Subsingleton (P.B a)] (x : FreeM P α) : Subsingleton (Path x) := by
  induction x using FreeM.rec with
  | pure a => exact inferInstanceAs (Subsingleton PUnit)
  | liftBind a r ih =>
    constructor
    rintro ⟨b₁, p₁⟩ ⟨b₂, p₂⟩
    obtain rfl := Subsingleton.elim b₁ b₂
    rw [Subsingleton.elim p₁ p₂]

/-- With subsingleton answers the completed-path bound is the charge of the one path, which any
answering function picks. -/
theorem forall_charge_le_iff_ofHandler [∀ a, Subsingleton (P.B a)] [Add ω] [Zero ω] [LE ω]
    (choose : (a : P.A) → P.B a) (x : FreeM P α) {B : ω} :
    (∀ p : Path x, charge c x p ≤ B) ↔ charge c x (Path.ofHandler choose x) ≤ B :=
  ⟨fun h => h _, fun h p => Subsingleton.elim (Path.ofHandler choose x) p ▸ h⟩

end Path

/-! ## Charges that depend on the node -/

namespace Displayed.Decoration

/-- The node weights of `x` read off the charge of each node's operation. -/
def ofCharge (c : P.A → ω) : (x : FreeM P α) → Decoration (fun _ => ω) x
  | .pure _ => PUnit.unit
  | .liftBind a r => ⟨c a, fun b => ofCharge c (r b)⟩

/-- Every node weight is at most `bound`. -/
def AllLE [LE ω] (bound : ω) : (x : FreeM P α) → Decoration (fun _ => ω) x → Prop
  | .pure _, _ => True
  | .liftBind _ r, ⟨w, ds⟩ => w ≤ bound ∧ ∀ b, AllLE bound (r b) (ds b)

end Displayed.Decoration

namespace Path

open Displayed

variable {c : P.A → ω}

/-- The total weight of the nodes along a completed path. -/
def chargeDec [Add ω] [Zero ω] :
    (x : FreeM P α) → Displayed.Decoration (fun _ => ω) x → Path x → ω
  | .pure _, _, _ => 0
  | .liftBind _ r, ⟨w, ds⟩, ⟨b, p⟩ => w + chargeDec (r b) (ds b) p

/-- Position charges are the node weights read off the operations. -/
theorem chargeDec_ofCharge [Add ω] [Zero ω] (x : FreeM P α) (p : Path x) :
    chargeDec x (Decoration.ofCharge c x) p = charge c x p := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    rcases p with ⟨b, p⟩
    exact congrArg (c a + ·) (ih b p)

/-- Node weights at most `bound` bound a path's weight by its length times `bound`. -/
theorem chargeDec_le_length_nsmul [AddMonoid ω] [Preorder ω] [AddLeftMono ω] [AddRightMono ω]
    {bound : ω} (x : FreeM P α) (d : Displayed.Decoration (fun _ => ω) x)
    (hd : Decoration.AllLE bound x d) (p : Path x) : chargeDec x d p ≤ length x p • bound := by
  induction x using FreeM.rec with
  | pure a => exact (zero_nsmul bound).ge
  | liftBind a r ih =>
    rcases d with ⟨w, ds⟩
    rcases p with ⟨b, p⟩
    change w + chargeDec (r b) (ds b) p ≤ (length (r b) p + 1) • bound
    rw [succ_nsmul']
    exact add_le_add hd.1 (ih b (ds b) (hd.2 b) p)

end Path

/-! ## Running a bind with the path taken -/

/-- Running a bind and returning its path is running the first program with its path, then the
continuation at that path's output with its own, and joining the two. -/
theorem withPath_bind {β : Type v'} (x : FreeM P α) (f : α → FreeM P β) :
    withPath (FreeM.bind x f) = FreeM.bind (withPath x) fun p =>
      FreeM.map (Path.joinBind x f p) (withPath (f (output x p))) := by
  induction x using FreeM.rec with
  | pure a =>
    change withPath (f a) = FreeM.map id (withPath (f a))
    simp
  | liftBind a r ih =>
    rw [withPath_liftBind_bind]
    change withPath (FreeM.liftBind a fun b => FreeM.bind (r b) f) = _
    rw [withPath_liftBind]
    refine congrArg (FreeM.liftBind a) (funext fun b => ?_)
    rw [ih, FreeM.map_bind]
    refine congrArg (FreeM.bind (withPath (r b))) (funext fun p => ?_)
    rw [← FreeM.comp_map]
    rfl

/-! ## Running with the charge of the path taken -/

/-- Run a free program and return the charge of the completed path it takes: the charge analogue
of `withPathLength`. -/
def withPathCharge [Add ω] [Zero ω] (c : P.A → ω) (program : FreeM P α) : FreeM P ω :=
  FreeM.map (Path.charge c program) (withPath program)

@[simp]
theorem withPathCharge_pure [Add ω] [Zero ω] (c : P.A → ω) (x : α) :
    withPathCharge c (pure x : FreeM P α) = pure 0 :=
  rfl

theorem withPathCharge_liftBind [Add ω] [Zero ω] (c : P.A → ω) (a : P.A)
    (next : P.B a → FreeM P α) :
    withPathCharge c (FreeM.liftBind a next) =
      FreeM.liftBind a fun answer => FreeM.map (c a + ·) (withPathCharge c (next answer)) := by
  unfold withPathCharge
  change FreeM.liftBind a (fun answer =>
      FreeM.map (Path.charge c (FreeM.liftBind a next))
        (FreeM.map (fun path : Path (next answer) =>
          (⟨answer, path⟩ : Path (FreeM.liftBind a next)))
          (withPath (next answer)))) =
    FreeM.liftBind a (fun answer =>
      FreeM.map (c a + ·) (FreeM.map (Path.charge c (next answer)) (withPath (next answer))))
  apply congrArg (FreeM.liftBind a)
  funext answer
  rw [← FreeM.comp_map, ← FreeM.comp_map]
  apply congrArg (fun f => FreeM.map f (withPath (next answer)))
  funext tail
  rfl

/-- The length of the path taken is its unit charge. -/
theorem withPathLength_eq_withPathCharge (program : FreeM P α) :
    withPathLength program = withPathCharge (fun _ => 1) program := by
  unfold withPathLength withPathCharge
  exact congrArg (fun f => FreeM.map f (withPath program)) (funext (Path.length_eq_charge_one _))

end PFunctor.FreeM
