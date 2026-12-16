import MultiGrouped.Run
import MultiRestriction.GroupSum

/-! The representative counts use the actual parts in the host.
Only the decision to group a core uses its earlier size. -/

namespace MultiTotal.Accounting

open Finset Graph TotalColoring.Host Division.Frame Restriction
open scoped Classical
noncomputable section

variable {V E I J U F K : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}
    [Fintype V] [Fintype U] [Fintype J] [DecidableEq F] {p : ℕ}
    {B : Packing C G μ d θ} {S : Support C G H A d} (R : Setup B S p)

theorem ordinary_size (i : J) (fixed : P.opposite (C.head i) = C.head i) :
    R.frame.size i = (P.part (C.head i)).card := by
  change (C.body i).card = _
  rw [Grouping.body,Grouping.R,ite_eq_left fixed,union_empty]
  rfl

theorem ordinary_empty (i : J) (fixed : P.opposite (C.head i) = C.head i) :
    part R.plan i false = ∅ := by
  rw [← card_eq_zero,R.part_eq,B.card_shore]
  apply (B.label i).ordinary
  rw [Grouping.R,ite_eq_left fixed]

theorem bipartite_size (i : J) (paired : P.opposite (C.head i) ≠ C.head i) :
    R.frame.size i = (P.part (C.head i)).card + (P.part (P.opposite (C.head i))).card := by
  change (C.body i).card = _
  rw [Grouping.body,card_union_of_disjoint (C.disjoint i),Grouping.R,ite_eq_right paired]
  rfl

theorem bipartite_nonempty (i : J) (paired : P.opposite (C.head i) ≠ C.head i)
    (ne : (P.part (P.opposite (C.head i))).Nonempty) :
    (part R.plan i false).Nonempty := by
  obtain ⟨x,hx⟩ := ne
  have xr : x ∈ C.R i := by rwa [Grouping.R,ite_eq_right paired]
  obtain ⟨f,_⟩ := (B.label i).right x xr
  rw [← card_pos,R.part_eq,B.card_shore]
  exact Nat.zero_lt_of_lt f.isLt

theorem bipartite_tilt (i : J) (paired : P.opposite (C.head i) ≠ C.head i)
    (ne : (P.part (P.opposite (C.head i))).Nonempty) :
    ((part R.plan i true).card:ℝ) - (part R.plan i false).card =
      ((P.part (C.head i)).card:ℝ) - (P.part (P.opposite (C.head i))).card := by
  have pos := bipartite_nonempty R i paired ne
  rw [← card_pos,R.part_eq,B.card_shore] at pos
  have hr : C.R i = P.part (P.opposite (C.head i)) := by
    rw [Grouping.R,ite_eq_right paired]
  have balance : (B.label i).l + (P.part (P.opposite (C.head i))).card =
      (B.label i).r + (P.part (C.head i)).card :=
    (congrArg (fun z : Finset V => (B.label i).l + z.card) hr.symm).trans
      ((B.label i).paired (Nat.ne_of_gt pos)).2.2
  have mass := congrArg (Nat.cast : ℕ → ℝ) balance
  push_cast at mass
  simp only [R.part_eq,B.card_shore,↓reduceIte,Bool.false_eq_true]
  linarith only [mass]

variable {N t : ℕ} {δ η a : ℝ} {L Z : K → Finset (B.Point U)}
    {Y : Finset (Finset (B.Point U))} {W : Finset (B.Point U)}
    {O : Finset ↥A} {M : Fin t → Finset ↥A} {D X : Fin t → Finset (B.Point U × B.Point U)}

theorem ordinary (r : Bounds R.frame L Z Y W N δ η a M D X)
    (i : J) (fixed : P.opposite (C.head i) = C.head i) :
    part R.plan i false = ∅ ∧
      misses (S.graph B) M D X (part R.plan i true) ≤ 1.4*(P.part (C.head i)).card := by
  have empty := ordinary_empty R i fixed
  have total := r.total i
  rw [ordinary_size R i fixed,empty] at total
  refine ⟨empty,?_⟩
  have zero : misses (S.graph B) M D X ∅ = 0 := by simp [misses]
  rwa [zero,add_zero] at total

theorem bipartite (h : Family R.frame L Z O M D X) (r : Bounds R.frame L Z Y W N δ η a M D X)
    (left : ∀ i, L i ⊆ R.plan.X ∪ R.plan.W) (right : ∀ i, Z i ⊆ R.plan.X ∪ R.plan.W)
    (i : J) (paired : P.opposite (C.head i) ≠ C.head i)
    (ne : (P.part (P.opposite (C.head i))).Nonempty) :
    (part R.plan i false).Nonempty ∧
    misses (S.graph B) M D X (part R.plan i true) +
      misses (S.graph B) M D X (part R.plan i false) ≤
      2.9 * max ((P.part (C.head i)).card:ℝ) (P.part (P.opposite (C.head i))).card ∧
    (∀ c x y, (x,y) ∈ D c →
      (x ∈ part R.plan i true ↔ y ∈ part R.plan i false) ∧
      (x ∈ part R.plan i false ↔ y ∈ part R.plan i true)) ∧
    |hits (S.graph B) M (part R.plan i true) - hits (S.graph B) M (part R.plan i false) -
      t*(((P.part (C.head i)).card:ℝ) - (P.part (P.opposite (C.head i))).card)| ≤ 5*a*d := by
  have pos := bipartite_nonempty R i paired ne
  refine ⟨pos,(r.total i).trans ?_,
    fun c x y he => auxiliary_balance R.frame i pos (h.pairs c x y he),?_⟩
  · rw [bipartite_size R i paired,Nat.cast_add]
    let m := ((P.part (C.head i)).card:ℝ)
    let n := ((P.part (P.opposite (C.head i))).card:ℝ)
    have nn : 0 ≤ m := Nat.cast_nonneg _
    linarith only [le_max_left m n,le_max_right m n,nn]
  · rw [← bipartite_tilt R i paired ne]
    exact grouped_signed h r left right i pos

end
end MultiTotal.Accounting
