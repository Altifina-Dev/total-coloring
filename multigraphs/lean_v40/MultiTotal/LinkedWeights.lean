import MultiTotal.LinkedPatterns

/-!
# Rows for a fixed pattern of linked objects

At a repeat position the only allowed value in the row is the object
at the leader. A first occurrence may choose any object admitted by its
parent, or any object when it is a root.
-/

namespace MultiTotal.Linked

open Finset
open scoped Classical
noncomputable section

structure Data (Q : Type) [Fintype Q] (j : ℕ) where
  p : Q → ℝ
  roots : Finset (Pos j)
  parent : Pos j → Pos j
  R : Pos j → Q → Q → Prop
  u : Pos j → Q → ℝ
  m : Pos j → ℝ
  d : Pos j → ℝ
  nn : ∀ q, 0 ≤ p q
  start : 0 ∈ roots
  earlier : ∀ i ∉ roots, parent i < i
  unit : ∀ i ∈ roots, ∀ q, 0 ≤ u i q ∧ u i q ≤ 1
  root_sum : ∀ i ∈ roots, ∑ q, p q * u i q ≤ m i
  child_sum : ∀ i ∉ roots, ∀ q, ∑ t ∈ univ.filter (R i q), p t ≤ d i

namespace Data

variable {Q α : Type} [Fintype Q] {j : ℕ} (D : Data Q j)

def valid (x : Pos j → Q) : Prop := ∀ i ∉ D.roots, D.R i (x (D.parent i)) (x i)

def weight (x : Pos j → Q) : ℝ :=
  (∏ i ∈ D.roots, D.u i (x i)) * ∏ q ∈ univ.image x, D.p q

def cost (i : Pos j) : ℝ := if i ∈ D.roots then D.m i else D.d i

theorem weight_nn (x : Pos j → Q) : 0 ≤ D.weight x :=
  mul_nonneg (prod_nonneg fun i hi => (D.unit i hi _).1) (prod_nonneg fun _ _ => D.nn _)

theorem m_nn {i : Pos j} (hi : i ∈ D.roots) : 0 ≤ D.m i :=
  (sum_nonneg fun q _ => mul_nonneg (D.nn q) (D.unit i hi q).1).trans (D.root_sum i hi)

theorem d_nn [Nonempty Q] {i : Pos j} (hi : i ∉ D.roots) : 0 ≤ D.d i :=
  (sum_nonneg fun _ _ => D.nn _).trans (D.child_sum i hi (Classical.arbitrary Q))

variable (C : Pos j → α)

def row (i : Pos j) (x : Pos j → Q) (q : Q) : ℝ :=
  if i ∈ firsts C then
    if i ∈ D.roots then D.p q * D.u i q
    else if D.R i (x (D.parent i)) q then D.p q else 0
  else if q = x (leader C i) then
    if i ∈ D.roots then D.u i q else 1
  else 0

theorem row_nn (i : Pos j) (x : Pos j → Q) (q : Q) : 0 ≤ D.row C i x q := by
  by_cases root : i ∈ D.roots
  · have u := (D.unit i root q).1
    simp only [row, ite_eq_left root]
    split
    · exact mul_nonneg (D.nn q) u
    · split <;> first | exact u | exact le_rfl
  · simp only [row, ite_eq_right root]
    split <;> split <;> first | exact D.nn q | exact zero_le_one | exact le_rfl

theorem row_past (i : Pos j) (x y : Pos j → Q) (h : ∀ k < i, x k = y k) (q : Q) :
    D.row C i x q = D.row C i y q := by
  by_cases fresh : i ∈ firsts C
  · by_cases root : i ∈ D.roots
    · simp [row, fresh, root]
    · simp [row, fresh, root, h _ (D.earlier i root)]
  · simp [row, fresh, h _ (prior C fresh)]

theorem row_sum (i : Pos j) (x : Pos j → Q) :
    ∑ q, D.row C i x q ≤ if i ∈ firsts C then D.cost i else 1 := by
  by_cases fresh : i ∈ firsts C
  · by_cases root : i ∈ D.roots
    · simpa only [row, cost, ite_eq_left fresh, ite_eq_left root] using D.root_sum i root
    · simp only [row, cost, ite_eq_left fresh, ite_eq_right root]
      rw [← sum_filter]
      exact D.child_sum i root _
  · simp only [row, ite_eq_right fresh, Fintype.sum_ite_eq']
    split
    · next root => exact (D.unit i root _).2
    · exact le_rfl

theorem row_product {x : Pos j → Q} (hx : D.valid x) (h : Matches C x) :
    (∏ i, D.row C i x (x i)) = D.weight x := by
  have eq (i : Pos j) : D.row C i x (x i) =
      (if i ∈ D.roots then D.u i (x i) else 1) *
        (if i ∈ firsts C then D.p (x i) else 1) := by
    by_cases fresh : i ∈ firsts C
    · by_cases root : i ∈ D.roots
      · simp [row, fresh, root, mul_comm]
      · simp [row, fresh, root, hx i root]
    · have repeat_eq := (h i (leader C i)).mpr (same C i).symm
      simp only [row, ite_eq_right fresh, ite_eq_left repeat_eq, mul_one]
  simp_rw [eq]
  rw [prod_mul_distrib, Fintype.prod_ite_mem, Fintype.prod_ite_mem,
    distinct_product C D.p h, weight]

end Data
end
end MultiTotal.Linked
