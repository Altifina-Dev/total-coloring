import TotalColoring.FlowSimpleVisitSlice

/-! Section 7. Sum over the first landing before applying the
deletion estimate. This brings in the small column sums from the
missed starts, both for visits and for later insertions. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {M A : Matrix V V ℝ} {n : ℕ}

theorem pair_group (μ : V → V → PairRoute V n → ℝ)
    (dom : ∀ x y r, μ x y r ≤ 2 * pairWeight A M n x y r)
    (x : V) (F : V → PairRoute V n → Prop) [∀ y r, Decidable (F y r)] :
    (∑ y, ∑ r : PairRoute V n, if F y r then μ x y r else 0) ≤
      2 / (n : ℝ) * ∑ i : Fin n, ∑ z, A x z * ∑ y, ∑ j : Jumps V i.val,
        if F y ⟨i, z, j⟩ then weight M A i.val {x} z y j else 0 := by
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, mul_sum]
  conv_lhs =>
    rw [sum_comm]
    arg 2
    ext i
    rw [sum_comm]
  refine sum_le_sum fun i _ => sum_le_sum fun z _ =>
    sum_le_sum fun y _ => sum_le_sum fun j _ => ?_
  split
  · exact (dom x y ⟨i, z, j⟩).trans_eq (by unfold pairWeight; dsimp; ring)
  · simp

theorem pair_average_bound {c : ℝ} {f : Fin n → ℝ} (cn : 0 ≤ c) (each : ∀ i, f i ≤ c) :
    2 / (n : ℝ) * ∑ i, f i ≤ 2 * c := by
  by_cases hn : n = 0
  · simp [hn, cn]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun i _ => each i))
    (by positivity : 0 ≤ 2 / (n : ℝ))).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, ← mul_assoc,
    div_mul_cancel₀ _ (by exact_mod_cast hn)]

theorem pair_marked (hm : Kernel M) (ha : Kernel A) (T : Finset V) {t : ℝ}
    (tn : 0 ≤ t) (first : ∀ z, ∑ x ∈ T, A x z ≤ t)
    (μ : V → V → PairRoute V n → ℝ)
    (dom : ∀ x y r, μ x y r ≤ 2 * pairWeight A M n x y r)
    (m a : V → V → Prop) {c : ℝ} (cn : 0 ≤ c)
    (bound : (∑ x, removed M (mask M m) x) + (∑ z, removed A (mask A a) z) ≤ c) :
    (∑ x ∈ T, ∑ y, ∑ r : PairRoute V n,
      if hits m a r.1.val r.2.1 y r.2.2 then μ x y r else 0) ≤
      2 * (t * (n * c)) := by
  let L := cost M A (mask M m) (mask A a)
  have del := pair_deletion hm ha m a
  have point (x) : (∑ y, ∑ r : PairRoute V n,
      if hits m a r.1.val r.2.1 y r.2.2 then μ x y r else 0) ≤
      2 / (n : ℝ) * ∑ i : Fin n, ∑ z, A x z * L i.val z := by
    refine (pair_group μ dom x (fun y r => hits m a r.1.val r.2.1 y r.2.2)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sum_le_sum fun i _ => sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (marked_slice hm ha m a i.val {x} z) (ha.nn x z)
  refine (sum_le_sum fun x _ => point x).trans ?_
  rw [← mul_sum, sum_comm]
  apply pair_average_bound (by positivity)
  intro i
  rw [sum_comm]
  calc
    _ ≤ ∑ z, t * L i.val z := by
      apply sum_le_sum
      intro z _
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (first z) (del.positive _ _)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ tn
      refine (del.cost_sum i.val).trans ?_
      have le : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast (show i.val + 1 ≤ n from i.isLt)
      have rm := sum_nonneg (s := univ) fun x _ => del.rm x
      have ra := sum_nonneg (s := univ) fun x _ => del.ra x
      refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg n))
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right le rm)
        (mul_le_mul_of_nonneg_right (by linarith only [le]) ra)

end TotalColoring.StoppedWalk
