import TotalColoring.Coarea

/-! Section 7, level-set lemma. N is the absolute size bound on a set
to which the cut hypothesis applies. The two thresholds are a and 2a. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem above_size {g : V → ℝ} (pos : ∀ x, 0 ≤ g x) {a N : ℝ} (ha : 0 < a)
    (budget : ∑ x, g x ≤ a * N) : ((above g a).card : ℝ) ≤ N := by
  apply le_of_mul_le_mul_left _ ha
  calc
    _ = ∑ _x ∈ above g a, a := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ above g a, g x := sum_le_sum fun _ hx => (mem_above.mp hx).le
    _ ≤ ∑ x, g x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => pos x)
    _ ≤ _ := budget

namespace Kernel

variable {A : Matrix V V ℝ} (h : Kernel A)

include h

omit [DecidableEq V] in
theorem variation_upper (g : V → ℝ) (a N Q : ℝ) :
    2 * Q * N * variation A g a ≤ N ^ 2 * energy A g + Q ^ 2 * (above g a).card := by
  classical
  have point (x y : V) :
      2 * Q * N * (A x y * max (g x - max (g y) a) 0) ≤
        N ^ 2 * (A x y * (g x - g y) ^ 2) +
          (if a < g x then Q ^ 2 else 0) * A x y := by
    by_cases hz : 0 < g x - max (g y) a
    · have ga := (le_max_right (g y) a).trans_lt (sub_pos.mp hz)
      rw [ite_eq_left ga, max_eq_left hz.le]
      have sq := pow_le_pow_left₀ hz.le
        (sub_le_sub_left (le_max_left (g y) a) (g x)) 2
      have lin := sq_nonneg (Q - N * (g x - max (g y) a))
      linarith only [mul_nonneg (h.nn x y) lin,
        mul_le_mul_of_nonneg_left sq (mul_nonneg (sq_nonneg N) (h.nn x y))]
    · rw [max_eq_right (not_lt.mp hz), mul_zero, mul_zero]
      exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (h.nn x y) (sq_nonneg _)))
        (mul_nonneg (by split <;> positivity) (h.nn x y))
  have rows (x : V) :
      2 * Q * N * (∑ y, A x y * max (g x - max (g y) a) 0) ≤
        N ^ 2 * (∑ y, A x y * (g x - g y) ^ 2) + (if a < g x then Q ^ 2 else 0) := by
    rw [mul_sum]
    refine (sum_le_sum (s := univ) (fun y _ => point x y)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    exact add_le_add le_rfl (mul_le_of_le_one_right (by split <;> positivity) (h.row x))
  have total := sum_le_sum (s := univ) (fun x _ => rows x)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul] at total
  unfold variation energy above
  rwa [mul_comm (Q ^ 2)]

/-- A low-loss vector has few large entries after the jump on W. -/
theorem level (W : Finset V) {a N c k : ℝ} (ha : 0 < a) (hn : 0 < N) (hc : 0 < c)
    (enough : 2 ≤ a * N)
    (cuts : ∀ U : Finset V, (U.card : ℝ) ≤ N → k ≤ ((U ∩ W).card : ℝ) → c ≤ cut A U)
    {f : V → ℝ} (pos : ∀ i, 0 ≤ f i) (mass : ∑ i, f i ≤ 1)
    (small : N * (4 * (normSq f - normSq (A *ᵥ f))) < (a * c) ^ 2) :
    (((above (A *ᵥ f) (2 * a)) ∩ W).card : ℝ) < k := by
  classical
  let g := f + A *ᵥ f
  have nn (x : V) : 0 ≤ g x := add_nonneg (pos x) (h.positive pos x)
  have size : ((above g a).card : ℝ) ≤ N := by
    apply above_size nn ha
    simp only [g, Pi.add_apply, sum_add_distrib]
    linarith only [mass, h.mass pos, enough]
  by_contra! big
  have each (t : ℝ) (l : a ≤ t) (u : t < 2 * a) : c ≤ cut A (above g t) := by
    apply cuts
    · have sub : above g t ⊆ above g a := fun _ hx => mem_above.mpr (l.trans_lt (mem_above.mp hx))
      exact le_trans (Nat.cast_le.mpr (card_le_card sub)) size
    · have sub : above (A *ᵥ f) (2 * a) ⊆ above g t := by
        intro x hx
        exact mem_above.mpr ((u.trans (mem_above.mp hx)).trans_le (le_add_of_nonneg_left (pos x)))
      exact big.trans (Nat.cast_le.mpr (card_le_card (inter_subset_inter sub (Subset.refl W))))
  have lower : a * c ≤ variation A g a := by
    have l := h.coarea g (show a ≤ 2 * a by linarith) each
    linarith only [l]
  have upper := h.variation_upper g a N (a * c)
  have less : N * energy A g < (a * c) ^ 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h.energy_le f) hn.le) small
  linarith only [upper, mul_le_mul_of_nonneg_left lower (show 0 ≤ 2 * (a * c) * N by positivity),
    mul_le_mul_of_nonneg_left size (sq_nonneg (a * c)), mul_lt_mul_of_pos_left less hn]

end Kernel

end TotalColoring.StoppedWalk
