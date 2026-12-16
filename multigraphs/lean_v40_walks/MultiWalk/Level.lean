import TotalColoring.Level

/-! The sharper coarea estimate for Lemma 9.2. The positive differences
use exactly half the energy by symmetry. Minimizing over the finitely many
attained sets supplies a threshold even in the equality case. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk

variable {V : Type} [Fintype V] {A : Matrix V V ℝ}

private theorem variation_le (h : Kernel A) (g : V → ℝ) (a N Q : ℝ) :
    4 * Q * N * variation A g a ≤ N ^ 2 * energy A g + 2 * Q ^ 2 * (above g a).card := by
  classical
  let w (x y : V) := A x y * max (g x - g y) 0 ^ 2
  have pair (x y : V) : A x y * (g x - g y) ^ 2 = w x y + w y x := by
    unfold w
    rw [h.flip y x]
    rcases le_total (g y) (g x) with l | l
    · rw [max_eq_left (sub_nonneg.mpr l), max_eq_right (sub_nonpos.mpr l)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr l), max_eq_left (sub_nonneg.mpr l)]
      ring
  have twice : energy A g = 2 * ∑ x, ∑ y, w x y := by
    unfold energy
    simp only [pair, sum_add_distrib]
    rw [sum_comm (f := fun x y => w y x), two_mul]
  have point (x y : V) :
      2 * Q * N * (A x y * max (g x - max (g y) a) 0) ≤
        N ^ 2 * w x y + (if a < g x then Q ^ 2 else 0) * A x y := by
    unfold w
    by_cases hz : 0 < g x - max (g y) a
    · have ga := (le_max_right (g y) a).trans_lt (sub_pos.mp hz)
      rw [ite_eq_left ga, max_eq_left hz.le]
      have sq := pow_le_pow_left₀ hz.le
        ((sub_le_sub_left (le_max_left (g y) a) (g x)).trans (le_max_left _ 0)) 2
      have lin := sq_nonneg (Q - N * (g x - max (g y) a))
      linarith only [mul_nonneg (h.nn x y) lin,
        mul_le_mul_of_nonneg_left sq (mul_nonneg (sq_nonneg N) (h.nn x y))]
    · rw [max_eq_right (not_lt.mp hz), mul_zero, mul_zero]
      exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (h.nn x y) (sq_nonneg _)))
        (mul_nonneg (by split <;> positivity) (h.nn x y))
  have rows (x : V) :
      2 * Q * N * (∑ y, A x y * max (g x - max (g y) a) 0) ≤
        N ^ 2 * (∑ y, w x y) + (if a < g x then Q ^ 2 else 0) := by
    rw [mul_sum]
    refine (sum_le_sum (s := univ) (fun y _ => point x y)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    exact add_le_add le_rfl (mul_le_of_le_one_right (by split <;> positivity) (h.row x))
  have total := sum_le_sum (s := univ) (fun x _ => rows x)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul] at total
  rw [twice]
  unfold variation above
  linarith only [total]

theorem level (h : Kernel A) {a N c : ℝ} (ha : 0 < a) (hn : 0 < N) (hc : 0 < c)
    (enough : 4 ≤ a * N) {f : V → ℝ} (pos : ∀ i, 0 ≤ f i) (mass : ∑ i, f i ≤ 1)
    (small : N * (2 * (normSq f - normSq (A *ᵥ f))) ≤ (a / 2 * c) ^ 2) :
    ∃ t, a / 2 ≤ t ∧ t < a ∧ ((above (f + A *ᵥ f) t).card : ℝ) ≤ N ∧
      cut A (above (f + A *ᵥ f) t) ≤ c ∧
      ∀ y ∉ above (f + A *ᵥ f) t, (A *ᵥ f) y ≤ a := by
  classical
  let g := f + A *ᵥ f
  have nn (x : V) : 0 ≤ g x := add_nonneg (pos x) (h.positive pos x)
  have size : ((above g (a / 2)).card : ℝ) ≤ N := by
    apply above_size nn (by positivity)
    simp only [g, Pi.add_apply, sum_add_distrib]
    linarith only [mass, h.mass pos, enough]
  have en : N * energy A g ≤ 2 * (a / 2 * c) ^ 2 := by
    unfold g
    linarith only [small, mul_le_mul_of_nonneg_left (h.energy_le f) hn.le]
  have cap : variation A g (a / 2) ≤ a / 2 * c := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * (a / 2 * c) * N by positivity)
    linarith only [variation_le h g (a / 2) N (a / 2 * c),
      mul_le_mul_of_nonneg_left en hn.le, mul_le_mul_of_nonneg_left size (sq_nonneg (a / 2 * c))]
  let sets : Finset (Finset V) := univ.filter fun U => ∃ t, a / 2 ≤ t ∧ t < a ∧ above g t = U
  have mem (t : ℝ) (lo : a / 2 ≤ t) (hi : t < a) : above g t ∈ sets :=
    mem_filter.mpr ⟨mem_univ _, t, lo, hi, rfl⟩
  have gap : a / 2 < a := by linarith only [ha]
  obtain ⟨U, hU, least⟩ := exists_min_image sets (cut A) ⟨_, mem _ le_rfl gap⟩
  obtain ⟨t, low, high, rfl⟩ := (mem_filter.mp hU).2
  refine ⟨t, low, high, ?_, ?_, ?_⟩
  · have sub : above g t ⊆ above g (a / 2) :=
      fun _ hx => mem_above.mpr (low.trans_lt (mem_above.mp hx))
    exact (Nat.cast_le.mpr (card_le_card sub)).trans size
  · have lower := h.coarea g gap.le (fun u l r => least _ (mem u l r))
    apply le_of_mul_le_mul_left _ (show 0 < a / 2 by positivity)
    change a / 2 * cut A (above g t) ≤ _
    linarith only [lower, cap]
  · intro y hy
    have small_y : g y ≤ t := le_of_not_gt fun big => hy (mem_above.mpr big)
    exact (le_add_of_nonneg_left (pos y)).trans (small_y.trans high.le)

end MultiTotal.Walk
