import TotalColoring.Level

/-! In the return estimate one needs the cut of the same level set
that contains the large coordinates of the next column. -/

namespace TotalColoring.StoppedWalk.Kernel

open Finset Matrix

variable {V : Type*} [Fintype V] {A : Matrix V V ℝ} (h : Kernel A)

include h

theorem low_cut_level {a N c : ℝ} (ha : 0 < a) (hn : 0 < N) (hc : 0 < c)
    (enough : 4 ≤ a * N) {f : V → ℝ} (pos : ∀ i, 0 ≤ f i) (mass : ∑ i, f i ≤ 1)
    (small : N * (4 * (normSq f - normSq (A *ᵥ f))) < (a / 2 * c) ^ 2) :
    ∃ U : Finset V, (U.card : ℝ) ≤ N ∧ cut A U < c ∧ ∀ y ∉ U, (A *ᵥ f) y ≤ a := by
  let g := f + A *ᵥ f
  have nn (x : V) : 0 ≤ g x := add_nonneg (pos x) (h.positive pos x)
  have size : ((above g (a / 2)).card : ℝ) ≤ N := by
    apply above_size nn (by positivity)
    simp only [g, Pi.add_apply, sum_add_distrib]
    linarith only [mass, h.mass pos, enough]
  have level : ∃ t, a / 2 ≤ t ∧ t < a ∧ cut A (above g t) < c := by
    by_contra! no
    have lower : a / 2 * c ≤ variation A g (a / 2) := by
      linarith only [h.coarea g (show a / 2 ≤ a by linarith only [ha]) no]
    have upper := h.variation_upper g (a / 2) N (a / 2 * c)
    have less : N * energy A g < (a / 2 * c) ^ 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h.energy_le f) hn.le) small
    linarith only [upper,
      mul_le_mul_of_nonneg_left lower (show 0 ≤ 2 * (a / 2 * c) * N by positivity),
      mul_le_mul_of_nonneg_left size (sq_nonneg (a / 2 * c)), mul_lt_mul_of_pos_left less hn]
  obtain ⟨t, low, high, few⟩ := level
  refine ⟨above g t, ?_, few, ?_⟩
  · have sub : above g t ⊆ above g (a / 2) :=
      fun _ hx => mem_above.mpr (low.trans_lt (mem_above.mp hx))
    exact (Nat.cast_le.mpr (card_le_card sub)).trans size
  · intro y hy
    have small_y : g y ≤ t := le_of_not_gt fun big => hy (mem_above.mpr big)
    exact (le_add_of_nonneg_left (pos y)).trans (small_y.trans high.le)

end TotalColoring.StoppedWalk.Kernel
