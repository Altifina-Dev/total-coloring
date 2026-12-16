import MultiPick.Result

/-! Discrepancy on a bipartite core after both switches.
The sign convention uses free vertices on each shore. -/

namespace MultiTotal.Shortcut

open Walk Finset
open scoped Classical
noncomputable section

variable {C : Type} [Fintype C]

theorem signed_sum {f g : C → ℝ} {a b : ℝ} (initial : |∑ c, f c| ≤ a)
    (change : (∑ c, |g c - f c|) ≤ b) :
    |∑ c, g c| ≤ a + b := by
  have eq : ∑ c, g c = (∑ c, f c) + ∑ c, (g c - f c) := by
    rw [sum_sub_distrib]
    ring
  rw [eq]
  exact (abs_add_le _ _).trans (add_le_add initial ((abs_sum_le_sum_abs _ _).trans change))

theorem signed_total {f g : C → ℝ} {a b : ℝ} (initial : (∑ c, |f c|) ≤ a)
    (change : (∑ c, |g c - f c|) ≤ b) :
    (∑ c, |g c|) ≤ a + b := by
  refine le_trans ?_ (add_le_add initial change)
  rw [← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  linarith only [abs_sub_abs_le_abs_sub (g c) (f c)]

theorem signed_bounds {f g h : C → ℝ} {a b κ δ w z t : ℝ}
    (initial : ∀ c, |f c| ≤ 2) (total : (∑ c, |f c|) ≤ a)
    (balance : |∑ c, f c| ≤ b)
    (one : ∀ c, |g c - f c| ≤ (10+2*z)*t)
    (ones : (∑ c, |g c - f c|) ≤ κ*w)
    (two : ∀ c, |h c - g c| ≤ t) (twos : (∑ c, |h c - g c|) < 4*δ*w)
    (size : 1 ≤ t) :
    (∑ c, |h c|) ≤ a+(κ+4*δ)*w ∧
    |∑ c, h c| ≤ b+(κ+4*δ)*w ∧
    ∀ c, |h c| ≤ (13+2*z)*t := by
  have change : (∑ c, |h c - f c|) ≤ (κ+4*δ)*w := by
    rw [add_mul]
    refine le_trans ?_ (add_le_add ones twos.le)
    rw [← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    rw [show h c - f c = (g c - f c) + (h c - g c) by ring]
    exact abs_add_le _ _
  refine ⟨signed_total total change,signed_sum balance change,?_⟩
  intro c
  linarith only [initial c, one c, two c, size, abs_sub_abs_le_abs_sub (g c) (f c),
    abs_sub_abs_le_abs_sub (h c) (g c)]

end
end MultiTotal.Shortcut
