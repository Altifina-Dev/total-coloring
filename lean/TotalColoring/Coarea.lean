import TotalColoring.Energy

/-! A finite coarea argument. Moving a threshold up to the next value
of g charges the cut at the lower threshold for the entire interval.
Summing the charges gives the required level without integration. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V]

noncomputable def cut (A : Matrix V V ℝ) (U : Finset V) : ℝ := by
  classical
  exact ∑ x ∈ U, ∑ y ∈ Uᶜ, A x y

noncomputable def above (g : V → ℝ) (a : ℝ) : Finset V := univ.filter fun x => a < g x

@[simp] theorem mem_above {g : V → ℝ} {a : ℝ} {x : V} :
    x ∈ above g a ↔ a < g x := by simp [above]

noncomputable def variation (A : Matrix V V ℝ) (g : V → ℝ) (a : ℝ) : ℝ :=
  ∑ x, ∑ y, A x y * max (g x - max (g y) a) 0

namespace Kernel

variable {A : Matrix V V ℝ} (h : Kernel A)

include h

theorem variation_nonneg (g : V → ℝ) (a : ℝ) : 0 ≤ variation A g a :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (h.nn x y) (le_max_right _ _)

theorem charge (g : V → ℝ) {a u : ℝ} (le : a ≤ u) (gap : ∀ x, a < g x → u ≤ g x) :
    (u - a) * cut A (above g a) ≤ variation A g a - variation A g u := by
  classical
  let cost (x y : V) (t : ℝ) := A x y * max (g x - max (g y) t) 0
  have mono (x y : V) : 0 ≤ cost x y a - cost x y u :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_sub_left (max_le_max le_rfl le) _) le_rfl) (h.nn x y))
  unfold cut variation
  rw [← sum_sub_distrib, mul_sum]
  simp only [← sum_sub_distrib, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (above g a))
    (fun x _ _ => sum_nonneg fun y _ => mono x y))
  apply sum_le_sum
  intro x hx
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (above g a)ᶜ)
    (fun y _ _ => mono x y))
  apply sum_le_sum
  intro y hy
  have lo : g y ≤ a := le_of_not_gt (fun z => mem_compl.mp hy (mem_above.mpr z))
  have hi := gap x (mem_above.mp hx)
  rw [max_eq_right lo, max_eq_right (lo.trans le), max_eq_left (sub_nonneg.mpr (le.trans hi)),
    max_eq_left (sub_nonneg.mpr hi)]
  exact le_of_eq (by ring)

/-- If every intermediate cut has weight at least c then the above-threshold
variation at the bottom of the interval is at least its length times c. -/
theorem coarea (g : V → ℝ) {a b c : ℝ} (le : a ≤ b)
    (cuts : ∀ t, a ≤ t → t < b → c ≤ cut A (above g t)) :
    (b - a) * c ≤ variation A g a := by
  classical
  suffices ∀ n : ℕ, (above g a).card ≤ n → (b - a) * c ≤ variation A g a from
    this _ le_rfl
  intro n
  induction n generalizing a with
  | zero =>
    intro bound
    have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero bound)
    rcases le.eq_or_lt with rfl | lt
    · simpa using h.variation_nonneg g a
    have small := cuts a le_rfl lt
    simp [empty, cut] at small
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr le) small).trans
      (h.variation_nonneg g a)
  | succ n ih =>
    intro bound
    rcases le.eq_or_lt with rfl | lt
    · simpa using h.variation_nonneg g a
    by_cases gap : ∀ x, a < g x → b ≤ g x
    · have step := h.charge g le gap
      have mul := mul_le_mul_of_nonneg_left (cuts a le_rfl lt) (sub_nonneg.mpr le)
      linarith only [mul, step, h.variation_nonneg g b]
    push Not at gap
    obtain ⟨x, hx, small⟩ := gap
    obtain ⟨z, hz, least⟩ := exists_min_image (above g a) g ⟨x, mem_above.mpr hx⟩
    have az := mem_above.mp hz
    have zb := (least x (mem_above.mpr hx)).trans small.le
    have fewer : (above g (g z)).card < (above g a).card := by
      apply card_lt_card
      exact ⟨fun _ hq => mem_above.mpr (az.trans (mem_above.mp hq)),
        fun back => (lt_irrefl (g z)) (mem_above.mp (back hz))⟩
    have tail := ih zb (fun t l r => cuts t (az.le.trans l) r) (by omega)
    have step := h.charge g az.le (fun y hy => least y (mem_above.mpr hy))
    have mul := mul_le_mul_of_nonneg_left (cuts a le_rfl lt) (sub_nonneg.mpr az.le)
    linarith only [mul, step, tail]

end Kernel

end TotalColoring.StoppedWalk
