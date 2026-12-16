import MultiOdd.Division
import MultiGroup.Slack
import MultiGroup.Bins

/-! The uniform layer pays for a split of the representatives.
When just one representative is excluded, the distributed slack
remaining inside the set is also large. -/

namespace MultiTotal.Odd

open MultiTotal.Group
noncomputable section

variable {p b k j e z τ : ℕ} {θ : ℝ}

theorem Division.single_layer (h : Division k j e) (big : 1000 ≤ k)
    (size : 100*k ≤ p) (one : j = 1) :
    0.88*(p:ℝ) ≤ ((e * layer p k : ℕ) : ℝ) := by
  have low := h.one one
  have le : 88*p ≤ 100*(e * layer p k) := by
    refine (layer_bounds (t := min e k) big size (by omega) (min_le_right _ _)).1.trans ?_
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (min_le_left _ _))
  have real : 88*(p:ℝ) ≤ 100*((e * layer p k : ℕ) : ℝ) := by exact_mod_cast le
  linarith only [real]

theorem Division.many_layer (h : Division k j e) (big : 1000 ≤ k)
    (size : 100*k ≤ p) (two : 2 ≤ j) :
    1.7*(p:ℝ) < ((e * layer p k : ℕ) : ℝ) := by
  have cost := (layer_bounds (t := k) big size (by omega) le_rfl).1
  have pay := Nat.mul_le_mul_right (layer p k) (h.many two)
  rw [Nat.mul_assoc,Nat.mul_assoc] at pay
  have real : 17*(p:ℝ) < 10*((e * layer p k : ℕ) : ℝ) := by
    exact_mod_cast (show 17*p < 10*(e * layer p k) by omega)
  linarith only [real]

theorem erased_slack {C : Type} [Fintype C] {f : C → ℕ} {t : ℕ}
    (h : Slack p b θ z τ) (small : θ ≤ 1/100)
    (bin : Bins t f) (total : t ≤ τ) (big : 1000 ≤ Fintype.card C)
    (size : 100*Fintype.card C ≤ p) (x : C) :
    0.45*(p:ℝ) < (τ:ℝ) - f x := by
  have half := h.half
  have less := h.less
  have pay : 500*(f x : ℝ) ≤ p := by
    exact_mod_cast bin.size big size (show t ≤ p by omega) x
  have many : (100000:ℝ) ≤ p := by exact_mod_cast (show 100000 ≤ p by omega)
  linarith only [pay,many,h.low,
    mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) p)]

end
end MultiTotal.Odd
