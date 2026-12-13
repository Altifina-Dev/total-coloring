import TotalColoring.DivideScheme
import TotalColoring.DivideQuota
import TotalColoring.DivideGraph
import TotalColoring.DivideContact

/-! The two test families at a palette division. The index of a
contact test includes the current palette cell. Thus the sign can be
chosen once for all cells, including signs shared by two slots. -/

namespace TotalColoring.Divide

open Finset
open scoped Classical
noncomputable section

private theorem card_sum_filters {X Y : Type} [Fintype X] [Fintype Y]
    (P : X ⊕ Y → Prop) [DecidablePred P] :
    ((univ.filter P).card : ℝ) =
    ((univ.filter fun x => P (.inl x)).card : ℝ) +
    ((univ.filter fun y => P (.inr y)).card : ℝ) := by
  simp only [← sum_boole, Fintype.sum_sum_type]

private theorem incidence_budget {s : ℝ} (hs : 85 ≤ s) (j : ℕ) :
    s ^ 4 + 85 * s ^ 3 + 4 * (2 : ℝ) ^ (2 * j) ≤ 100 * s ^ 4 * 2 ^ (4 * j) := by
  have one : 1 ≤ s ^ 4 := one_le_pow₀ (by linarith)
  have up : 1 ≤ (2 : ℝ) ^ (4 * j) := one_le_pow₀ (by norm_num)
  have top : (2 : ℝ) ^ (2 * j) ≤ (2 : ℝ) ^ (4 * j) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith only [quota_le hs, top, mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ s ^ 4),
    mul_le_mul_of_nonneg_right one (by positivity : 0 ≤ (2 : ℝ) ^ (4 * j)), up]

variable {X I C : Type} (J : SimpleGraph X) [DecidableRel J.Adj]
    [DecidableEq C] (a : I → X → ℝ)

def mix (e : X → C) : X ⊕ I × C → X → ℝ :=
  Sum.elim (neighborTest J e) (paletteTest a e)

theorem palette_restrict (nn : ∀ i x, 0 ≤ a i x) (e e' : X → C) (tag : X → Bool)
    (split : Refines e e' tag) (i : I) (c : C) :
    ∃ d b, ∀ x, paletteTest a e' (i, c) x ≤
      if tag x = b then paletteTest a e (i, d) x else 0 := by
  by_cases hit : ∃ y, e' y = c
  · obtain ⟨y, rfl⟩ := hit
    refine ⟨e y, tag y, fun x => ?_⟩
    by_cases h : e' x = e' y
    · obtain ⟨old, same⟩ := split x y h
      simp only [paletteTest, h, old, same, ite_true, le_refl]
    · simp only [paletteTest, ite_eq_right h]
      split_ifs <;> first | exact nn i x | exact le_rfl
  · refine ⟨c, false, fun x => ?_⟩
    simp only [paletteTest, ite_eq_right (show e' x ≠ c from fun eq => hit ⟨x, eq⟩)]
    split_ifs <;> first | exact nn i x | exact le_rfl

variable [Fintype X] [Fintype I] [Fintype C]

theorem mix_family {A : ℝ} (hA : 1 ≤ A) (nn : ∀ i x, 0 ≤ a i x)
    (rows : ∀ x, ∑ i, a i x ≤ A) (cap : ∀ i x, a i x ≤ 1 / A) :
    Family (mix (C := C) J a) := by
  have pos : 0 < A := zero_lt_one.trans_le hA
  constructor
  · rintro e (x | ⟨i,c⟩) y
    · exact neighborTest_bounds J e x y
    · change 0 ≤ paletteTest a e (i,c) y ∧ paletteTest a e (i,c) y ≤ 1
      unfold paletteTest
      split
      · exact ⟨nn i y, (cap i y).trans ((div_le_iff₀ pos).mpr (by simpa using hA))⟩
      · simp
  · intro e s hs fits x j
    rw [card_sum_filters]
    have bound : ∑ y, neighborTest J e x y ≤ s ^ 4 + 85 * s ^ 3 := fits (.inl x)
    rw [neighborTest_total] at bound
    exact (add_le_add ((neighborTest_inc J e x j).trans bound)
      (palette_incidence a e pos nn rows cap x j)).trans (incidence_budget hs j)
  · rintro e e' tag split (x | ⟨i,c⟩)
    · exact ⟨.inl x, tag x, neighborTest_le J e e' tag split x⟩
    · obtain ⟨d, b, sub⟩ := palette_restrict a nn e e' tag split i c
      exact ⟨.inr (i,d), b, sub⟩

end
end TotalColoring.Divide
