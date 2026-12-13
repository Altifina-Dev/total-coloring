import TotalColoring.ContactEstimate

/-!
# Means of the two vacancy factors

The first vacancy indicator is normalized by its own probability. A
private leaf makes the second factor identically one. At a real second
vertex the excess over one is the covariance divided by the product of
the two vacancy probabilities.
-/

namespace TotalColoring.Selection.VacancyData

open Finset
open scoped Classical
noncomputable section

variable {P Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z] [Fintype C]
    [DecidableEq C] {R : ℕ} (W : VacancyData P Z C R) {B : BitTable P R}
    (j : Fin R) (c : C)

theorem estimate_leaf (hB : W.process.recipe.calibrated B) (x y : Z) (hy : y ∉ W.real) :
    B.source.law.avg (fun z => W.firstFactor B j x z * W.secondFactor B j c y z) = 1 := by
  have bound := W.vertex_bound hB j.isLt.le x
  have pos : 0 < W.vertex B j.val x :=
    lt_of_lt_of_le (div_pos W.epsilon_pos (by norm_num)) (bound.1.trans bound.2)
  calc
    _ = W.vertex B j.val x / W.vertex B j.val x := by
      unfold Law.avg
      conv_rhs => lhs; unfold vertex Law.prob
      rw [sum_div_const]
      apply sum_congr rfl
      intro z _
      by_cases h : W.schedule.vacant j.val (W.graph.incident x) z <;>
        simp [firstFactor, secondFactor, h, hy, div_eq_mul_inv]
    _ = 1 := div_self pos.ne'

theorem estimate_real (B : BitTable P R) (x y : Z) (hy : y ∈ W.real) :
    B.source.law.avg (fun z => W.firstFactor B j x z * W.secondFactor B j c y z) =
      B.source.law.prob (fun z => W.schedule.vacant j.val (W.graph.incident x) z ∧
        W.schedule.vacant j.val (W.graph.observed y c) z) /
        (W.vertex B j.val x * W.combined B j.val y c) := by
  unfold Law.avg Law.prob
  rw [sum_div_const]
  apply sum_congr rfl
  intro z _
  by_cases hx : W.schedule.vacant j.val (W.graph.incident x) z <;>
    by_cases hz : W.schedule.vacant j.val (W.graph.observed y c) z <;>
    simp [firstFactor, secondFactor, hy, hx, hz, div_eq_mul_inv]
  exact Or.inl (mul_comm _ _)

private theorem weighted_ratio {a b e g f t : ℝ} (m : ℝ) (he : 0 < e) (hg : 0 < g)
    (ha : e / 8 ≤ a) (hb : e * g / 32 ≤ b) (hf : 0 ≤ f) (ht : f ≤ t) :
    f * (m / (a * b)) ≤ f + t * (256 / (e ^ 2 * g)) * |m - a * b| := by
  have ha' : 0 ≤ a := (by positivity : 0 ≤ e / 8).trans ha
  have den : e ^ 2 * g / 256 ≤ a * b := by
    linarith only [mul_le_mul ha hb (by positivity) ha']
  have pos : 0 < a * b := lt_of_lt_of_le (by positivity) den
  have inv : 1 / (a * b) ≤ 256 / (e ^ 2 * g) := by
    refine (one_div_le_one_div_of_le (by positivity) den).trans_eq ?_
    field_simp
  have coeff := mul_le_mul ht inv (by positivity) (hf.trans ht)
  calc
    _ = f + f * (1 / (a * b)) * (m - a * b) := by
      generalize a * b = r at pos ⊢
      field_simp
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_abs_self _)
      (mul_nonneg hf (by positivity)) |>.trans (mul_le_mul_of_nonneg_right coeff (abs_nonneg _)))

theorem estimate_factor (hB : W.process.recipe.calibrated B)
    (x y : Z) (hy : y ∈ W.real) {f t : ℝ} (hf : 0 ≤ f) (ht : f ≤ t) :
    f * B.source.law.avg (fun z => W.firstFactor B j x z * W.secondFactor B j c y z) ≤
      f + t * (256 / (W.epsilon ^ 2 * W.gamma)) *
        |B.source.law.prob (fun z => W.schedule.vacant j.val (W.graph.incident x) z ∧
          W.schedule.vacant j.val (W.graph.observed y c) z) -
          W.vertex B j.val x * W.combined B j.val y c| := by
  rw [W.estimate_real j c B x y hy]
  have v := W.vertex_bound hB j.isLt.le x
  have r := (W.bounds hB j.isLt.le y hy c).joint
  exact weighted_ratio _ W.epsilon_pos W.gamma_pos (v.1.trans v.2) (r.1.trans r.2) hf ht

end
end TotalColoring.Selection.VacancyData
