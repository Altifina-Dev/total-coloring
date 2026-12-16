import MultiMoments.Compare
import MultiMoments.Variance

/-! Half of the printed constant suffices under the independent
finite laws. We use the spare factor of two for conditioning. -/

namespace MultiTotal.Moments

open Finset TotalColoring.Selection Covariance
open scoped Classical
noncomputable section

variable {Q A H Y : Type} [Fintype Q] [DecidableEq Q] [Fintype A]

theorem finite_moments (D : Source Q A) (S : Schedule Q A) {n : ℕ} {h : (Q → A) → Q → H}
    {y : (Q → A) → Q → Y} {f : (Q → A) → ℝ} {w p : Q → ℝ}
    {rel : Q → Finset Q} {u m r d : ℝ}
    (influence : Influence S.adj S.opened n h)
    (locality : ∀ x x' q, (∀ t ∈ insert q (rel q), h x t = h x' t) → y x q = y x' q)
    (closed : ∀ x x' q, ¬S.opened q (x q) → ¬S.opened q (x' q) → y x q = y x' q)
    (sensitive : Sensitive y f w) (hu : 0 ≤ u ∧ u ≤ 1) (hw : ∀ q, 0 ≤ w q ∧ w q ≤ u)
    (hp : ∀ q, D.openRate S q ≤ p q)
    (roots : ∑ q, p q * w q ≤ m) (hm : 1 ≤ m) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (sym : ∀ q t, t ∈ rel q → q ∈ rel t)
    (outputs : ∀ q, ∑ t ∈ rel q, p t ≤ r)
    (conflicts : ∀ q, ∑ t ∈ S.adj q, p t ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    2 * D.law.avg (fun x => |f x - D.law.avg f| ^ (2 * k)) ≤ phi n m d k * (u * r ^ 2) ^ k := by
  by_cases usual : n ≠ 0 ∨ k ≠ 1
  · have b := path_moments D S influence locality closed sensitive hu hw hp roots
      (zero_le_one.trans hr) (zero_le_one.trans hd) sym outputs conflicts k
    exact (mul_le_mul_of_nonneg_left b (by norm_num : (0 : ℝ) ≤ 2)).trans
      (compare hk usual hu.1 hm hr hd)
  push Not at usual
  obtain ⟨rfl,rfl⟩ := usual
  have b := variance_zero D S influence locality closed sensitive hu hw hp roots hm hr hd
    sym outputs conflicts
  refine (mul_le_mul_of_nonneg_left b (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  norm_num [phi, lambdaK]
  ring

end
end MultiTotal.Moments
