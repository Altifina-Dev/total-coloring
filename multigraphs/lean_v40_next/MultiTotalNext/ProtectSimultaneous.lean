import MultiTotalNext.ProtectTail
import MultiTotalNext.Protection

/-! Simultaneous weighted tests on independent, disjoint blocks.
A singleton test has bounded mean and squared-logarithmic error.
Every other test has linear mean and error d raised to three quarters. -/

namespace MultiTotal.Protect

open Finset Real TotalColoring TotalColoring.Selection
open scoped Classical
noncomputable section

def error (d : ℕ) (sing : Prop) : ℝ := if sing then (log d)^2 else Split.err d

theorem simultaneous (p : ℕ) (C : ℝ) (cp : 1 ≤ C) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∀ {I P A : Type} [DecidableEq I] [Fintype P]
      [DecidableEq P] [Fintype A] (D : Source P A) (J : Finset I) (U : I → Finset P)
      (w : I → P → A → ℝ) (sing : I → Prop) (m : I → ℝ),
      (∀ j ∈ J, (U j).card ≤ d^p) →
      (∀ i, (J.filter fun j => i ∈ U j).card ≤ d^p) →
      (∀ j ∈ J, ∀ i ∈ U j, ∀ a, 0 ≤ w j i a ∧ w j i a ≤ 2) →
      (∀ j ∈ J, mean D (w j) (U j) ≤ m j) →
      (∀ j ∈ J, m j ≤ if sing j then 6 else C*d) →
      ∃ f : P → A, 0 < D.law.mass f ∧
        ∀ j ∈ J, ∑ i ∈ U j, w j i (f i) ≤ m j + error d (sing j) := by
  obtain ⟨d₁,one⟩ := singleton_budget (2*p+2)
  obtain ⟨d₂,many⟩ := Restore.tail_budget (2*p+2) (3*C) (by linarith)
  refine ⟨max 4 (max d₁ d₂),?_⟩
  intro d hd I P A _ _ _ _ D J U w sing m size affected wt avg cap
  obtain ⟨big,high⟩ := max_le_iff.mp hd
  obtain ⟨hi,hj⟩ := max_le_iff.mp high
  let E (j : I) (f : P → A) := m j + error d (sing j) < ∑ i ∈ U j, w j i (f i)
  have loc (j : I) : Depends (U j) (E j) := by
    intro f g agree
    have eq : ∑ i ∈ U j, w j i (f i) = ∑ i ∈ U j, w j i (g i) := by
      exact sum_congr rfl fun i h => by rw [agree i h]
    unfold E
    rw [eq]
  have risk (j : I) (h : j ∈ J) : D.law.prob (E j)*(d:ℝ)^(2*p+2) ≤ 1 := by
    have cost := cap j h
    have bound {r : ℝ} (rn : 0 ≤ r) (rl : r ≤ 1) :=
      upper D (w j) (U j) (t := error d (sing j)) rn rl (wt j h) (avg j h)
    by_cases small : sing j
    · rw [ite_eq_left small] at cost
      apply le_trans _ (one d hi)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans (bound (show (0:ℝ) ≤ 1 by norm_num) le_rfl)
      apply exp_le_exp.mpr
      rw [error,ite_eq_left small]
      linarith
    · rw [ite_eq_right small] at cost
      obtain ⟨r,rn,rl,est⟩ := many d hj
      apply le_trans _ est
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans (bound rn rl)
      apply exp_le_exp.mpr
      rw [error,ite_eq_right small]
      nlinarith only [mul_le_mul_of_nonneg_left cost (sq_nonneg r)]
  obtain ⟨f,pos,ok⟩ := Restore.avoid p big D J U E loc size affected risk
  exact ⟨f,pos,fun j h => le_of_not_gt (ok j h)⟩

end
end MultiTotal.Protect
