import TotalColoring.StagesIterate

/-! All early stages on the even regular starting graph. The
original graph for the tests may omit the artificial edges added
in the odd-degree reduction. -/

namespace TotalColoring.Stages

open Finset Split Round Restore
open scoped Classical

theorem early (p : ℕ) (β γ L : ℝ) (three : 3 ≤ p) (bp : 0 < β) (le : β ≤ 1)
    (gp : 0 < γ) (lp : 0 < L) :
    ∃ B : ℕ, ∀ d ≥ B, ∀ {V K : Type} [Fintype V] [DecidableEq V] [Fintype K]
      (G D F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel D.Adj] [DecidableRel F.Adj]
      {A : Finset (Finset V)} {Y Z U : K → Finset V} {X : V → Finset V} {N t r : ℕ},
      Layout D A Y Z U X d p N γ → d ≤ N → (N : ℝ) ≤ L*d →
      G.IsRegularOfDegree t → Even t → t ≤ d → r ≤ t → γ*d/2 ≤ ((t-r : ℕ) : ℝ) →
      Gap G t N (β/2) → G ≤ F → (∀ x, F.degree x ≤ d+1) → (∀ x, excess G D x ≤ 1) →
      ∃ (n : ℕ) (J : Fin r → SimpleGraph V) (a : V → ℕ),
        0 < n ∧ (n : ℝ) ≤ 3 * (Real.log d)^6 ∧ Output G F A Y Z U X J a d N n γ := by
  obtain ⟨B, ready⟩ := schedule p β γ L three bp le gp lp
  refine ⟨B, ?_⟩
  intro d hd V K _ _ _ G D F _ _ _ A Y Z U X N t r lay dn cap reg even td rt stop gap sub low spent
  obtain ⟨j, sch⟩ := ready d hd
  have init : State G D F d N j 0 t r β γ := by
    refine ⟨by simpa using rt.trans td, rt, stop, td, even, reg, ?_, sub, ?_, ?_⟩
    · simpa only [margin, Nat.cast_zero, zero_mul, sub_zero] using gap
    · intro x
      simp only [cost, Nat.cast_zero, zero_mul, add_zero]
      exact_mod_cast low x
    · intro x
      simp only [cost, Nat.cast_zero, zero_mul, add_zero]
      exact_mod_cast spent x
  obtain ⟨n, J, a, hn, lim, out⟩ := iterate sch dn cap r G D F lay init
  refine ⟨n, J, a, hn, ?_, out⟩
  have count := sch.count (n-1) (lim.trans (rt.trans td))
  rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel] at count
  exact count

end TotalColoring.Stages
