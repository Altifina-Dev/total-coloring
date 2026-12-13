import TotalColoring.RoundStart
import TotalColoring.RoundScale

/-! A single threshold for the preparation of every stage, independent
of both the vertex set and the number of copies already made. -/

namespace TotalColoring.Round

open Finset Split

theorem start (β γ L : ℝ) (bp : 0 < β) (le : β ≤ 1) (gp : 0 < γ) (lp : 0 < L) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ j t N : ℕ, ((2 ^ j : ℕ) : ℝ) * (Real.log d) ^ 6 ≤ d →
      γ * d / 2 ≤ t → t ≤ d → Even t → 0 < N → (N : ℝ) ≤ L * d →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree t → Gap G t N (β / 4) → Start G j t N β := by
  obtain ⟨D, split⟩ := division Unit L lp
  obtain ⟨E, ready⟩ := scale β γ bp gp
  refine ⟨max D E, ?_⟩
  intro d hd j t N low high td even np cap V _ _ G _ reg gap
  obtain ⟨dd, de⟩ := max_le_iff.mp hd
  exact prepare G reg even td np cap gap bp.le le (split d dd)
    (fun k sm => ready d de _ _ k low high sm)

end TotalColoring.Round
