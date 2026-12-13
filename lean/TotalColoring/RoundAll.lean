import TotalColoring.RoundPick
import TotalColoring.RoundWidth

/-! Section 5, Step 2. Choose the width once, before the graph and
the tests are known. Any compatible regular graph can then supply
a full stage or the required number of colors in a final stage. -/

namespace TotalColoring.Round

open Finset Split

theorem stage (p : ℕ) (β γ L : ℝ) (bp : 0 < β) (le : β ≤ 1) (gp : 0 < γ) (lp : 0 < L) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ j : ℕ, 2 ^ j ≤ d ∧
      ((2 ^ j : ℕ) : ℝ) * (Real.log d) ^ 6 ≤ d ∧
      (d : ℝ) < 2 * ((2 ^ j : ℕ) : ℝ) * (Real.log d) ^ 6 ∧
      ∀ t N r : ℕ, γ * d / 2 ≤ t → t ≤ d → Even t → 0 < N → (N : ℝ) ≤ L * d →
        r ≤ 2 ^ j → ∀ {V : Type} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset (Finset V)),
        G.IsRegularOfDegree t → Gap G t N (β / 4) →
        (∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p) → (∀ x, {x} ∈ T) →
        (∀ S ∈ T, S.card ≤ 1001 * N) →
        ∃ J : Fin r → SimpleGraph V, Picked G T d N j t r L J := by
  obtain ⟨A, wide⟩ := width
  obtain ⟨B, prep⟩ := start β γ L bp le gp lp
  obtain ⟨C, round⟩ := ready p L lp
  obtain ⟨E, high⟩ := exists_nat_ge (3003 * L)
  refine ⟨max (max A B) (max C E), ?_⟩
  intro d hd
  obtain ⟨ab, ce⟩ := max_le_iff.mp hd
  obtain ⟨da, db⟩ := max_le_iff.mp ab
  obtain ⟨dc, de⟩ := max_le_iff.mp ce
  obtain ⟨j, small, low, near⟩ := wide d da
  refine ⟨j, small, low, near, ?_⟩
  intro t N r pos td even np cap partialCount V _ _ G _ T reg gap few singles size
  have setup := prep d db j t N low pos td even np cap G reg gap
  have lim : 3003 * N ≤ d ^ 2 := by
    have budget := mul_le_mul_of_nonneg_right (high.trans (Nat.cast_le.mpr de))
      (Nat.cast_nonneg (α := ℝ) d)
    have z : 3003 * (N : ℝ) ≤ (d : ℝ) ^ 2 := by linarith only [budget, cap]
    exact_mod_cast z
  exact pick setup (round d dc) ⟨few, singles, size, fun S hs => by
    have := size S hs
    omega⟩ np cap small partialCount

end TotalColoring.Round
