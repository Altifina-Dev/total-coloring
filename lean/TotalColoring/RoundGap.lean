import TotalColoring.SplitMany
import TotalColoring.SplitTrim

/-! Section 5. A temporary trim loses less than two incidences per
final part on average. The regular parts inherit the small-set gap. -/

namespace TotalColoring.Split

open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq I] {G H F : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel F.Adj]
    {j k N t : ℕ} {β : ℝ} {lab : V → V → I}

def Gap (G : SimpleGraph V) [DecidableRel G.Adj] (t N : ℕ) (b : ℝ) :=
  ∀ S : Finset V, S.card ≤ N → 2 * edges G S ≤ (1 - b) * t * S.card

omit [Fintype V] in
theorem edges_mono (sub : H ≤ G) (S : Finset V) : edges H S ≤ edges G S := by
  apply Nat.cast_le.mpr
  apply card_le_card
  apply SimpleGraph.edgeFinset_subset_edgeFinset.mpr
  exact fun _ _ adj => sub adj

theorem Piece.gap (part : Piece H F lab j k N) (sub : H ≤ G) (old : Gap G t N (β / 4))
    (small : t ≤ 2 ^ j * (k + 2)) (nn : 0 ≤ β) (le : β ≤ 1)
    (budget : 2 + 43 * err k ≤ β / 8 * k) :
    Gap F k N (β / 8) := by
  intro S hs
  have ts : (t : ℝ) ≤ (2 : ℝ) ^ j * (k + 2 : ℝ) := by exact_mod_cast small
  have parent : 2 * edges H S / 2 ^ j ≤ (1 - β / 4) * (k + 2 : ℝ) * S.card := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ 2 * edges G S := by gcongr; exact edges_mono sub S
      _ ≤ _ := old S hs
      _ ≤ (1 - β / 4) * (2 ^ j * (k + 2) : ℝ) * S.card := by
        have : 0 ≤ 1 - β / 4 := by linarith
        gcongr
      _ = _ := by ring
  have cost := mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg (α := ℝ) S.card)
  have change := (abs_le.mp (part.2.2 S hs)).2
  rw [mul_div_assoc] at parent
  linarith only [parent, cost, change, mul_nonneg nn (Nat.cast_nonneg (α := ℝ) S.card)]

end
end TotalColoring.Split
