import TotalColoring.RoundGap

/-! A starting graph can have one artificial incidence at every
vertex. The common density estimate for a factor uses its actual
degree after trimming. -/

namespace TotalColoring.Reserve

open Finset Split

variable {V : Type} {d N j k h : ℕ} {β σ : ℝ}

def Initial (G : SimpleGraph V) [DecidableRel G.Adj] (d N : ℕ) (β : ℝ) :=
  ∀ S : Finset V, S.card ≤ N →
    2 * edges G S ≤ ((1 - β) * d + 1) * S.card

theorem gap {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (start : Initial G d N β) (bp : 0 < β) (le : β ≤ 1) (sn : 0 ≤ σ) (sl : σ ≤ 1)
    (kh : k ≤ h) (low : σ * d ≤ (h : ℝ) + 2 * ((2^j:ℕ):ℝ) + 1)
    (bound : 44 * err d + 2 * ((2^j:ℕ):ℝ) + 2 ≤ β / 2 * k)
    (approx : ∀ S : Finset V, S.card ≤ N →
      |edges H S - σ * edges G S| ≤ 22 * err d * S.card) :
    Gap H h N (β/2) := by
  have loss : σ * ((1-β)*d + 1) + 44 * err d ≤ (1-β/2)*h := by
    have budget := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr kh) bp.le
    have cost := mul_le_mul_of_nonneg_right low (sub_nonneg.mpr le)
    have extra := mul_nonneg bp.le (show 0 ≤ 2 * ((2^j:ℕ):ℝ) + 1 by positivity)
    linarith only [budget, cost, extra, bound, sl]
  intro S hs
  have old := mul_le_mul_of_nonneg_left (start S hs) sn
  have upper := (abs_le.mp (approx S hs)).2
  linarith only [old, upper, mul_le_mul_of_nonneg_right loss (Nat.cast_nonneg (α := ℝ) S.card)]

end TotalColoring.Reserve
