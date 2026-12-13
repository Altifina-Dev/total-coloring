import TotalColoring.SplitRemainder
import TotalColoring.SplitControl

/-! Assemble the balanced choice on the incidence graph. The error
from the short blocks and from the sparse remainder is at most
s^3 per vertex each, where s is the fourth root of the degree. -/

namespace TotalColoring.Split

open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {A : Finset (V × V)} {d k N n : ℕ} {s : ℝ} (G : SimpleGraph V) [DecidableRel G.Adj]

theorem balanced_choice (h : Orients G A) (deg : ∀ x, G.degree x ≤ k) (le : k ≤ d)
    (hd : 4 ≤ d) (one : 1 ≤ s) (scale : s ^ 4 = k)
    (labels : 2 * (Fintype.card I : ℝ) ≤ s ^ 3) (pos : 0 < n) (tiny : 4 * n ≤ d)
    (size : 2 * Fintype.card I * N < 2 ^ n)
    (rate : 10 * Real.log d + 2 ≤ s ^ 2 / (2 * (4 * n : ℝ)))
    (l r : V × V → Bool × V × I) (apart : ∀ e f, l e ≠ r f)
    (ends : ∀ e, (l e).2.1 = e.1 ∧ (r e).2.1 = e.2)
    (even : EvenSet (incidence l r) A) :
    ∃ U, Half (incidence l r) A U ∧ ∀ S : Finset V, S.card ≤ N →
      |deviation A U (within S)| ≤ 2 * s ^ 3 * S.card := by
  obtain ⟨D⟩ := decompose l r apart A even (4 * n)
  obtain ⟨f, good⟩ := D.control (N := N) G h deg le hd one scale (by omega) tiny
    (by push_cast; exact rate)
  obtain ⟨U, half, close⟩ := D.choose f
  refine ⟨U, half, dev_all G h half.1 ?_⟩
  intro S hit card conn
  have main := good S (mem_filter.mpr ⟨mem_univ _, hit, card, conn⟩)
  have few := residual l r apart ends D.rest D.sparse le_rfl S
    ((Nat.mul_le_mul_left _ card).trans_lt size)
  have tail := (close (within S)).trans (few.trans
    (mul_le_mul_of_nonneg_right labels (Nat.cast_nonneg _)))
  exact (abs_le.mpr ⟨by linarith only [(abs_le.mp main).1, (abs_le.mp tail).1],
    by linarith only [(abs_le.mp main).2, (abs_le.mp tail).2]⟩)

end
end TotalColoring.Split
