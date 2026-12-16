import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The representative counts of Section 11. The smaller side
already has room to avoid every full class and every class used
by an earlier neighbor. -/

namespace MultiTotal.Group
noncomputable section

def count (b p s : ℕ) : ℕ :=
  ⌈1000*(1 + (b:ℝ)/p + Real.sqrt (2*(b:ℝ)))⌉₊ + 1001*s

theorem count_floor (b p s : ℕ) :
    1000*(1 + (b:ℝ)/p + Real.sqrt (2*(b:ℝ))) + 1001*s ≤ (count b p s : ℝ) := by
  rw [count,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact add_le_add (Nat.le_ceil _) le_rfl

theorem count_lower (b p s : ℕ) : 1000 + s ≤ count b p s := by
  have low : 1000 + (s:ℝ) ≤ (count b p s : ℝ) := by
    linarith only [count_floor b p s, Real.sqrt_nonneg (2*(b:ℝ)),
      show 0 ≤ (b:ℝ)/p by positivity, Nat.cast_nonneg (α := ℝ) s]
  exact_mod_cast low

theorem count_room (b p s : ℕ) :
    200*(b:ℝ)/p + Real.sqrt (2*(b:ℝ)) < ((count b p s - s : ℕ) : ℝ) := by
  have low : s ≤ count b p s := (Nat.le_add_left _ _).trans (count_lower b p s)
  rw [Nat.cast_sub low,mul_div_assoc]
  linarith only [count_floor b p s, Real.sqrt_nonneg (2*(b:ℝ)),
    show 0 ≤ (b:ℝ)/p by positivity, Nat.cast_nonneg (α := ℝ) s]

theorem count_room_of_le {b p s k : ℕ} (le : count b p s - s ≤ k) :
    200*(b:ℝ)/p + Real.sqrt (2*(b:ℝ)) < (k:ℝ) :=
  (count_room b p s).trans_le (Nat.cast_le.mpr le)

def leftCount (b p : ℕ) (s : ℤ) : ℕ :=
  if 0 ≤ s then count b p s.natAbs else count b p s.natAbs - s.natAbs

def rightCount (b p : ℕ) (s : ℤ) : ℕ :=
  if 0 ≤ s then count b p s.natAbs - s.natAbs else count b p s.natAbs

theorem side_counts (b p : ℕ) (s : ℤ) :
    (leftCount b p s : ℤ) - rightCount b p s = s ∧
    max (leftCount b p s) (rightCount b p s) = count b p s.natAbs ∧
    min (leftCount b p s) (rightCount b p s) = count b p s.natAbs - s.natAbs := by
  have low := count_lower b p s.natAbs
  unfold leftCount rightCount
  split <;> omega

theorem side_room (b p : ℕ) (s : ℤ) :
    200*(b:ℝ)/p + Real.sqrt (2*(b:ℝ)) < (leftCount b p s : ℝ) ∧
    200*(b:ℝ)/p + Real.sqrt (2*(b:ℝ)) < (rightCount b p s : ℝ) := by
  have eq := (side_counts b p s).2.2
  exact ⟨count_room_of_le (s := s.natAbs) (eq.symm.le.trans (min_le_left _ _)),
    count_room_of_le (s := s.natAbs) (eq.symm.le.trans (min_le_right _ _))⟩

end
end MultiTotal.Group
