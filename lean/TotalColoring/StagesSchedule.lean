import TotalColoring.StagesData
import TotalColoring.RoundAll

/-! All numerical choices can be made before the first graph is
given. The degree and gap budgets use the number of stages already
completed, with one extra incidence for the odd-degree reduction. -/

namespace TotalColoring.Stages

open Finset Split Round Restore
open scoped Classical
noncomputable section

def margin (d l : ℕ) (β : ℝ) := β / 2 - l * dropGap β d
def cost (d l : ℕ) := 1 + l * (5 * err d)

structure Schedule (d p j : ℕ) (β γ L : ℝ) : Prop where
  dp : 0 < d
  gp : 0 < γ
  width : ((2 ^ j : ℕ) : ℝ) * (Real.log d) ^ 6 ≤ d
  even : Even (2 ^ j : ℕ)
  count : ∀ l : ℕ, l * 2 ^ j ≤ d → (l : ℝ) + 1 ≤ 3 * (Real.log d) ^ 6
  space : ∀ l : ℕ, l * 2 ^ j ≤ d → cost d l ≤ Restore.allowance d ∧ cost d l ≤ d
  room : ∀ l : ℕ, l * 2 ^ j ≤ d →
    0 ≤ margin d l β ∧ β / 4 ≤ margin d l β ∧ margin d l β ≤ 1
  restore : Restore.Ready d p β γ L
  pick : ∀ t N r : ℕ, γ * d / 2 ≤ t → t ≤ d → Even t → 0 < N → (N : ℝ) ≤ L * d →
    r ≤ 2 ^ j → ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset (Finset V)),
    G.IsRegularOfDegree t → Gap G t N (β / 4) →
    (∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p) → (∀ x, {x} ∈ T) →
    (∀ S ∈ T, S.card ≤ 1001 * N) →
    ∃ J : Fin r → SimpleGraph V, Picked G T d N j t r L J

theorem schedule (p : ℕ) (β γ L : ℝ) (three : 3 ≤ p) (bp : 0 < β) (le : β ≤ 1)
    (gp : 0 < γ) (lp : 0 < L) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ j, Schedule d p j β γ L := by
  obtain ⟨B, stages⟩ := Round.stage p β γ L bp le gp lp
  obtain ⟨C, fill⟩ := Restore.restore p β γ L three bp gp lp
  obtain ⟨E, scales⟩ := Restore.scale_powers 2 le_rfl
  refine ⟨max B (max C E), ?_⟩
  intro d hd
  obtain ⟨db, ce⟩ := max_le_iff.mp hd
  obtain ⟨dc, de⟩ := max_le_iff.mp ce
  obtain ⟨dp, one, logs, _, high, total⟩ := scales d de
  obtain ⟨j, _, width, before, pick⟩ := stages d db
  have count (l : ℕ) (limit : l * 2 ^ j ≤ d) : (l : ℝ) + 1 ≤ 3 * (Real.log d)^6 := by
    have low : (l : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤ d := by exact_mod_cast limit
    have lt : (l : ℝ) < 2 * (Real.log d)^6 := by
      apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ ((2 ^ j : ℕ) : ℝ))
      linarith only [low, before]
    linarith only [lt, logs]
  refine ⟨j, by exact_mod_cast dp, gp, width, ?_, count, ?_, ?_, fill d dc, pick⟩
  · cases j with
    | zero =>
      rw [pow_zero, Nat.cast_one] at before
      have low := mul_le_mul_of_nonneg_left one
        (show 0 ≤ 3 * (Real.log d) ^ 6 + 1 by positivity)
      linarith only [low, before, logs, high, total]
    | succ k =>
      rw [pow_succ, Nat.mul_two]
      exact ⟨_, rfl⟩
  · intro l hl
    have low := mul_le_mul_of_nonneg_right (count l hl) (show 0 ≤ err d by linarith only [one])
    have lim : cost d l ≤ Restore.allowance d := by
      unfold cost Restore.allowance
      linarith only [low, one, total, mul_nonneg (Nat.cast_nonneg (α := ℝ) l)
        (show 0 ≤ err d by linarith only [one])]
    refine ⟨lim, lim.trans ?_⟩
    unfold Restore.allowance
    linarith only [high, dp]
  · intro l hl
    have pos : 0 < 12 * (Real.log d) ^ 6 := by linarith only [logs]
    have hi : l * dropGap β d ≤ β / 4 := by
      rw [dropGap, ← mul_div_assoc, div_le_iff₀ pos]
      linarith only [bp, mul_le_mul_of_nonneg_right (count l hl) bp.le]
    have lo : 0 ≤ l * dropGap β d := mul_nonneg (by positivity) (div_nonneg bp.le pos.le)
    unfold margin
    exact ⟨by linarith only [bp, hi], by linarith only [hi], by linarith only [le, lo]⟩

end
end TotalColoring.Stages
