import TotalColoring.FlowLateNumbers
import TotalColoring.TightAssembly

/-! Make the list allowances small enough for placement as well as
for the prescribed-palette theorem. All choices precede extraction. -/

namespace TotalColoring

open Host Tight

structure PlacementAllowances (a : CoreAllowances) : Prop where
  cap : a.μ ≤ 1 / 10000
  thin : a.μ * ((pairCap:ℝ)+6) ≤ 1/100
  sparse : 10^6 * a.μ * (↑(pairCap+6 : ℕ) : ℝ) ≤ 1
  large : ∀ j, a.η j ≤ 1/100

theorem placement_allowances : ∃ a : CoreAllowances, PlacementAllowances a := by
  obtain ⟨a⟩ := CoreAllowances.exists_allowances
  let m := pairCap + 6
  have pos : 0 < (m:ℝ) := Nat.cast_pos.mpr (by unfold m; omega)
  let μ := min a.μ (min (1/10000) (1/(10^6*m)))
  have mp : 0 < μ := by
    have := a.positive
    unfold μ
    positivity
  have le : μ ≤ a.μ := min_le_left _ _
  have small : μ ≤ 1/10000 := (min_le_right _ _).trans (min_le_left _ _)
  have tiny : μ ≤ 1/(10^6*m) := (min_le_right _ _).trans (min_le_right _ _)
  have pay : 10^6 * μ * m ≤ 1 := by linarith only [(le_div_iff₀ (by positivity)).mp tiny]
  let b : CoreAllowances :=
    { μ := μ
      η := fun j => min (a.η j) (1/100)
      positive := mp
      small := le.trans a.small
      tight := (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 2)).trans a.tight
      pos := fun j => lt_min (a.pos j) (by norm_num)
      large := fun t => (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (by norm_num : (0:ℝ) ≤ 3)).trans (a.large t) }
  refine ⟨b,small,?_,pay,fun _ => min_le_right _ _⟩
  change μ * _ ≤ _
  have eq : (m:ℝ) = pairCap + 6 := by simp [m]
  rw [← eq]
  linarith only [pay]

variable {a : CoreAllowances} (h : PlacementAllowances a)

include h in
theorem PlacementAllowances.threshold :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℝ, 0 < w → w ≤ c →
      160*w ≤ a.μ ∧ ∃ D : ℕ, ∀ d ≥ D, PlacementScale d (pairCap+6) a.μ (a.μ/4) w := by
  let m := pairCap + 6
  have pos : 0 < (m:ℝ) := Nat.cast_pos.mpr (by unfold m; omega)
  have ap := a.positive
  refine ⟨min (a.μ/160) ((a.μ/4)^2 / (10^10 * (m:ℝ)^2)), by positivity, ?_⟩
  intro w wp wc
  obtain ⟨step,tiny⟩ := le_min_iff.mp wc
  obtain ⟨D,hd⟩ := exists_nat_ge (64 / (a.μ/4))
  refine ⟨by linarith only [step],D,?_⟩
  intro d high
  refine ⟨Nat.cast_pos.mp pos,by positivity,by linarith only [h.cap],?_,wp.le,?_,h.sparse⟩
  · rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (hd.trans (Nat.cast_le.mpr high))
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp tiny

end TotalColoring
