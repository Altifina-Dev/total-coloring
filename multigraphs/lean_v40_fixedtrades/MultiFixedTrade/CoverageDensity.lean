import MultiGrouped.ExtractBounds
import MultiMain.ActualInput
import MultiSurvive.Small
import MultiSide.Plain

/-! Every paired or grouped part comes from the later extraction.
Its small total load is available even when it was never tested.
For both palettes the corresponding mean fits the representative
allowance as soon as the palette has at least γd/2 colors. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N m : ℕ} {α : ℕ → ℝ} {β γ r a η : ℝ} (X : G.Extraction D n N m α r a β γ)
    (L : X.later.Tests)

local notation "P" => X.later.hostParts L X.bound X.positive X.first

theorem coverage_density (scale : 3 * rate N n ≤ η) :
    ∀ i, i ∉ (X.grouping L).K ∨ (P).opposite i ≠ i → Stage.density G P D i ≤ η := by
  rintro (s | i) h
  · exact (h.elim (fun off => off (X.group_first L s)) (fun ne => ne rfl)).elim
  have dp := X.positive
  rw [Stage.density,div_le_iff₀ (by positivity : 0 < (D:ℝ)^2),partLoad,Nat.cast_sum]
  exact X.later_weight L scale i

end MultiTotal.Graph.Extraction

namespace MultiTotal.FixedTrade

open Finset Graph TotalColoring.Host
open scoped Classical

variable {V E I : Type} [Fintype E] {G : Graph V E} {P : Parts I V} {small : I → Prop}
    {d p r : ℕ} {t γ θ η β : ℝ}

theorem coverage_small (dp : 0 < d) (geo : G.SmallBounds P small d θ η)
    (i : I) (sm : small i) : Stage.density G P d i ≤ η := by
  rw [Stage.density,div_le_iff₀ (by positivity : 0 < (d:ℝ)^2),partLoad,Nat.cast_sum]
  exact geo.mass i sm

theorem coverage_limit (sc : Attach.Scale p d t γ η) (size : γ*d ≤ 2*r) (mass : β ≤ η) :
    2 + β*(d:ℝ)^2/r ≤ Side.limit d γ η := by
  have rp : 0 < (r:ℝ) := by linarith only [sc.large,size]
  have small : η ≤ 1 := by
    have le : γ^4 ≤ 1 := pow_le_one₀ sc.gp.le sc.gl
    linarith only [sc.tiny,le]
  have cap : β ≤ Real.sqrt η := mass.trans (Real.le_sqrt_of_sq_le (by
    rw [sq]
    exact mul_le_of_le_one_right sc.en small))
  have pos := mul_nonneg (Real.sqrt_nonneg η) (Nat.cast_nonneg (α := ℝ) d)
  have pay : β*(d:ℝ)^2/r ≤ 2*(Real.sqrt η*d/γ) := by
    rw [← mul_div_assoc,div_le_div_iff₀ rp sc.gp]
    linarith only [mul_le_mul_of_nonneg_left size pos,
      mul_le_mul_of_nonneg_right cap (mul_nonneg (sq_nonneg (d:ℝ)) sc.gp.le)]
  rw [Side.limit,mul_assoc (5000:ℝ),mul_div_assoc (5000:ℝ)]
  linarith only [pay,div_nonneg pos sc.gp.le]

theorem coverage_late (sc : Attach.Scale p d t γ η) (mass : β ≤ η) :
    2 + β*(d:ℝ)^2/p ≤ Side.limit d γ η :=
  coverage_limit sc (sc.pal.trans (by linarith only [Nat.cast_nonneg (α := ℝ) p])) mass

theorem coverage_pair (sc : Attach.Scale p d t γ η) (enough : d ≤ 2*r) (mass : β ≤ η) :
    2 + β*(d:ℝ)^2/r ≤ Side.limit d γ η := by
  have le : (d:ℝ) ≤ 2*r := by exact_mod_cast enough
  exact coverage_limit sc ((mul_le_of_le_one_left (Nat.cast_nonneg d) sc.gl).trans le) mass

end MultiTotal.FixedTrade
