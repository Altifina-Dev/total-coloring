import MultiFixedTrade.CoverageData
import MultiFixedTrade.CoverageDensity

/-! The selected parts and the small unreplaced parts both admit
the representative bound on late colors. On unreplaced padded parts
we can use the more precise sum estimate. The uniform bound leaves
room for a trade to add one incidence on either shore. -/

namespace MultiTotal.FixedTrade.Coverage

open Finset Graph TotalColoring.Host
open scoped Classical

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    {C : Grouping P J} {d r p : ℕ} {b θ t γ η : ℝ} {small picked : I → Prop}
    {A : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)}
    (h : Coverage C G picked A d b γ η) (sc : Attach.Scale p d t γ η)

include h sc

theorem late_density (i : I) (den : Stage.density G P d i ≤ η) (c : Fin p) :
    (A.coverage (P.part i) (.inr c):ℝ) ≤ Side.limit d γ η := by
  by_cases sel : picked i
  · exact h.selected i sel c
  exact (h.average i sel c).trans (coverage_late sc den)

theorem small_late (geo : G.SmallBounds P small d θ η) (i : I) (sm : small i) (c : Fin p) :
    (A.coverage (P.part i) (.inr c):ℝ) ≤ Side.limit d γ η :=
  h.late_density sc i (coverage_small (coverage_pos sc) geo i sm) c

theorem cap (geo : G.SmallBounds P small d θ η) (limit : Side.limit d γ η ≤ b*d)
    (i : I) (sm : small i) (_old : ¬picked i) (c : Fin p) :
    (A.coverage (P.part i) (.inr c):ℝ) ≤ b*d + 2 + (d:ℝ)^((9:ℝ)/10)/γ := by
  refine ((h.small_late sc geo i sm c).trans limit).trans ?_
  have fee := div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) d) ((9:ℝ)/10)) sc.gp.le
  linarith only [fee]

variable (limit : Side.limit d γ η ≤ b*d) (enough : d ≤ 2*r)
    (early : 3*(d:ℝ)^((7:ℝ)/8) + 3 ≤ b*d)
    (tail : 2 + (d:ℝ)^((9:ℝ)/10)/γ ≤ b*d)
    (density : ∀ i, i ∉ C.K ∨ P.opposite i ≠ i → Stage.density G P d i ≤ η)

include limit enough early tail density

theorem general (i : I) (c : Fin r ⊕ Fin p) :
    (A.coverage (P.part i) c:ℝ) + 1 ≤ Stage.density G P d i*d + 2*b*d := by
  have mass : 0 ≤ Stage.density G P d i*d := by unfold Stage.density; positivity
  have fee := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) d) ((7:ℝ)/8)
  rcases c with c | c
  · by_cases pad : i ∈ C.K
    · by_cases fixed : P.opposite i = i
      · linarith only [h.ordinary i pad fixed c,early,fee]
      have pay := (coverage_pair sc enough (density i (.inr fixed))).trans limit
      linarith only [h.paired i pad fixed c,pay,mass,early]
    · linarith only [h.grouped i pad c,mass,early]
  · by_cases sel : picked i
    · linarith only [h.selected i sel c,limit,mass,early,fee]
    by_cases pad : i ∈ C.K
    · linarith only [h.fresh i pad sel c,tail,early,fee]
    · have pay := h.late_density sc i (density i (.inl pad)) c
      linarith only [pay,limit,mass,early,fee]

theorem before (i : I) (c : Fin r ⊕ Fin p) :
    (A.coverage (P.part i) c:ℝ) ≤ Stage.density G P d i*d + 2*b*d :=
  (le_add_of_nonneg_right zero_le_one).trans (h.general sc limit enough early tail density i c)

theorem after {N : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)}
    (penalty : ∀ i c, N.coverage (P.part i) c ≤ A.coverage (P.part i) c + 1)
    (i : I) (c : Fin r ⊕ Fin p) :
    (N.coverage (P.part i) c:ℝ) ≤ Stage.density G P d i*d + 2*b*d := by
  have step := Nat.cast_le (α := ℝ) |>.mpr (penalty i c)
  rw [Nat.cast_add,Nat.cast_one] at step
  exact step.trans (h.general sc limit enough early tail density i c)

end MultiTotal.FixedTrade.Coverage
