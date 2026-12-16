import MultiFixedColor.TypedScale
import MultiFixedTrade.CoverageData

/-! Untested parts have no replacement in the late coloring.
The mean estimate applies to every late color. For early colors
on grouped parts we keep the actual number of representatives. -/

namespace MultiTotal.FixedColor

open Finset Graph TotalColoring.Host FixedTrade
open scoped Classical
noncomputable section

variable {N μ d p r : ℕ} {a q θ γ b η : ℝ}

private theorem typed_mean {n : ℕ} {z : ℝ} (dp : 0 < d) (gp : 0 < γ) (qp : 0 < q)
    (low : γ*d ≤ 2*n) (den : z ≤ γ*q/20) :
    z*(d:ℝ)^2/n ≤ q/10*d := by
  have pos : 0 < γ*d := by positivity
  have np : 0 < (n:ℝ) := by linarith only [pos,low]
  rw [div_le_iff₀ np]
  linarith only [mul_le_mul_of_nonneg_right den (sq_nonneg (d:ℝ)),
    mul_le_mul_of_nonneg_left low (show 0 ≤ q*d by positivity)]

variable {V E I J : Type} [Fintype E] {G : Graph V E} {P : Parts I V} {C : Grouping P J}
    {M M' : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)} {picked : I → Prop}

theorem typed_base (cov : Coverage C G picked M d b γ η)
    (penalty : ∀ i c, M'.coverage (P.part i) c ≤ M.coverage (P.part i) c + 1)
    (sc : TypedScale N μ d θ γ a q) (dp : 0 < d)
    (gp : 0 < γ) (gl : γ ≤ 1) (low : γ*d ≤ p) (enough : d ≤ 2*r)
    (i : I) (off : ¬picked i) (den : Stage.density G P d i ≤ ((N:ℝ)+2)*a)
    (grouped : i ∉ C.K → ∀ c, (M.coverage (P.part i) (.inl c):ℝ) ≤
      3*(d:ℝ)^((7:ℝ)/8) + q/10*d) (c : Fin r ⊕ Fin p) :
    (M'.coverage (P.part i) c:ℝ) ≤ q*d := by
  have step := Nat.cast_le (α := ℝ) |>.mpr (penalty i c)
  rw [Nat.cast_add,Nat.cast_one] at step
  apply step.trans
  have qp := sc.qp
  have mn : 0 ≤ q*d := by positivity
  have density := den.trans sc.mean
  have tail := sc.tail
  rcases c with c | c
  · by_cases hi : i ∈ C.K
    · by_cases fixed : P.opposite i = i
      · have limit : Stage.density G P d i ≤ q/20 := by
          linarith only [density,mul_le_mul_of_nonneg_right gl qp.le]
        linarith only [cov.ordinary i hi fixed c,tail,mn,
          mul_le_mul_of_nonneg_right limit (Nat.cast_nonneg (α := ℝ) d)]
      have hp : γ*d ≤ 2*r := (mul_le_of_le_one_left (Nat.cast_nonneg _) gl).trans
        (by exact_mod_cast enough)
      linarith only [cov.paired i hi fixed c,typed_mean dp gp qp hp density,tail,mn]
    linarith only [grouped hi c,tail,mn]
  have hp : γ*d ≤ 2*p := by linarith only [low,Nat.cast_nonneg (α := ℝ) p]
  have fee := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) d) ((7:ℝ)/8)
  linarith only [cov.average i off c,typed_mean dp gp qp hp density,tail,mn,fee]

end
end MultiTotal.FixedColor
