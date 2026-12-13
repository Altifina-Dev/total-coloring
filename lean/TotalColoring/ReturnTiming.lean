import TotalColoring.KernelSystem
import TotalColoring.ReturnTimingScale

/-! Section 7. Choose the stopping probability and the walk length
before the degree threshold. The level height and the loss cutoff
then both scale inversely with the degree. -/

namespace TotalColoring.Host

variable {L γ τ₁ τ t C m e b : ℝ}

private theorem timing_budget {g σ n d : ℝ} (charge : 0 < g) (gp : 0 < γ) (dp : 0 < d)
    (ep : 0 < e) (tp : 0 < τ) (stop : σ ≤ g * τ * γ / 100)
    (steps : σ * n ≤ C) (tiny : 200 * C * e ≤ τ * γ) :
    5 * (σ * (5 / (γ * d)) + g / d * σ * n * (e * d) * (5 / (γ * d))) ≤
      4 * (g / d) * (τ / 4) := by
  apply le_of_mul_le_mul_right _ (mul_pos gp dp)
  calc
    _ = 25 * σ + 25 * g * (σ * n) * e := by field_simp; ring
    _ ≤ g * τ * γ := by
      linarith only [stop, mul_le_mul_of_nonneg_left tiny charge.le,
        mul_le_mul_of_nonneg_right steps (mul_pos charge ep).le, mul_pos (mul_pos charge tp) gp]
    _ = _ := by field_simp

theorem exists_timing (lp : 1 ≤ L) (gp : 0 < γ) (p₁ : 0 < τ₁)
    (tp : 0 < τ) (tl : τ ≤ 1) (fp : 0 < t) (fl : t ≤ 1)
    (cover : 1 + Real.log (100 / τ) / t ≤ C) (room : 20 * C / τ₁ ≤ m)
    (ep : 0 < e) (tiny : 200 * C * e ≤ τ * γ) (bp : 0 < b) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ n : ℕ, σ * n ≤ C ∧ ∃ D : ℕ, ∀ d ≥ D,
      ∃ T : Timing L γ m e b τ₁ τ n d, T.σ = σ ∧ T.t = t := by
  have logpos : 0 ≤ Real.log (100 / τ) :=
    Real.log_nonneg ((le_div_iff₀ tp).mpr (by linarith only [tl]))
  have cp : 0 < C := by linarith only [cover, div_nonneg logpos fp.le]
  have mp : 0 < m := lt_of_lt_of_le (by positivity) room
  let A := τ₁ / (10 * C)
  let g := (A * b)^2 / (8 * m)
  let σ := min (τ / 100) (g * τ * γ / 100)
  have ap : 0 < A := by unfold A; positivity
  have charge : 0 < g := by unfold g; positivity
  have sp : 0 < σ := by unfold σ; positivity
  have first : σ ≤ τ / 100 := min_le_left _ _
  have sl : σ ≤ 1 := by linarith only [first, tl]
  have scale : 2 ≤ A * m := by
    unfold A
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ p₁).mp room]
  obtain ⟨n, steps, tail⟩ := timing_horizon tp tl sp sl fp fl cover
  obtain ⟨D, large⟩ := timing_errors lp gp tp n
  refine ⟨σ, sp, n, steps, D, ?_⟩
  intro d hd
  obtain ⟨dp, cost⟩ := large d hd
  have reduce (u : ℝ) : A / d * (u * d) = A * u := by field_simp
  have small : m * d * (4 * (g / d)) < (A / d * (b * d))^2 := by
    rw [reduce]
    calc
      _ = (A * b)^2 / 2 := by unfold g; field_simp; norm_num
      _ < _ := half_lt_self (by positivity)
  have base : 5 * σ * n * (2 * (A / d)) ≤ τ₁ / d := by
    calc
      _ = (σ * n) * (10 * A / d) := by ring
      _ ≤ C * (10 * A / d) := mul_le_mul_of_nonneg_right steps (by positivity)
      _ = _ := by unfold A; field_simp
  refine ⟨{
    σ := σ
    t := t
    a := A / d
    ℓ := g / d
    loss := τ / 4
    stop := sp
    stop_le := sl
    factor := fp.le
    factor_le := fl
    positive := div_pos ap dp
    order := mul_pos mp dp
    boundary := mul_pos bp dp
    size := (mul_pos ep dp).le
    scale := by rw [reduce]; exact scale
    charge := div_pos charge dp
    small := small
    cap := (div_pos p₁ dp).le
    base := base
    budget := timing_budget charge gp dp ep tp (min_le_right _ _) steps tiny
    error := by linarith only [first, tail, cost, tp]
  }, rfl, rfl⟩

end TotalColoring.Host
