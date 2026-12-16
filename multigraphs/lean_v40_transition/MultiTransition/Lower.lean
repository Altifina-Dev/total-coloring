import MultiComparison.Numeric
import MultiFactors.Ground

/-! A stage can use a smaller signed error than the common ground
bound. The parameter inequalities also control its total error and
the normalized edge budget. -/

namespace MultiTotal.Transition

open Division Division.Frame

variable {μ N j : ℕ} {g b b₀ η θ z β γ : ℝ}

theorem double (s : Parameters μ N j g b η θ z β γ) : 2*η ≤ 1 := by
  have one : (1:ℝ) ≤ μ := by exact_mod_cast s.mp
  have cap : 1/(2*(μ:ℝ)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [one]
  linarith only [s.bn,s.room,cap]

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {T : Frame P C}

theorem lower (gr : T.Ground j b η) (bn : 0 ≤ b₀) (bb : b₀ ≤ b) : T.Ground j b₀ η :=
  { gr with
    bn := bn
    absolute := (mul_le_mul_of_nonneg_left bb (Nat.cast_nonneg j)).trans gr.absolute
    budget := fun i => (add_le_add (add_le_add bb le_rfl) le_rfl).trans (gr.budget i) }

theorem small (s : Parameters T.μ N j T.g b η θ z β γ) (gr : T.Ground j b η) :
    j*b + T.ε ≤ 1 := by
  have one : (1:ℝ) ≤ T.μ := by exact_mod_cast s.mp
  have cap : 1/(8*(T.μ:ℝ)) ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [one]
  have nn := mul_nonneg (by positivity : 0 ≤ 11*(j:ℝ)*T.μ) s.en
  linarith only [s.tiny,gr.tiny,cap,nn]

end MultiTotal.Transition
