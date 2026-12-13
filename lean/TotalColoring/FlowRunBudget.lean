import TotalColoring.FlowPolynomial
import TotalColoring.FlowScreenScale
import TotalColoring.FlowOpenCaps

/-! The concentration and contact thresholds are uniform in the
order. We take a sixteenth root for the small-contact cutoff. -/

namespace TotalColoring.Flow

open Oriented.System Selection
noncomputable section

def SmallCut (θ : ℝ) (d : ℕ) : Prop :=
  ∃ t : ℝ, t ≤ θ ∧ 0 < t ∧ 2*t ≤ 1 ∧ (d:ℝ)*t^16 = 1

theorem small_cut {θ : ℝ} (ht : 0 < θ) :
    ∃ D : ℕ, ∀ d ≥ D, SmallCut θ d := by
  let a := min θ (1/2)
  have ap : 0 < a := lt_min ht (by norm_num)
  obtain ⟨D,hd⟩ := exists_nat_ge (1/a^16)
  refine ⟨D,?_⟩
  intro d high
  have large := hd.trans (Nat.cast_le.mpr high)
  have pos : 0 < (d:ℝ) := lt_of_lt_of_le (by positivity) large
  let t := (1/(d:ℝ))^((1:ℝ)/16)
  have tp : 0 < t := by unfold t; positivity
  have eq : t ^ 16 = 1 / d := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have small : t ≤ a := by
    apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) ap.le
    rw [eq,div_le_iff₀ pos,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp large
  exact ⟨t,small.trans (min_le_left _ _),tp,by linarith only [small.trans (min_le_right _ _)],
    by rw [eq,mul_one_div,div_self pos.ne']⟩

structure RunBudget (L θ ν δ ε g : ℝ) (n R d : ℕ) : Prop where
  cut : SmallCut θ d
  base : 1 ≤ L
  dp : 0 < δ
  growth : ∃ c e : ℕ, (∀ r ≤ d, HolderBounds L n r d c e) ∧
    ContactData.budgetThreshold R (Zones.growthExponent n R e) ν ε
      (lambdaBeta ε g) ((Zones.growthCoefficient n R c : ℝ)+1) 6 ≤ d ∧
    openThreshold n R c e (openMean L (lambdaBeta ε g) n) δ ≤ d

theorem run_budget (ν ε g : ℝ) (n R : ℕ) {L θ δ : ℝ} (lp : 1 ≤ L) (tp : 0 < θ)
    (dp : 0 < δ) :
    ∃ D : ℕ, ∀ d ≥ D, RunBudget L θ ν δ ε g n R d := by
  obtain ⟨A,cut⟩ := small_cut tp
  obtain ⟨c,e,B,poly⟩ := holder_polynomial L ν ε g (openMean L (lambdaBeta ε g) n) δ n R
  refine ⟨max A B,?_⟩
  intro d hd
  obtain ⟨a,b⟩ := max_le_iff.mp hd
  exact ⟨cut d a,lp,dp,c,e,fun r rd => (poly d b r rd).1,(poly d b d le_rfl).2⟩

end
end TotalColoring.Flow
