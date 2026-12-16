import MultiTransfer.Prices
import TotalColoring.FlowScale
import MultiTotalNext.RoundStageAllowance

/-! Separate the test set and contact hypotheses from scalar
thresholds, to be fixed uniformly before seeing the graph. -/

namespace MultiTotal.Walk

open Finset TotalColoring.Flow
open scoped Classical
noncomputable section

structure Targets (τ τ₂ κ ν θ z : ℝ) : Prop where
  pos : 0 < τ
  tn : 0 ≤ τ₂
  low : τ₂ ≤ 1/100
  small : 100*τ₂ ≤ κ
  kp : 0 < κ
  average : 200*τ₂ ≤ τ
  cut : 0 < θ
  base : 40*θ ≤ ν
  tiny : 12800*θ ≤ ν^2
  total : 64*(z*τ₂) ≤ ν

variable {V C P : Type} [DecidableEq V] [Fintype P]
    {d n m k : ℕ} {N τ τ₂ κ ν θ z : ℝ}

structure Tests (d : ℕ) (N θ z : ℝ) (M : C → Finset V) (S : Finset V)
    (W : Finset (Finset V)) (f : P → V → ℝ) : Prop where
  incidence : ∀ v, (W.filter fun Y => v ∈ Y).card ≤ d+2
  size : ∀ Y ∈ W, (Y.card : ℝ) ≤ 4002*N*d
  starts : ∀ c, ∀ Y ∈ W, ((M c ∩ Y).card : ℝ) ≤ 2*(2*10^8*(d:ℝ)^((1:ℝ)/3))
  nn : ∀ s y, 0 ≤ f s y
  mass : ∀ s, ∑ y ∈ S, f s y ≤ z*d
  rows : ∀ y, ∑ s, f s y ≤ 1
  tiny : ∀ s y, f s y ≤ θ

structure WeightedScale (d m k : ℕ) (τ τ₂ κ ν θ z : ℝ) : Prop where
  large : 5 ≤ d
  big : 100 ≤ κ*d
  inc : (1/2:ℝ)^m * d ≤ 1/128
  guard : 32 * (3 * (d:ℝ) / 5 * τ₂) + 2 * m + 6 ≤ (d:ℝ) / 5 * τ
  fee : (1/2:ℝ)^k * (1/θ) ≤ 1/128
  room : 32 * (z * τ₂ / θ) + 2*k + 6 ≤ ν / θ

theorem Targets.weighted (p : Targets τ τ₂ κ ν θ z) :
    ∃ D k : ℕ, ∀ d ≥ D, ∃ m : ℕ, WeightedScale d m k τ τ₂ κ ν θ z := by
  obtain ⟨k,fee,room⟩ := light_scale p.cut p.base p.tiny p.total
  obtain ⟨D,guard⟩ := guard_scale p.pos p.average
  obtain ⟨B,hB⟩ := exists_nat_ge (100/κ)
  refine ⟨max D (max B 5),k,?_⟩
  intro d hd
  obtain ⟨m,inc,limit⟩ := guard d (by omega)
  have bd := (div_le_iff₀ p.kp).mp (hB.trans (Nat.cast_le.mpr (show B ≤ d by omega)))
  exact ⟨m,by omega,by rwa [mul_comm],inc,limit,fee,room⟩

end
end MultiTotal.Walk
