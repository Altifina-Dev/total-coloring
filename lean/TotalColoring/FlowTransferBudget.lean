import TotalColoring.FlowWatchBudget
import TotalColoring.FlowAvoidScale
import TotalColoring.FlowScale

/-! Numerical conditions for transfers on the host. Once the two
path lengths are fixed, one lower bound on the degree works for all
orders and all sizes of the early palette. -/

namespace TotalColoring.Host.Parts

open Flow Round
noncomputable section

structure TransferBudget (L γ z l η w θ κ ν τ δ : ℝ) (n₀ n d : ℕ) : Prop where
  lp : 0 < l
  length : 0 < n₀
  small : 60 * η ≤ z * γ
  tiny : 64 * η ≤ κ * z
  reserve : Restore.allowance d ≤ κ * d / 8
  big : 40 ≤ κ * d
  visits : ∃ k, VisitBudget L γ z n₀ d k
  ht : 0 ≤ τ
  low : 1024 * (6 * 85^4) / l ≤ 1/100
  little : 100 * (1024 * (6 * 85^4) / l) ≤ κ
  guard : ∃ q : ℕ, (1/2:ℝ)^q * d ≤ 1/128 ∧
    32 * (3 * (d:ℝ) / 5 * (1024*(6*85^4)/l)) + 2*q + 6 ≤ (d:ℝ) / 5 * τ
  light : ∃ t : ℕ, (1/2:ℝ)^t * (1/θ) ≤ 1/128 ∧
    32 * (100*w*(1024*(6*85^4)/l) / θ) + 2*t + 6 ≤ ν / θ
  loss : ∀ r ≤ d, eighth d +
    (r:ℝ) * (((n:ℝ)+2)*(eighth d*(3/d)) + ((n:ℝ)+1)*(4*eighth d*(5/(γ*d)))) ≤ δ*d

variable {L γ z l η w θ κ ν τ δ : ℝ} {n₀ n : ℕ}

theorem transfer_budget (height : 1 ≤ L) (gp : 0 < γ) (zp : 0 < z)
    (lp : 0 < l) (length : 0 < n₀) (small : 60 * η ≤ z * γ) (tiny : 64 * η ≤ κ * z)
    (kp : 0 < κ) (tp : 0 < τ) (dp : 0 < δ)
    (low : 1024*(6*85^4)/l ≤ 1/100) (little : 100*(1024*(6*85^4)/l) ≤ κ)
    (cost : 200*(1024*(6*85^4)/l) ≤ τ)
    (pos : 0 < θ) (base : 40 * θ ≤ ν) (cut : 12800 * θ ≤ ν^2)
    (few : 64 * (100*w*(1024*(6*85^4)/l)) ≤ ν) (n : ℕ) :
    ∃ D : ℕ, ∀ d ≥ D, TransferBudget L γ z l η w θ κ ν τ δ n₀ n d := by
  obtain ⟨A,visits⟩ := visit_budget height gp zp n₀
  obtain ⟨B,guard⟩ := guard_scale tp cost
  obtain ⟨C,loss⟩ := avoid_scale n gp dp
  obtain ⟨E,reserve⟩ := avoid_scale 0 gp (show 0 < κ / 8 by positivity)
  obtain ⟨F,big⟩ := exists_nat_ge (40 / κ)
  refine ⟨max (max A B) (max C (max E F)), ?_⟩
  intro d hd
  simp only [ge_iff_le, max_le_iff] at hd
  obtain ⟨⟨a,b⟩,c,e,f⟩ := hd
  obtain ⟨k,v⟩ := visits d a
  refine ⟨lp,length,small,tiny,?_,?_,⟨k,v⟩,tp.le,low,little,guard d b,
    light_scale pos base cut few,loss d c⟩
  · have cmp := reserve d e 0 (Nat.zero_le _)
    rw [Nat.cast_zero,zero_mul,add_zero] at cmp
    exact (Real.rpow_le_rpow_of_exponent_le v.one (show (4:ℝ)/5 ≤ 7/8 by norm_num)).trans
      (cmp.trans_eq (by ring))
  · rw [mul_comm]
    exact (div_le_iff₀ kp).mp (big.trans (Nat.cast_le.mpr f))

end
end TotalColoring.Host.Parts
