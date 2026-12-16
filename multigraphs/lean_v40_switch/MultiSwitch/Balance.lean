import MultiRestore.Rates
import MultiMain.ImbalanceScale

/-! Side difference on one padding graph. The multiplicity level
tests for directed counts cost at most three times the degree in
additive errors. This improves the error term for a whole side. -/

namespace MultiTotal.Switch

open Finset Stage Restore TotalColoring.Split
open scoped Classical
noncomputable section

def unmatched (d q : ℕ) (γ β : ℝ) :=
  q*β/γ + 350*err d/γ

theorem side_cost {d N q l r : ℕ} {β γ : ℝ} (dp : 0 < d) (np : 8 ≤ N) (qd : q ≤ d)
    (bn : 0 ≤ β) (gp : 0 < γ) (gl : γ ≤ 1) (order : r ≤ l)
    (offset : (l:ℝ)-r ≤ β*d+2) {x y u v s t : ℝ}
    (balance : |x - y + u - v| ≤ s + t)
    (left : |u - q * (l : ℝ) / ((N * d : ℕ) : ℝ)| ≤ 17 * err d)
    (right : |v - q * (r : ℝ) / ((N * d : ℕ) : ℝ)| ≤ 17 * err d)
    (outgoing : s ≤ groupRate d N q γ β + err d)
    (incoming : t ≤ groupRate d N q γ β + err d) :
    |x - y| ≤ unmatched d q γ β := by
  obtain ⟨lo,hi⟩ := bias_le dp (by omega : 2 ≤ N) qd bn gp gl order offset
  have one : 1 ≤ err d := by simpa [err] using err_mono dp
  have en := zero_le_one.trans one
  have big : (8:ℝ) ≤ N := by exact_mod_cast np
  have enough : 7*((q:ℝ)*β/(N*γ)) ≤ q*β/γ := by
    have pos : 0 < (N:ℝ) := by linarith only [big]
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) gp]
    linarith only [mul_le_mul_of_nonneg_right
      (show (7:ℝ) ≤ N by linarith only [big]) (show 0 ≤ (q:ℝ)*β*γ by positivity)]
  have pay : err d ≤ err d/γ := (le_div_iff₀ gp).mpr (mul_le_of_le_one_right en gl)
  have cost : groupRate d N q γ β = 3*((q:ℝ)*β/(N*γ)) + 156*(err d/γ) := by
    unfold groupRate
    ring
  unfold unmatched
  rw [show 350*err d/γ = 350*(err d/γ) by ring,abs_le]
  have pay₁ : 0 ≤ (q:ℝ)*β/(N*γ) := by positivity
  constructor <;> linarith only [lo,hi,abs_le.mp balance,abs_le.mp left,abs_le.mp right,
    outgoing,incoming,cost,enough,one,pay,pay₁]

end
end MultiTotal.Switch
