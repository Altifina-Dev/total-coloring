import MultiTransition.Pay
import MultiTransition.PastLimit
import MultiTransition.InitialFee
import MultiTransition.FeeLimit

/-! A common scale for all stages, including the first doubled graph.
The degree bound is independent of the order and of the copy types. -/

namespace MultiTotal.Transition

open Finset Division Division.Frame TotalColoring.Split
open scoped Classical
noncomputable section

open Filter

structure Limits (p j N μ d : ℕ) (b z δ η : ℝ) : Prop where
  start : 5/((d-1:ℕ):ℝ)+(d:ℝ)^(-(1:ℝ)/8)/z ≤ localFee d
  fit : ∀ q i : ℕ, q*i ≤ d → i ≤ 2*stageCount d+1 →
    cellFee d q i b (drift μ N η δ) ≤ b ∧ pointFee d i ≤ tolerance d
  past : ∀ q g i : ℕ, q*stageCount d ≤ d → δ*d/2 ≤ (g:ℝ) → i ≤ 2*stageCount d+1 →
    (q:ℝ)+earlierCost d i ≤ (g:ℝ)/4 ∧ 20*err d ≤ (g:ℝ)/20 ∧ δ*d/3 ≤ ((g-q:ℕ):ℝ)
  pay : ∀ k q g : ℕ, k ≤ 2*stageCount d → δ*d/3 ≤ ((g-q:ℕ):ℝ) →
    Payment p j k N d q g z η (localFee d) (signedFee N d q δ η)
  restore : ∀ q t : ℕ, δ*d/3 ≤ (t:ℝ) →
    signedFee N d q δ η + cellCost d N q μ δ η/t ≤
      drift μ N η δ*((q:ℝ)/d) + localFee d ∧ (22*err d+2)/t ≤ localFee d

theorem limits (p j N μ : ℕ) {b z δ η : ℝ} (np : 0 < N) (mp : 0 < μ)
    (bp : 0 < b) (zp : 0 < z) (dp : 0 < δ) (ds : δ ≤ 1) (en : 0 ≤ η)
    (room : drift μ N η δ ≤ b/6) :
    ∃ D : ℕ, ∀ d ≥ D, Limits p j N μ d b z δ η := by
  have cn : 0 ≤ drift μ N η δ := by unfold drift; positivity
  apply eventually_atTop.mp
  filter_upwards [initial_fee zp,fees_fit bp cn room,past_limit dp,payment p j N np zp dp en,
    charges N μ np mp dp ds en] with d initial fit past pay restore
  exact ⟨initial,fit,past,pay,restore⟩


end
end MultiTotal.Transition
