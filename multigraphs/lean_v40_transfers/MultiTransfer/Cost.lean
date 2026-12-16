import MultiTransfer.Test
import TotalColoring.FlowEnds

/-! Allocate a fixed budget to all real endpoints combined,
as in v66 FlowGuard. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V]
    [Fintype C] {S : Finset V} {n d : ℕ} {τ₁ τ : ℝ}
    (D : System C S n (τ₁ / d) τ) (h : D.Screen)

variable {starts : C → Finset V} {n₀ : ℕ}

def Controlled (x : Flow.Index starts → Flow.Pick V n₀) :=
  ∀ v ∈ S, ∑ c, ∑ y ∈ Flow.ends S x c, D.guardCoef h v c y ≤ τ

theorem controlled_tests (U : Flow.Table starts n₀) (ht : 0 ≤ τ)
    (half : d ≤ 2 * Fintype.card C) (rd : Fintype.card C ≤ d)
    {τ₂ : ℝ} (tp : 0 ≤ τ₂) (cap : U.EndCap (τ₂ / d)) {m : ℕ}
    (inc : (1/2:ℝ)^m * d ≤ 1/128)
    (room : 32 * (3 * (d:ℝ) / 5 * τ₂) + 2 * m + 6 ≤ (d:ℝ) / 5 * τ) :
    Flow.Weighted U.law (1/128) (D.Controlled h) := by
  refine ⟨↥S, inferInstance, fun v => Flow.endpoint (D.guardTest h v.val),
    fun _ => m, fun v => D.guard_end_range h ht half v.val, ?_, ?_⟩
  · intro i a _
    rw [← mul_sum]
    have bound := (sum_attach S (fun v => Flow.endpoint (D.guardTest h v) i a)).trans_le
      (D.guard_end_incidence h half i a)
    exact (mul_le_mul_of_nonneg_left bound
      (by positivity)).trans inc
  · intro x _ ok v hv
    exact D.guard_end_test h rd v hv U tp cap x (Flow.ends S x)
      (Flow.ends_sub S x) (Flow.ends_cover S x) (ok ⟨v,hv⟩) room

end
end TotalColoring.Oriented.System
