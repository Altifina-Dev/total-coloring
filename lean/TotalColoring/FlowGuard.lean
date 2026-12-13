import TotalColoring.FlowEnds
import TotalColoring.FlowProtectTest

/-! Charge all endpoint protection tests jointly. The sum of
the normalized coefficients of any one outcome is at most d. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)
    {starts : C → Finset V} {n₀ : ℕ}

def Guard (x : Flow.Index starts → Flow.Pick V n₀) :=
  ∀ v ∈ S, ∑ c, ∑ y ∈ Flow.ends S x c, D.protectCoef h v c y ≤ τ

theorem guard_tests (U : Flow.Table starts n₀) (ht : 0 ≤ τ)
    (half : d ≤ 2 * Fintype.card C) (rd : Fintype.card C ≤ d)
    {τ₂ : ℝ} (tp : 0 ≤ τ₂) (cap : U.EndCap (τ₂ / d)) {m : ℕ}
    (inc : (1/2:ℝ)^m * d ≤ 1/128)
    (room : 32 * (3 * (d:ℝ) / 5 * τ₂) + 2 * m + 6 ≤ (d:ℝ) / 5 * τ) :
    Flow.Weighted U.law (1/128) (D.Guard h) := by
  refine ⟨↥S, inferInstance, fun v => Flow.endpoint (D.protectTest h v.val),
    fun _ => m, fun v => D.protect_end_range h ht half v.val, ?_, ?_⟩
  · intro i a _
    rw [← mul_sum]
    have bound := (sum_attach S (fun v => Flow.endpoint (D.protectTest h v) i a)).trans_le
      (D.protect_end_incidence h half i a)
    exact (mul_le_mul_of_nonneg_left bound
      (by positivity)).trans inc
  · intro x _ ok v hv
    exact D.protect_end_test h rd v hv U tp cap x (Flow.ends S x)
      (Flow.ends_sub S x) (Flow.ends_cover S x) (ok ⟨v,hv⟩) room

end
end TotalColoring.Oriented.System
