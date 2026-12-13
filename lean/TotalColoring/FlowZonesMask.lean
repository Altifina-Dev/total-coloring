import TotalColoring.FlowZones

/-! The interaction estimate depends on the fixed path length
and jump density. Each screening group has capacity one, so even
at a very large core there is no further factor of its size. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η s : ℝ} {d N j r : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    (h : P.WalkInput G R Q N j γ η)
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {w : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ}
    (early : P.Early G R B w γ s) (half : d ≤ 2*r)
    {m b e β ε τ₁ τ : ℝ} {n : ℕ} (u : TestScale L γ η ε β m e b N d)
    (realized : P.Realized G R β) (mixed : P.Mixed G d L ε β)
    (z : Timing L γ m e b τ₁ τ n d) (scale : 4 * η ≤ z.t)

private theorem interaction_bound {r d n : ℕ} (rd : r ≤ d) (dp : 0 < d)
    (gp : 0 < γ) (gl : γ ≤ 1) (big : 20 * ((n:ℝ) + 2)^2 ≤ γ * d) :
    1 + ((2 * (n:ℝ) + 4)^2 + ((n:ℝ) + 1) * ((r:ℝ) * (2 * ((n:ℝ) + 1) *
      (5 / (γ * d))))) ≤ 3 * d := by
  have up : (r:ℝ) * (2 * (n + 1 : ℝ) * (5 / (γ * d))) ≤ 10 * (n + 1 : ℝ) / γ := by
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rd)
      (by positivity : 0 ≤ 2 * (n + 1 : ℝ) * (5 / (γ * d)))) ?_
    exact le_of_eq (by field_simp; ring)
  refine le_trans (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ (n:ℝ) + 1)))) ?_
  have eq : ((n:ℝ) + 1) * (10 * (n + 1 : ℝ) / γ) * γ = 10 * ((n:ℝ) + 1)^2 := by
    rw [mul_assoc, div_mul_cancel₀ _ gp.ne']
    ring
  apply le_of_mul_le_mul_right _ gp
  rw [add_mul, add_mul, eq]
  linarith only [mul_le_mul_of_nonneg_left gl (sq_nonneg (2 * (n:ℝ) + 4)), gl, big,
    sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n, mul_nonneg gp.le (Nat.cast_nonneg d)]

theorem zones_pos : 0 ≤ (h.system early half u realized mixed z).interaction + 3 * z.t * d := by
  rw [interaction]
  have pos : 0 ≤ (h.system early half u realized mixed z).p := by
    change 0 ≤ 5 / (γ * d)
    exact div_nonneg (by norm_num) (mul_nonneg h.gp.le (Nat.cast_nonneg d))
  have factor := z.factor
  positivity

theorem zones_mask (rd : r ≤ d) (big : 20 * ((n:ℝ) + 2)^2 ≤ γ * d)
    (p : Trial (P.Vertex G L d) (Fin r) n) :
    1 + ((h.system early half u realized mixed z).interaction +
      3 * z.t * d * (h.zones early half u realized mixed z scale).cap p) ≤ 6 * d := by
  have cap : (h.zones early half u realized mixed z scale).cap p = 1 := rfl
  have bound : 1 + (h.system early half u realized mixed z).interaction ≤ 3 * d := by
    rw [interaction, Fintype.card_fin]
    exact interaction_bound rd h.ready.pos h.gp h.gl big
  rw [cap, Nat.cast_one, mul_one]
  linarith only [bound, mul_le_mul_of_nonneg_right z.factor_le (Nat.cast_nonneg d)]

end
end TotalColoring.Host.Parts.WalkInput
