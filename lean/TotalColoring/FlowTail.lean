import TotalColoring.FlowTailBase
import TotalColoring.ContactSmallEntry
import TotalColoring.RouteTails

/-! Section 8, uniform tail numbers. For fixed small w and any fixed
number of rounds the entry cutoff works for every vacancy process.
Only the ordering constraint needs a subsequent degree threshold. -/

namespace TotalColoring.Flow

open Real Selection

variable {w θ ν : ℝ}

theorem TailBase.entries (h : TailBase w θ ν) (R : ℕ) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ ≤ bound →
      ∃ D : ℕ, ∀ d ≥ D, ∀ {P Z C : Type} [Fintype P] [DecidableEq P]
        [DecidableEq Z] [Fintype C] [DecidableEq C] (W : VacancyData P Z C R),
        W.degree = d → W.epsilon = (w^2)^2 → W.gamma = w^2/10000000000000 →
        ∃ L δ E m H : ℝ, W.TailNumbers τ₁ θ ν (100*w) L δ E m H := by
  let ε := (w^2)^2
  let γ := w^2/10000000000000
  let price := ε / (200 * lambdaBeta ε γ)
  let E := price / (R+1 : ℝ)
  let m := ν/(16 * exp 1)
  have wp := h.wp
  have np := h.pos
  have pp : 0 < price := by unfold price lambdaBeta ε γ; positivity
  have ep : 0 < E := by unfold E; positivity
  have mp : 0 < m := by unfold m; positivity
  have tiny : R * E ≤ price := by
    refine le_trans (mul_le_mul_of_nonneg_right (by simp : (R:ℝ) ≤ R + 1) ep.le) ?_
    exact le_of_eq (mul_div_cancel₀ _ (by positivity))
  obtain ⟨bound, bp, cost⟩ := VacancyData.exists_small_entry R (ε := ε) (γ := γ) h.size
    (by positivity : 0 ≤ 200*w) (by positivity : 0 < 50*w) ep tiny (by linarith only [wp])
  refine ⟨bound, bp, ?_⟩
  intro τ₁ tp tb
  refine ⟨⌈2*θ/τ₁⌉₊, ?_⟩
  intro d hd P Z C _ _ _ _ _ W degree he hg
  refine ⟨200*w, 50*w, E, m, 1, cost W he hg τ₁ ⟨tp.le,tb⟩, ?_, np, mp, ?_, ?_,
    by norm_num, ?_, ?_, ?_⟩
  · rw [degree]
    exact (div_le_iff₀ tp).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hd))
  · rw [hg]
    exact h.avg
  · rw [show ν/(16*m) = exp 1 by unfold m; field_simp, log_exp]
  · linarith only [h.few, h.ht]
  · linarith only [h.few, h.ht]
  · rw [VacancyData.budgetConstant, he, hg]
    exact h.decay

end TotalColoring.Flow
