import TotalColoring.FlowEarlyScaleBase
import TotalColoring.FlowSimpleScale
import TotalColoring.FlowTransferBudget

/-! Uniform timing and transfer budgets for the early stages.
The path lengths may depend on the density gap. Choose the lengths
before fixing the degree threshold. -/

namespace TotalColoring.Host.EarlyScale

open Parts StoppedWalk

variable {γ τ₁ τ t κ w ν l z m e L s ε β b δ θ : ℝ}
    (h : EarlyScale γ τ₁ τ t κ w ν l z m e L s ε)

include h

theorem timing (a : Settings L γ s ε β m e b l z) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ n : ℕ, σ * n ≤ earlyCover τ t ∧ ∃ D : ℕ, ∀ d ≥ D,
      ∃ T : Timing L γ m e b τ₁ τ n d, T.σ = σ ∧ T.t = t :=
  exists_timing h.height h.gp h.p₁ h.tp h.tl h.fp h.fl le_rfl h.order h.ep h.time a.pos

theorem short (b : ℝ) :
    ∃ D : ℕ, ∀ d ≥ D, ShortBudget L γ d (shortLength m γ e b l) := by
  obtain ⟨D, large⟩ := pair_loss_scale h.height h.gp (shortLength m γ e b l)
  exact ⟨D, fun d hd => (large d hd).2⟩

theorem budgets (a : Settings L γ s ε β m e b l z)
    (dp : 0 < δ) (pos : 0 < θ) (base : 40 * θ ≤ ν) (cut : 12800 * θ ≤ ν^2) :
    ∃ n D : ℕ, ∀ d ≥ D, (∃ T : Timing L γ m e b τ₁ τ n d, T.t = t) ∧
      ShortBudget L γ d (shortLength m γ e b l) ∧
      TransferBudget L γ z l (L/s) w θ κ ν τ δ (shortLength m γ e b l) n d := by
  have length : 0 < shortLength m γ e b l := flowLength_pos h.gp h.lp
    ((by decide : 0 < 2).trans_le (returnTime_two _ _ _ _ _))
  obtain ⟨_, _, n, _, A, timed⟩ := h.timing a
  obtain ⟨B, transfer⟩ := h.short b
  obtain ⟨C, fit⟩ := transfer_budget h.height h.gp h.zp h.lp length h.small h.tiny
    h.kp h.tp dp h.unit h.little h.cost pos base cut h.light n
  refine ⟨n, max A (max B C), ?_⟩
  intro d hd
  obtain ⟨da, rest⟩ := max_le_iff.mp hd
  obtain ⟨db, dc⟩ := max_le_iff.mp rest
  obtain ⟨T, _, eq⟩ := timed d da
  exact ⟨⟨T, eq⟩, transfer d db, fit d dc⟩

end TotalColoring.Host.EarlyScale
