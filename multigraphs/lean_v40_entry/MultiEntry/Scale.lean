import MultiEntry.Threshold
import MultiEntry.Asymptotic
import MultiPrepare.Ready

/-! A single threshold for the preliminary step and the first split.
Its parameters are fixed before the input graph is chosen. -/

namespace MultiTotal.Entry

open Filter Division Division.Frame Prepare

theorem entry_scale {μ N j : ℕ} {g b η θ z β γ : ℝ} (p : ℕ)
    (s : Parameters μ N j g b η θ z β γ) (tp : 0 < θ) (small : z ≤ 1/20)
    (room : allowanceLimit μ η θ < 2*b/3) :
    ∃ D : ℕ, ∀ d ≥ D, CanSample N μ d ∧
      FirstScale p μ j d b η θ z ((d:ℝ)^(-(1:ℝ)/8)/z) ∧
      ∃ l, StageScale p 2 μ N j d l g b η θ z β := by
  obtain ⟨d₀,cs⟩ := can_sample N μ s.np s.mp
  obtain ⟨d₁,q⟩ := s.scale p 2
  obtain ⟨d₂,r⟩ := first_threshold p μ j s.zp small
  obtain ⟨d₃,h⟩ := eventually_atTop.mp
    ((budget_eventually tp s.en room).and (core_cost_eventually p μ z tp s.en))
  refine ⟨max (max d₀ d₁) (max d₂ d₃),fun d hd => ?_⟩
  obtain ⟨l,u⟩ := max_le_iff.mp hd
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp l
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp u
  obtain ⟨_,rfl,ok⟩ := r d h₂
  exact ⟨cs d h₀,ok b η θ tp (h d h₃).1 (h d h₃).2,q d h₁⟩

end MultiTotal.Entry
