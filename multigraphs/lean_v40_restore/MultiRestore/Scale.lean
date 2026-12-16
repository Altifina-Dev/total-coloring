import MultiRestore.Data
import MultiRestore.RateLimit

/-! A threshold for all full stages. Only the degree of the input
graph is compared to the threshold. Neither the number of copies
nor the active edge set enters into the choice of threshold. -/

namespace MultiTotal.Restore

open Division TotalColoring.Split

theorem scalar_threshold (N μ p : ℕ) {γ : ℝ} (np : 0 < N) (gp : 0 < γ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ q : ℕ, q*stageCount d ≤ d → q ≤ d →
      ∀ g : ℕ, γ*d/2 ≤ (g:ℝ) →
        Scale d N q μ g p γ ∧
        2002*(N:ℝ)*d*rate d N q μ γ + err d ≤ (d:ℝ)/(Real.log d)^5 := by
  have large : 1 ≤ ceiling N γ := by
    unfold ceiling
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨A,h⟩ := rate_limit N μ np gp
  obtain ⟨B,k⟩ := can_choose p _ large
  refine ⟨max 1 (max A B),?_⟩
  intro d hd q qd cap g low
  obtain ⟨dp,ab⟩ := max_le_iff.mp hd
  obtain ⟨a,b⟩ := max_le_iff.mp ab
  obtain ⟨small,_,cost⟩ := h d a q qd
  exact ⟨⟨dp,np,gp,cap,by linarith only [low,Nat.cast_nonneg (α := ℝ) g],small,k d b⟩,cost⟩

end MultiTotal.Restore
