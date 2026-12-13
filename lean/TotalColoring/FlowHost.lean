import TotalColoring.FlowResult
import TotalColoring.FlowPrepare
import TotalColoring.FlowEarlyScale
import TotalColoring.KernelLink

/-! A degree threshold for coloring the exterior from the prepared
early input. This choice is uniform over the underlying graph, its
number of vertices, the extracted parts and both palette sizes. -/

namespace TotalColoring.Host.EarlyScale

open Oriented.System Selection StoppedWalk Flow Finset Parts Extraction
open scoped Classical
noncomputable section

variable {γ τ₁ τ t κ w ν l z m e L s ε β b δ θ μ : ℝ} {j : ℕ}
    (h : EarlyScale γ τ₁ τ t κ w ν l z m e L s ε)
    (a : Settings L γ s ε β m e b l z) (pc : PathConstants w θ ν δ τ₁ τ t)

include h a pc

theorem paint (tiny : κ + 4*δ ≤ γ/1000) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ (r p k y : ℕ), r + p = d + 2 → (1 - gain w/2)*d ≤ (r:ℝ) →
      d ≤ 2*r → r ≤ d → γ*d ≤ p → (p:ℝ) ≤ d/100 → Kempe.Scale p d k y (w^2) ν θ →
      ∀ {V I : Type} [Fintype V] [Fintype I] (P : Parts I V) (G : SimpleGraph V)
        [DecidableRel G.Adj] (R : P.Rows G L d) (X : Finset V) (A : Finset (Finset V)),
        ReadyOn P G R j r γ s ε β m e b l z →
        P.Realized G R β → P.Mixed G d L ε β → Contacts G d w X A →
        (∀ x ∈ X, P.exterior x) → (∀ U ∈ A, U.card ≤ 2*d) →
        (∀ U ∈ A, ∀ x ∈ X, degreeTo G U x ≤ (1-μ)*d) → μ ≤ 1 → 4*ν ≤ μ →
        Nonempty (P.Painted G d X A μ) := by
  have base := pc.base
  obtain ⟨n,D₀,walk⟩ := h.budgets a
    (show 0 < waiting w/400 from div_pos base.wait_pos (by norm_num)) base.ht base.few base.close
  obtain ⟨D₁,plan⟩ := pc.ready h.height h.gp n
  obtain ⟨D₂,links⟩ := link_scale w base.wp
  obtain ⟨D₃,signs⟩ := sign_scale h.gp h.gl tiny h.cap h.delta
  obtain ⟨D₄,limits⟩ := boundary_scale h.gp n
  obtain ⟨D₅,late⟩ := remainder_scale h.gp
  let D₆ := MenuData.timingThreshold (w^2) (waiting w) (gain w)
  refine ⟨max (max D₀ D₁) (max (max D₂ D₃) (max D₄ (max D₅ D₆))),?_⟩
  intro d hd r p k y card pal half rd low high scale V I _ _ P G _ R X A
    ready real mixed contacts ext size per upper slack
  simp only [ge_iff_le,max_le_iff] at hd
  obtain ⟨⟨d₀,d₁⟩,⟨d₂,d₃⟩,d₄,d₅,d₆⟩ := hd
  obtain ⟨Q,dec,J,B,input,u,classes,early⟩ := ready
  obtain ⟨⟨T,eq⟩,short,budget⟩ := walk d d₀
  obtain ⟨law,valid⟩ := input.table early half h.lp short h.small
  obtain ⟨big,large,fee⟩ := links d d₂
  have link := input.link early half u real mixed T ext contacts big base.ht base.wp.le
    base.tiny base.beta base.small large pc.row fee
  let system := input.system early half u real mixed T
  have need : PathInputs γ L ν δ (waiting w) (gain w) τ₁ τ w θ system.t n d (rounds w) := by
    change PathInputs _ _ _ _ _ _ _ _ _ _ T.t _ _ _
    rw [eq]
    exact plan d d₁
  obtain ⟨S,eps,params⟩ :=
    system.plan_with_inputs link (pow_pos base.wp 2) base.wait_pos base.wait_le
      (show gain w = w^2/10000000000000 from rfl) d₆ (by simpa using pal)
      (by simpa using rd) need
  have zone : 5 * (L/s) ≤ T.t := eq.symm ▸ h.zone
  have four : 4 * (L/s) ≤ T.t := eq.symm ▸ h.zone_four
  obtain ⟨small,enough⟩ := late d d₅
  exact input.exterior_paint early half u real mixed T link valid S classes card rd zone four
    eps budget params scale (limits d d₄) (signs d d₃ p low high) small enough ext size per upper slack

end
end TotalColoring.Host.EarlyScale
