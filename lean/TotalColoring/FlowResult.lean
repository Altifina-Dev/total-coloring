import TotalColoring.FlowSwitch
import TotalColoring.FlowTolerances
import TotalColoring.FlowRender
import TotalColoring.FlowPaint

/-! On a prepared host, all simultaneous choices can be made so that
the exterior painting has the required signed and boundary counts. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset StoppedWalk Oriented.System Flow Extraction
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η s : ℝ} {d N j r : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    (h : P.WalkInput G R Q N j γ η)
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {m₀ e₀ b₀ l z₀ : ℝ} {n₀ : ℕ} {T : Flow.Table (P.misses G B) n₀}
    (early : P.Early G R B (P.tests G Q γ m₀ e₀ b₀ l z₀) γ s) (half : d ≤ 2*r)
    {m b e β ε τ₁ τ w₀ θ : ℝ} {n : ℕ} (u : TestScale L γ η ε β m e b N d)
    (realized : P.Realized G R β) (mixed : P.Mixed G d L ε β)
    (z : Timing L γ m e b τ₁ τ n d)
    {X : Finset V} {A : Finset (Finset V)} {K : ℝ}
    (link : (h.system early half u realized mixed z).Link G X A
      (.inl : V ↪ P.Vertex G L d) w₀ θ K)
    (law : P.TransferLaw G Q B z₀ l T)

variable {κ ν δ μ : ℝ} {a p q m₁ : ℕ} (S : (h.system early half u realized mixed z).Plan link a)

include law

theorem exterior_paint (classes : P.Classes G R Q (P.assignments G Q z₀) J γ s)
    (card : r + p = d + 2) (rd : r ≤ d)
    (low : 5 * η ≤ z.t) (scale : 4 * η ≤ z.t)
    (eps : S.eps = waiting w₀)
    (budget : TransferBudget L γ z₀ l η w₀ θ κ ν τ (waiting w₀ / 400) n₀ n d)
    (numbers : (h.system early half u realized mixed z).PathBudget link S γ L ν δ)
    (late : Kempe.Scale p d q m₁ (w₀^2) ν θ)
    (limits : BoundaryScale γ n d) (signs : SignScale γ s η κ δ d p)
    (small : (Real.log d)^2 ≤ Round.eighth d)
    (enough : 2 * Restore.allowance d + 2 * Round.eighth d ≤ γ*d/5)
    (ext : ∀ x ∈ X, P.exterior x)
    (size : ∀ U ∈ A, U.card ≤ 2*d)
    (per : ∀ U ∈ A, ∀ x ∈ X, degreeTo G U x ≤ (1-μ)*d) (hm : μ ≤ 1) (slack : 4*ν ≤ μ) :
    Nonempty (P.Painted G d X A μ) := by
  have budget' : TransferBudget L γ z₀ l η w₀ θ κ ν τ (S.eps / 400) n₀ n d := by
    rw [eps]
    exact budget
  obtain ⟨H,M,moved⟩ :=
    h.move early half u realized mixed z link law S classes rd budget'
  obtain ⟨P₀,pack,after,terminal⟩ :=
    h.switch_paths early half u realized mixed z link S classes rd low scale numbers moved
  obtain ⟨N,f,e,Z,full,balanced,old⟩ :=
    h.render_late moved after classes realized early.cover card rd small enough
      late eps.le ext size per hm slack
  have counts := h.final_counts moved after classes early half rd card limits signs terminal
    N full balanced
  exact ⟨counts.paint Z old⟩

end
end TotalColoring.Host.Parts.WalkInput
