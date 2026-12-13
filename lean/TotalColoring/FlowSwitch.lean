import TotalColoring.FlowPathBudget
import TotalColoring.FlowOpen
import TotalColoring.FlowAbsent
import TotalColoring.FlowMove
import TotalColoring.FlowZonesMask
import TotalColoring.RouteHostSupport

/-! Composition of the simultaneous transfers with the subsequent
selection in all colors. The second switch uses the original walk
system and excludes the already chosen transfers. -/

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

variable {κ ν δ : ℝ} {a : ℕ} (S : (h.system early half u realized mixed z).Plan link a)

theorem switch_paths (classes : P.Classes G R Q (P.assignments G Q z₀) J γ s) (rd : r ≤ d)
    (low : 5 * η ≤ z.t) (scale : 4 * η ≤ z.t)
    (numbers : (h.system early half u realized mixed z).PathBudget link S γ L ν δ)
    {H : Transfers (P.Vertex G L d) (Fin r)}
    {M : Oriented.System.Classes (P.activeGraph G R) (Fin r)}
    (moved : P.Moved G R B (h.system early half u realized mixed z) link S κ ν (S.eps / 400) H M) :
    let D := h.system early half u realized mixed z
    let F := h.zones early half u realized mixed z scale
    let Y := Oriented.System.tests (Fin r) n (.inl : V ↪ P.Vertex G L d) X G
      (constraint G d θ X A)
    ∃ (P₀ : Trial (P.Vertex G L d) (Fin r) n → Prop) (Z₀ : D.Pack H P₀),
      D.AfterSwitch link S F H Y (P.openPaths G L d r n) (P.openCount G L d r δ) M
        link.weight θ ν P₀ (Z₀.switched moved.mat) ∧
      ∀ i, P.opposite i ≠ i → ∀ c,
        let U := P.originalPart G L d i
        let W := P.originalPart G L d (P.opposite i)
        |(Z₀.switched moved.mat).discrepancy U W c - M.discrepancy U W c| ≤
          (⌈P.width i / d⌉₊ : ℝ) := by
  intro D F Y
  have count : Fintype.card (Fin r) ≤ d := by simpa using rd
  have support := h.rowSupport early half u realized mixed z
  have screen := D.screen link S numbers.tp count rfl numbers.scale numbers.screen
    (h.zones_pos early half u realized mixed z)
    (h.absent_bound early half u realized mixed z classes)
  have opens := h.open_tests early half u realized mixed z link S rd support low numbers.openCost
  obtain ⟨P₀,Z₀,after,terminal⟩ :=
    D.choose_paths link S F H (P.openPaths G L d r n) (P.openCount G L d r δ) M moved.mat
      numbers.timed numbers.tp count screen (h.zones_roots early half u realized mixed z scale)
      (h.zones_size early half u realized mixed z scale)
      (h.zones_mask early half u realized mixed z scale rd numbers.big)
      (by rw [Fintype.card_fin]; exact moved.loss) numbers.mean numbers.contact support
      numbers.numbers (by rw [Fintype.card_fin]; exact opens) moved.pre moved.previous
  exact ⟨P₀,Z₀,after,fun i hi =>
    h.zones_discrepancy early half u realized mixed z scale Z₀ moved.mat terminal i hi
      (moved.balanced i hi)⟩

end
end TotalColoring.Host.Parts.WalkInput
