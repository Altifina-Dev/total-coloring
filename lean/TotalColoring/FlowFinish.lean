import TotalColoring.FlowLateSigns
import TotalColoring.FlowBoundaryLate
import TotalColoring.FlowOpenResult
import TotalColoring.FlowOpenPhysical

/-! Boundary and signed counts on the physical host after the
late colors have been added. -/

namespace TotalColoring.Host.Parts

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V I C : Type} [Fintype V] [Fintype I] [Fintype C] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℝ} {d : ℕ}

structure FinalCounts (Z : Oriented.System.Classes (P.physical G L d) C) : Prop where
  ordinary : ∀ i, P.opposite i = i → ∀ c, Z.count c (P.originalPart G L d i) ≤
    (P.load G i : ℝ) / d + (d:ℝ)^((19:ℝ)/20)
  all : ∀ i c, Z.count c (P.originalPart G L d i) ≤
    2*((P.load G i : ℝ) / d) + (d:ℝ)^((19:ℝ)/20)
  signed : P.Signed G Z

end
end TotalColoring.Host.Parts

namespace TotalColoring.Host.Parts

open Finset Oriented.System Selection Round
open scoped Classical
noncomputable section

variable {V I I₀ Z : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L τ₁ τ w θ K : ℝ} {d r n a : ℕ}
    {R : P.Rows G L d} {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {D : Oriented.System (Fin r) (P.liveZone G L d) n (τ₁ / d) τ}
    {X : Finset V} {A : Finset (Finset V)}
    {link : D.Link G X A (.inl : V ↪ P.Vertex G L d) w θ K}
    {S : D.Plan link a}
    {κ ν δ' δ b θ' ν' : ℝ}
    {H : Transfers (P.Vertex G L d) (Fin r)}
    {M next : Oriented.System.Classes (P.activeGraph G R) (Fin r)}
    {F : D.Zones b} {Y : I₀ → Finset (Site (P.Vertex G L d) (Fin r) n)}
    {weight : Z → P.Vertex G L d → ℝ} {K₀ : Trial (P.Vertex G L d) (Fin r) n → Prop}
    (moved : P.Moved G R B D link S κ ν δ' H M)
    (after : D.AfterSwitch link S F H Y (P.openPaths G L d r n) (P.openCount G L d r δ) M
      weight θ' ν' K₀ next)

variable {γ η s : ℝ} {N j p : ℕ} {Q : SimpleGraph (P.Vertex G L d)}
    [DecidableRel Q.Adj] {Tests : Finset (Finset (P.Vertex G L d))}
    {w₀ : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ}

include moved after in
theorem WalkInput.final_counts (h : P.WalkInput G R Q N j γ η)
    (classes : P.Classes G R Q Tests J γ s) (early : P.Early G R B w₀ γ s)
    (half : d ≤ 2*r) (rd : r ≤ d) (card : r + p = d + 2)
    (limits : BoundaryScale γ n d) (scale : SignScale γ s η κ δ d p)
    (terminal : ∀ i, P.opposite i ≠ i → ∀ c,
      let U := P.originalPart G L d i
      let W := P.originalPart G L d (P.opposite i)
      |next.discrepancy U W c - M.discrepancy U W c| ≤ (⌈P.width i / d⌉₊ : ℝ))
    (late : Oriented.System.Classes (next.restrict (P.physical G L d)).remainder (Fin p))
    (full : late.covers) (bal : Kempe.Balanced late (P.images G L d)) :
    P.FinalCounts G ((next.restrict (P.physical G L d)).join late) := by
  have limits' := h.boundary_after classes early moved after half rd limits
  refine ⟨limits'.join_ordinary late full bal card scale.low,
    limits'.join_all late full bal card scale.low,
    join_signed h.reg h.sizes _ late full bal card rd scale ?_ ?_⟩
  · intro i hi
    have eq := P.restrict_discrepancy G R next i hi
    simp only [eq]
    exact moved.open_discrepancy after early i hi
  · intro i hi c
    rw [P.restrict_discrepancy G R next i hi c]
    exact moved.open_single early i hi c (terminal i hi c)

end
end TotalColoring.Host.Parts
