import TotalColoring.FlowRemainder
import TotalColoring.FlowPathBudget
import TotalColoring.FreshPaint

/-! The retained switches supply the degree condition in Vizing's
theorem. The late stage returns a painting and exactly the physical
matching classes used for its boundary counts. -/

namespace TotalColoring.Host.Parts

open Finset Oriented.System Selection Round Extraction
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L τ₁ τ w θ K : ℝ} {d r n a : ℕ}
    {R : P.Rows G L d} {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {D : Oriented.System (Fin r) (P.liveZone G L d) n (τ₁ / d) τ}
    {X : Finset V} {A : Finset (Finset V)}
    {link : D.Link G X A (.inl : V ↪ P.Vertex G L d) w θ K}
    {S : D.Plan link a}
    {κ ν δ' δ b : ℝ}
    {H : Transfers (P.Vertex G L d) (Fin r)}
    {M next : Oriented.System.Classes (P.activeGraph G R) (Fin r)}
    {F : D.Zones b}
    {K₀ : Trial (P.Vertex G L d) (Fin r) n → Prop}
    (moved : P.Moved G R B D link S κ ν δ' H M)
    (after : D.AfterSwitch link S F H
      (Oriented.System.tests (Fin r) n (.inl : V ↪ P.Vertex G L d) X G (constraint G d θ X A))
      (P.openPaths G L d r n) (P.openCount G L d r δ) M
      link.weight θ ν K₀ next)

variable {γ η s β μ : ℝ} {N j p q m : ℕ} {Q : SimpleGraph (P.Vertex G L d)}
    [DecidableRel Q.Adj] {Tests : Finset (Finset (P.Vertex G L d))}

omit [Fintype V] [Fintype I] in
theorem physical_active (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : P.Rows G L d) : P.physical G L d ≤ P.activeGraph G R := by
  intro u v edge
  obtain ⟨x,y,h,rfl,rfl⟩ := (SimpleGraph.map_adj (.inl : V ↪ P.Vertex G L d) _ _ _).mp edge
  exact (P.strip_original G _ x y).mpr ((P.original_adj G R _ _).mpr h)

include moved after in
theorem WalkInput.render_late (h : P.WalkInput G R Q N j γ η)
    (classes : P.Classes G R Q Tests J γ s) (real : P.Realized G R β)
    (cover : B.covers) (card : r + p = d + 2) (rd : r ≤ d)
    (small : (Real.log d)^2 ≤ eighth d)
    (enough : 2 * Restore.allowance d + 2 * eighth d ≤ γ*d/5)
    (scale : Kempe.Scale p d q m (w^2) ν θ) (eps : S.eps ≤ (w^2)^2)
    (ext : ∀ x ∈ X, P.exterior x)
    (size : ∀ U ∈ A, U.card ≤ 2*d)
    (per : ∀ U ∈ A, ∀ x ∈ X, degreeTo G U x ≤ (1-μ)*d) (hm : μ ≤ 1) (slack : 4*ν ≤ μ) :
    let E := next.restrict (P.physical G L d)
    ∃ (N : Oriented.System.Classes E.remainder (Fin p)) (f : ↥X → Fin r ⊕ Fin p)
      (e : Fin r ⊕ Fin p ≃ Fin (d+2))
      (Z : Rendering G (P.keep G) (.inl : V ↪ P.Vertex G L d) (E.join N) X f e),
      N.covers ∧ Kempe.Balanced N (P.familyImage (.inl : V ↪ P.Vertex G L d)) ∧
      ∀ U ∈ A, ∀ c, ((U.filter fun v => Z.paint.adjacentColor v c).card : ℝ) ≤
        (1 - μ/2)*d := by
  let incl : V ↪ P.Vertex G L d := .inl
  have reg (x) (hx : x ∈ P.liveZone G L d) : (P.activeGraph G R).degree x = d :=
    (P.strip_live_degree G R (P.host G R) le_rfl x hx).trans (real.regular x)
  obtain ⟨N,f,e,Z,full,balanced,_,_,good⟩ :=
    after.render (P.keep G) (fun _ _ edge => edge.1) (P.physical_active G R)
      (fun x hx y edge => P.physical_at G R (ext x hx) y edge.1) reg
      (by rw [Fintype.card_fin]; exact card)
      (h.remaining_degree classes real cover moved after card rd small enough)
      scale eps (P.familyImage incl) (P.image_disjoint incl)
      (fun x hx => P.image_exterior incl (ext x hx)) size link.weight_nn link.weight_match
      per hm slack
  exact ⟨N,f,e,Z,full,balanced,good⟩

end
end TotalColoring.Host.Parts
