import MultiBalance.Balanced
import MultiMain.EarlyColors

/-! Retain the full information from Theorem 5.2 on the same
union for which Theorem 5.3 permits a choice of weights. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I]
    (G : Graph V E) (P : Parts I V) {d N r : ℕ} (Q : G.PadGraphs P N d)
    {θ θ₁ γ η : ℝ} {X : K → Finset (G.PadVertex P N d)}
    {C F R : Finset (G.padHost P Q).EdgeType} {q l : G.PadVertex P N d → ℕ}

def BalancedEarly (F R : Finset (G.padHost P Q).EdgeType)
    (X : K → Finset (G.PadVertex P N d)) (r : ℕ) (γ η : ℝ) : Prop :=
  let B := G.padHost P Q
  let W := (univ : Finset B.EdgeType).filter fun e => e.isRight
  ∃ (C : Finset B.EdgeType) (J : SimpleGraph (G.PadVertex P N d)) (_ : DecidableRel J.Adj),
    Disjoint C (R ∪ F) ∧
    (∀ x y, J.Adj x y → NewPair (B.view univ) (side G P N d true) (side G P N d false) x y) ∧
    (∀ x, (J.degree x : ℝ) ≤ allowance d) ∧
    ∃ U : Fin r → Finset (↥C ⊕ J.edgeSet),
      let H := onHost G P Q C J
      (∀ j, H.Matching (U j)) ∧ (Pairwise fun i j => Disjoint (U i) (U j)) ∧
      (∀ x, (∑ j, ((H.star (U j ∩ virtualUse C W J) x).card : ℝ)) ≤
        (B.star W x).card - ((B.star (R ∩ W) x).card : ℝ) + allowance d) ∧
      (∀ x, (Round.missed H U x : ℝ) ≤ allowance d) ∧
      (∀ k, (∑ x ∈ X k, (Round.missed H U x : ℝ)) ≤ 9 * (X k).card + allowance d) ∧
      Totals G P Q (Round.missed H U) γ η ∧ Counts G P Q C J U γ η ∧
      ∀ w, WeightTest (live G P N d) w (Round.missed H U) d →
        ∃ A : (stripped G P Q C J U).Painting (Fin r), Recolored G P Q C J U A w η

theorem balance_early (ready : Ready N d) (bounds : G.PadBounds P N d)
    (reg : ∀ x, G.deg x = d) (host : ∀ v, (G.padHost P Q).deg v = d)
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (np : 0 < N) (gp : 0 < γ) (half : d ≤ 2*r) (scale : BalanceScale N d γ η)
    (early : EarlyColors G P Q F R X r γ η) :
    BalancedEarly G P Q F R X r γ η := by
  obtain ⟨C,J,dec,avoid,safe,deg,U,thin,dis,virt,pt,exc,tot,counts⟩ := early
  exact ⟨C,J,dec,avoid,safe,deg,U,thin,dis,virt,pt,exc,tot,counts,
    theorem_5_3 G P Q C J U pads safe thin dis ready bounds reg host np gp half scale tot counts⟩

end
end MultiTotal.Stage
