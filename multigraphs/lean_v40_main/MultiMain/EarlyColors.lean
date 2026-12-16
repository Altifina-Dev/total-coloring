import MultiMain.TallyFinal
import MultiMain.VirtualUse
import MultiMain.Controlled

/-! Assertions two through four of Theorem 5.2 on the original
vertex set. Old names have type C, a subset of the host names
disjoint from the final reserve and protection. Fresh names are the
edges of a simple graph between the paired padding sides. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r : ℕ} (Q : G.PadGraphs P N d)
    {θ θ₁ γ η : ℝ} {X : K → Finset (G.PadVertex P N d)}
    {C F R : Finset (G.padHost P Q).EdgeType} {q l : G.PadVertex P N d → ℕ}

def EarlyColors (F R : Finset (G.padHost P Q).EdgeType)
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
      Totals G P Q (Round.missed H U) γ η ∧ Counts G P Q C J U γ η

set_option maxHeartbeats 1000000 in
theorem finish_colors (rdy : TotalColoring.Host.Ready N d)
    (bounds : G.PadBounds P N d) (geom : G.Geometry P N d θ₁ η) (es : η ≤ 1)
    (reg : ∀ x, G.deg x = d) (host : ∀ v, (G.padHost P Q).deg v = d)
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (size : ∀ k, (X k).card ≤ d)
    (ns : NeighborScale d N θ γ) (ds : DifferenceScale d N γ)
    (np : 2 ≤ N) (gp : 0 < γ) (gl : γ ≤ 1) (ng : 8 ≤ (N:ℝ)*γ)
    (tiny : 4*θ+13*θ₁ < 1/(N:ℝ)) (small : 24*η/(θ*γ) ≤ 1/(N:ℝ))
    (cost : Bounds q d N θ θ₁ γ η (regionNeighbors G P Q) (padSet (G.padEmbed P N d)) X
      (fun i => P.opposite i ≠ i))
    (loss : InitialCosts G P Q l) (rd : r ≤ d)
    (colors : Controlled (G.padHost P Q) C (R ∪ F) (families G P Q X)
      (side G P N d true) (side G P N d false) (fun i => density G P d i.val)
      q l X d N r γ) :
    EarlyColors G P Q F R X r γ η := by
  obtain ⟨avoid,T,n,M,b,w,sub,_,steps,o,hq,J,dec,safe,deg,U,thin,dis,_,miss,point,exc⟩ := colors
  have tot := final_tests G P Q rdy bounds geom es reg host size ns ds np gp gl ng tiny small
    cost loss rd steps sub o hq
  rw [← funext miss] at tot
  refine ⟨C,J,dec,avoid,safe,deg,U,thin,dis,?_,point,exc,tot,?_⟩
  · let W := (univ : Finset (G.padHost P Q).EdgeType).filter fun e => e.isRight
    intro x
    refine le_trans (le_of_eq ?_) (virtual_use_union (G.padHost P Q) W
      (C := C) (R := R) (F := F) (J := J) (M := U) (d := d) avoid deg dis x)
    refine sum_congr rfl fun j _ => ?_
    apply congrArg (fun S => (((onHost G P Q C J).star S x).card : ℝ))
    ext e
    simp only [mem_inter,W]
  · exact final_counts G P Q C J U rdy bounds reg gp gl rd pads safe thin dis tot

end
end MultiTotal.Stage
