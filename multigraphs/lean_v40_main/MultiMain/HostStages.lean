import MultiMain.ActualInput
import MultiMain.Controlled
import MultiMain.Returned
import MultiMain.SharpProtection

/-! The matching construction on the actual padded host. The initial
reserve is fixed before the exceptional tests. The reserve that
remains, the protected names and all the miss estimates refer to
one common family of disjoint matchings. -/

namespace MultiTotal.Protect

open Finset Graph Stage TotalColoring.Host TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    {G : Graph V E} {P : Parts I V} {d N p j u r s : ℕ} {Q : G.PadGraphs P N d}
    {X : K → Finset (G.PadVertex P N d)} {θ θ₁ η β τ : ℝ}
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    {lab : G.PadVertex P N d → (G.padHost P Q).EdgeType → PadClasses.Label τ}
    (prior : Prior (G.padHost P Q) (G.padEmbed P N d) lab N d j β) [NeZero d]

def EarlyHost (X : K → Finset (G.PadVertex P N d)) (θ θ₁ η : ℝ) (r : ℕ) : Prop :=
  let ι := orig G P N d
  let H := (high P d G θ).map ι
  let J := G.padHost P Q
  ∃ (F : Finset E) (f : V → ℕ) (A : Bool → ↥H → Finset (G.padHost P Q).EdgeType),
    prior.Staged (G.liftNames P Q F) H ((receivers P d).map ι)
      (fun i => (pieces P d i).map ι) (feeAt ι f) θ θ₁ (4*share j) η
      (G.pruneLayout pads) (regionNeighbors G P Q) (padSet (G.padEmbed P N d)) X
      (fun i => P.opposite i ≠ i) A (families G P Q X)
      (side G P N d true) (side G P N d false) (fun i => density G P d i.val) r ∧
    ∀ i, let R' := prior.reserve i \ incoming H (A i)
         FirstProperty G P Q F (prior.reserve i) R' j prior.k (θ*(4*share j)) ∧
         ∃ (C : Finset J.EdgeType) (q l : G.PadVertex P N d → ℕ),
           Bounds q d N θ θ₁ (4*share j) η (regionNeighbors G P Q)
             (padSet (G.padEmbed P N d)) X (fun i => P.opposite i ≠ i) ∧
           (∀ x, (q x : ℝ) ≤ 200 * ((Real.log d)^2 / (θ*(4*share j)))) ∧
           (∀ x, l x ≤ 1) ∧
           ((∀ x, l x = 0) ∨ ∃ A' B' Y', J.PadDeletion (G.padEmbed P N d) N d A' B' Y' ∧
             ∀ x, x ∉ Y' → l x = 0) ∧
           Controlled J C (R' ∪ G.liftNames P Q F) (families G P Q X)
             (side G P N d true) (side G P N d false) (fun i => density G P d i.val)
             q l X d N r (4*share j)

theorem run_host (modif : Modified pads prior X θ θ₁ η)
    (sch : Schedule d N u (p+3+3) θ (4*share j) β) (tp : 0 < θ)
    (late : 4*share j*d ≤ s) (split : r + s = d + 2) (rd : r ≤ d)
    (hd : 2 ≤ d) (ready : TotalColoring.Host.Ready N d)
    (bounds : G.PadBounds P N d) (geom : G.Geometry P N d θ₁ η) (small : η ≤ 1)
    (reg : ∀ x, G.deg x = d) (host : ∀ v, (G.padHost P Q).deg v = d)
    (mu : (G.padHost P Q).mu ≤ 2) (size : ∀ k, (X k).card ≤ d)
    (few : ∀ x, (univ.filter fun k => x ∈ X k).card ≤ d^p) :
    EarlyHost pads prior X θ θ₁ η r := by
  obtain ⟨F,f,A,ok,first⟩ := modif
  have info := actual_input G P Q X hd ready bounds geom small reg pads host mu size few
  have staged := ok.stages sch late split hd host mu info
  refine ⟨F,f,A,staged,?_⟩
  intro i
  obtain ⟨C,q,l,paid,cap,one,loss,cols⟩ := staged.original i
  exact ⟨first i,C,q,l,paid,cap,one,loss,cols.control sch tp (by unfold share; positivity)
    rd cap one X (family_x G P Q X) paid.exceptional⟩

end
end MultiTotal.Protect
