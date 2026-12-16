import MultiDivision.Joint
import MultiSide.Layout
import MultiSide.Divide
import MultiSide.Estimates

/-! Exterior colors, the ordinary parity test and the estimates on
both kinds of parts hold for one initial painting of the kept edges. -/

namespace MultiTotal.Stage

open Holder Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor Bits Attach
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

variable {pieces : I → Prop}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable [DecidableRel G.underlying.Adj]

open TotalColoring.Oriented

def Together (pieces : I → Prop) (p j r h m : ℕ) (θ η t ε L κ ν scale σ δ : ℝ)
    (O : Finset V) (W : Finset (Finset V)) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    Tracks G P Q pieces j θ R ∧
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    ∃ (U : Fin r → Finset (H).EdgeType)
      (T Z : Fin r → Finset (↥((H).inside (X)))) (paths : System.Trial (↥(X)) (Fin r) m → Prop)
      (paint : ↥(X) → Option (Fin r)),
      let U₁ := fun i => narrow (H) (X) (U i)
      Joint G P Q (X) A B S Y (G.liftNames P Q F) R' r h k (4*share j) η L U ∧
      Walk.Painted (H₀) (narrow (H) (X) R') (narrow (H) (X) (G.liftNames P Q F))
        U₁ T Z S A B k G.underlying O W (original G P N d) (testPart G P N d)
        d scale δ ((σ^2)^2) ν paths paint ∧
      Walk.SiteCounts (H₀) U₁ Z (testPart G P N d) m d ∧
      Remaining G P Q A B S R F Z paint p η κ δ ∧
      ∃ (M : (G.spanning (translate G P Q (uncolored Z))).Painting (Fin p))
        (A' : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p))
        (f : ↥O → Fin r ⊕ Fin p),
        Joined G (G.keptEdges P) (translate G P Q (uncolored Z))
          (fun i => translate G P Q (Z i)) G.underlying d scale ν O W
          (paint ∘ original G P N d) M A' f ∧
        ParityBounds G P pieces d θ A' ∧
        Side.Estimates P (Pick G P pieces d θ) M (θ/100000) (Side.limit d (4*share j) η)

variable {G P Q} {p m : ℕ} {ε κ ν scale σ δ β : ℝ} {O : Finset V} {W : Finset (Finset V)}

set_option maxHeartbeats 6000000 in
theorem Completed.together {b n : ℕ}
    (input : Completed G P Q pieces p j r h m θ η t ε L κ ν scale σ δ β O W)
    (hd : 0 < d) (hc : First.Contacts G.underlying d σ O W)
    (out : ∀ x ∈ O, P.exterior x) (size : ∀ T ∈ W, T.card ≤ 2*d)
    (params : TotalColoring.Kempe.Scale p d b n (σ^2) ν scale)
    (nonempty : ∀ i, (P.part i).Nonempty)
    (geo : G.SmallBounds P pieces d θ η)
    (large : Large p d N m j θ η t β) (pal : r+p = d+2)
    (short : 400*θ < 4*share j) (cost : κ + 4*δ ≤ (4*share j)/10000)
    (tiny : 6*η ≤ θ/100000*(4*share j)) :
    Together G P Q pieces p j r h m θ η t ε L κ ν scale σ δ O W := by
  obtain ⟨K,inst,A,B,S,R,R',F,k,track,c,U,T,Z,paths,paint,ok,done,changes,rem,res⟩ := input
  have budget := large.budget k c.setting.scale.lower c.first.high
  obtain ⟨J,inst',i,picks,all,B',T',fin,fin',loc,sep,G',placed,⟨M⟩⟩ :=
    res.layout geo track budget c rem done.matchings done.separate
      ((Nat.add_comm _ _).trans pal) short large.six large.tail cost
  let kept (a) := ¬ Pick G P pieces d θ a
  have compat (a) (ha : kept a) : kept (P.opposite a) := by
    intro hp
    have hh := hp.opposite geo
    rw [P.inv] at hh
    exact ha hh
  have off (a) (ha : kept a) (x) (hx : x ∈ P.part a) : loc x = none := by
    apply (mem_stays loc).mp
    rw [placed.stays]
    simp only [Odd.untouched,mem_filter,mem_univ,true_and]
    intro l hl
    rcases mem_union.mp hl with first|second
    · exact ha ((P.unique first hx) ▸ picks l)
    · exact ha ((P.unique second hx) ▸ (picks l).opposite geo)
  have exterior (x) (hx : x ∈ O) (l : J) : x ∉ selectedCore P (i l) :=
    fun mem => (not_or.mpr ⟨out x hx (i l),out x hx (P.opposite (i l))⟩) (mem_union.mp mem)
  have two (x) (hx : x ∈ O) (free : paint (original G P N d x) = none) :
      (G.spanning (translate G P Q (uncolored Z))).deg x + 2 = p := by
    rw [G.spanning_deg,translate_exterior G P Q _ (out x hx)]
    have deg := rem.degree _ (done.live x hx)
    simp only [free,ite_true] at deg
    omega
  obtain ⟨D,N',f,old,bal,ext,checks⟩ :=
    done.divide_sides hd hc size params placed M P nonempty kept compat out exterior two
  obtain ⟨A',joined⟩ := join_labels G P Q done.matchings done.separate out
    (fun x hx c => (done.label _ (done.live x hx) c).mp) ext
  refine ⟨K,inst,A,B,S,R,R',F,k,track,c,U,T,Z,paths,paint,ok,done,changes,rem,
    expand N',A',f,joined,?_,?_⟩
  · refine parity_bounds pal all placed.parts placed.model N' A' joined.fresh ?_
    intro a sm fixed
    have test := ordinary_premises c rem geo track budget large.six pal tiny sm fixed
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at test
    exact ⟨⟨test.1,test.2.1,test.2.2.1⟩,test.2.2.2⟩
  · exact Side.estimates P nonempty (Pick G P pieces d θ)
      (fun _ hp => hp.opposite geo) i all N' bal off old checks

end
end MultiTotal.Stage
