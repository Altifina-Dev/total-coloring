import MultiDivision.Parity
import MultiDivision.Boundary

/-! Any permitted balance test on the assembled graph is compatible
with the ordinary parity estimates on the original boundary graph. -/

namespace MultiTotal.Stage

open Holder Finset Graph TotalColoring.Host Protect Walk Bits Attach TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N r h j k p m : ℕ} (Q : G.PadGraphs P N d)
    [DecidableRel G.underlying.Adj]

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

def WithParity (small : I → Prop) (p r : ℕ) (θ scale ν : ℝ)
    (O : Finset V) (W : Finset (Finset V)) : Prop :=
  ∃ (Z : Fin r → Finset (H₀).EdgeType) (paint : ↥(X) → Option (Fin r))
    (J : Type) (_ : Fintype J) (U : J → Finset V),
    let D := translate G P Q (uncolored Z)
    let N' := G.spanning D
    (∀ l, ∃ i, Pick G P small d θ i ∧ U l = P.part i ∪ P.part (P.opposite i)) ∧
    (∀ i, Pick G P small d θ i → ∃ l, U l = P.part i ∪ P.part (P.opposite i)) ∧
    ∃ (B T : J → Type) (_ : ∀ i, Fintype (B i)) (_ : ∀ i, Fintype (T i))
      (loc : V → Option (Σ i, B i)) (sep : Separate N' loc) (K : ∀ i, Graph (B i) (T i)),
      (∀ i, part loc i = U i) ∧ stays loc = Odd.untouched U ∧
      (∀ i, Model (K i) p (N'.boundary (U i)).card (load N' loc i) (θ/100000)) ∧
      ∀ F : PairedParts (V ⊕ Σ i, B i), (∀ x ∈ O, ∀ R ∈ F.blocks, Sum.inl x ∉ R) →
        ∃ (M : (assemble N' loc sep K).Painting (Fin p))
          (A : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)) (f : ↥O → Fin r ⊕ Fin p),
          F.Ready M ∧ F.Balanced M ∧
          Joined G (G.keptEdges P) D (fun i => translate G P Q (Z i))
            G.underlying d scale ν O W (paint ∘ original G P N d) (expand M) A f ∧
          ParityBounds G P small d θ A

variable {G P Q} {pieces : I → Prop} {θ η t ε L κ ν scale σ δ β : ℝ}
    {O : Finset V} {W : Finset (Finset V)}

set_option maxHeartbeats 4200000 in
theorem Split.parity
    (input : Split G P Q pieces p j r h m θ η t ε L κ ν scale σ δ β O W)
    (out : ∀ x ∈ O, P.exterior x) (geo : G.SmallBounds P pieces d θ η)
    (large : Large p d N m j θ η t β) (pal : r+p = d+2)
    (tiny : 6*η ≤ θ/100000*(4*share j)) :
    WithParity G P Q pieces p r θ scale ν O W := by
  obtain ⟨K,inst,A,B,S,R,R',F,k,track,c,U,T,Z,paths,paint,_,done,_,rem,_,div⟩ := input
  obtain ⟨J,inst',D,picks,all,B',T',fin,fin',loc,sep,G',parts,stay,data,go⟩ := div
  refine ⟨Z,paint,J,inst',D,picks,all,B',T',fin,fin',loc,sep,G',parts,stay,data,?_⟩
  intro F' outside
  obtain ⟨M,f,ready,bal,_,ext⟩ := go F' outside
  obtain ⟨A',joined⟩ := join_labels G P Q done.matchings done.separate out
    (fun x hx c => (done.label _ (done.live x hx) c).mp) ext
  refine ⟨M,A',f,ready,bal,joined,parity_bounds pal all parts data M A' joined.fresh ?_⟩
  intro i sm fixed
  have budget := large.budget k c.setting.scale.lower c.first.high
  have test := ordinary_premises c rem geo track budget large.six pal tiny sm fixed
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at test
  exact ⟨⟨test.1,test.2.1,test.2.2.1⟩,test.2.2.2⟩

end
end MultiTotal.Stage
