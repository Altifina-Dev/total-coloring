import MultiStages.LayerChoice
import MultiStages.LiftNamesFirst
import MultiStages.NeighborhoodProjection
import MultiStages.NeighborhoodWeights

/-! Perform the second selection on an actual padded graph, using the
restricted reserve and working names of any single layer. The flag for
edges entering the undersized ordinary parts can be split among several
labels. Its discrepancy is at most six times the number of labels. -/

namespace MultiTotal.Protect.FirstData

open Finset Factor TotalColoring.Host TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I J B K U : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
    [Fintype B] [Fintype K] [Fintype U] {G : Graph V E} {d N p : ℕ} {θ θ₁ η : ℝ}
    (D : FirstData G I J B K d N p θ θ₁ η) (P : Parts U V) (Q : G.PadGraphs P N d)

def LayerPaid (W R : Finset (G.padHost P Q).EdgeType) (F : Finset E) (f : V → ℕ)
    (z : ℝ) :=
  let ι := (Function.Embedding.inl : V ↪ G.PadVertex P N d)
  ∃ A : ↥(D.high.map ι) → Finset (G.padHost P Q).EdgeType,
    Paid (G.padHost P Q) W R (G.liftNames P Q F) (D.high.map ι) (D.receivers.map ι)
      (fun i => (D.S i).map ι) (feeAt ι f) d z η A

theorem on_layer {F : Finset E} {f : V → ℕ} {τ : ℝ} {j k h : ℕ}
    (first : D.Protected F f)
    (choices : D.LayerChoices f (θ*(4*share j)) (6*(400/τ+4)))
    (ord : ∀ i, ∃ t, D.S i = P.part t ∧ P.opposite t = t)
    (union : ∀ y, y ∈ D.receivers ↔
      ∃ t, P.opposite t = t ∧ 2*(P.part t).card < d+2 ∧ y ∈ P.part t)
    (many : ∀ x ∈ D.high, θ*d ≤ G.edgeTo D.receivers x)
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (reg : ∀ y, (G.padHost P Q).deg y = d)
    {small : U → Prop}
    {lab : G.PadVertex P N d → (G.padHost P Q).EdgeType → PadClasses.Label τ}
    {R W : Finset (G.padHost P Q).EdgeType}
    (ref : (G.hostClasses P Q small).Refines τ d lab)
    (split : OnOriginal (G.padHost P Q) R W lab d (N*d) j k h) (hp : 0 < τ) :
    D.LayerPaid P Q W R F f (θ*(4*share j)) := by
  let ι := (Function.Embedding.inl : V ↪ G.PadVertex P N d)
  have ch := (first.lift_names P Q ord (feeAt ι f) (feeAt_orig ι f)).2.1
  refine choices ι (G.padHost P Q) W R (G.liftNames P Q F) reg split.sep.symm ch ?_
    (G.hostMarked_supply P Q small ref split hp union D.separate many)
  intro i x hx
  obtain ⟨t,eq,fix⟩ := ord i
  have far := D.out x hx i
  rw [eq] at far ⊢
  exact G.hostEdgeTo_entering P Q pads fix far

end
end MultiTotal.Protect.FirstData
