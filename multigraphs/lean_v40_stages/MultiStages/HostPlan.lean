import MultiStages.HostChoice
import MultiStages.Parity

/-! The two selections on the actual padded host, including odd degree.
The input is the regular host and split from Graph.prepare_factors and
the geometric data for the original vertex tests. -/

namespace MultiTotal.Protect

open Finset Factor TotalColoring.Host TotalColoring.Reserve
open scoped Classical
noncomputable section

theorem protect_split (N p j : ℕ) (hp : 1 ≤ p) {θ θ₁ β γ τ : ℝ}
    (tp : 0 < θ) (ts : θ ≤ 1) (up : 0 < θ₁) (us : θ₁ ≤ 1)
    (zs : θ*(4*share j) ≤ 1) (bp : 0 < β) (gp : 0 < γ) (pos : 0 < τ) :
    let z := θ*(4*share j)
    let a := 6*(400/τ+4)
    ∃ D₀ : ℕ, ∀ d ≥ D₀, FeeScale d N θ θ₁ z β γ a ∧
      ∀ {V E I J B K U : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
        [Fintype B] [Fintype K] [Fintype U] {G : Graph V E} {η : ℝ}
        (D : FirstData G I J B K d N p θ θ₁ η) (P : Parts U V) (Q : G.PadGraphs P N d)
        (small : U → Prop)
        (lab : G.PadVertex P N d → (G.padHost P Q).EdgeType → PadClasses.Label τ),
      η ≤ 1 →
      (∀ i, ∃ t, D.S i = P.part t ∧ P.opposite t = t) →
      (∀ y, y ∈ D.receivers ↔
        ∃ t, P.opposite t = t ∧ 2*(P.part t).card < d+2 ∧ y ∈ P.part t) →
      (∀ x ∈ D.high, θ*d ≤ G.edgeTo D.receivers x) →
      (∀ i, PadSpec N d (G.padDemand P N d i) (Q i)) →
      (∀ y, (G.padHost P Q).deg y = d) →
      (G.hostClasses P Q small).Refines τ d lab →
      (G.padHost P Q).PadSplit (G.padEmbed P N d) lab N d j β →
      ∃ F : Finset E, ∃ f : V → ℕ,
      let ι := (Function.Embedding.inl : V ↪ G.PadVertex P N d)
      D.Protected F f ∧ F ⊆ G.keptEdges P ∧
        PaidSplit (G.padHost P Q) (G.padEmbed P N d) lab N d j β
          (G.liftNames P Q F) (D.high.map ι) (D.receivers.map ι) (fun i => (D.S i).map ι)
          (feeAt ι f) z η := by
  have zp : 0 < θ*(4*share j) := by unfold share; positivity
  have ha : 6 ≤ 6*(400/τ+4) := by linarith [show (0:ℝ) ≤ 400/τ by positivity]
  obtain ⟨D₀,go⟩ := protect_layers N p hp tp ts up us zp zs bp gp _ ha
  refine ⟨D₀,?_⟩
  intro d hd
  obtain ⟨scale,choose⟩ := go d hd
  refine ⟨scale,?_⟩
  intro V E I J B K U _ _ _ _ _ _ _ G η D P Q small lab es ord union many pads reg ref split
  obtain ⟨F,f,first,layers⟩ := choose D es
  refine ⟨F,f,first,first.kept P ord,?_⟩
  exact paid_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ split fun _ _ _ _ copy =>
    D.on_layer P Q first layers ord union many pads reg ref copy pos

end
end MultiTotal.Protect
