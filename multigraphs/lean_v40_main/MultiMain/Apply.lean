import MultiMain.HostConditions
import MultiMain.HostLayout
import MultiMain.Choices
import MultiMain.FirstProperty
import MultiMain.PriorBounded

/-! The reserve and the working factor are fixed first. A single set of
original names protects all undersized parts in all layers. On each
layer the incidence conclusions use exactly its own replacement edges. -/

namespace MultiTotal.Protect

open Finset Graph Factor TotalColoring.Host TotalColoring.Reserve TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    {G : Graph V E} {P : Parts I V} {d N p j : ℕ} {Q : G.PadGraphs P N d}
    {X : K → Finset (G.PadVertex P N d)} {θ θ₁ η β τ : ℝ}
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    {small : I → Prop}
    {lab : G.PadVertex P N d → (G.padHost P Q).EdgeType → PadClasses.Label τ}
    (prior : Prior (G.padHost P Q) (G.padEmbed P N d) lab N d j β) [NeZero d]

def Modified (X : K → Finset (G.PadVertex P N d)) (θ θ₁ η : ℝ) : Prop :=
  let ι := orig G P N d
  let H := (high P d G θ).map ι
  ∃ (F : Finset E) (f : V → ℕ) (A : Bool → ↥H → Finset (G.padHost P Q).EdgeType),
    prior.Realized (G.liftNames P Q F) H ((receivers P d).map ι)
      (fun i => (pieces P d i).map ι) (feeAt ι f) θ θ₁ (4*share j) η
      (G.pruneLayout pads) (regionNeighbors G P Q) (padSet (G.padEmbed P N d)) X
      (fun i => P.opposite i ≠ i) A ∧
    ∀ i, FirstProperty G P Q F (prior.reserve i) (prior.reserve i \ incoming H (A i))
      j prior.k (θ*(4*share j))

theorem modify (r : Ready d N j p θ θ₁ η β τ) (s : Setting G P Q X p θ₁ η)
    (mu : (G.padHost P Q).mu ≤ 2) (ref : (G.hostClasses P Q small).Refines τ d lab)
    (away : ∀ k, ∀ x ∈ X k, x ∉ (G.pruneLayout pads).short) :
    Modified pads prior X θ θ₁ η := by
  obtain ⟨F,f,fd,extra,layers⟩ := r.select s
  have ord : ∀ i, ∃ t, (s.tests θ).S i = P.part t ∧ P.opposite t = t :=
    fun i => ⟨i.val,rfl,i.property.1⟩
  have many : ∀ x ∈ (s.tests θ).high, θ*d ≤ G.edgeTo (s.tests θ).receivers x :=
    fun _ hx => (mem_filter.mp hx).2
  have pick (i : Bool) := (s.tests θ).on_layer P Q fd layers ord (receivers_iff P d)
    many pads s.host ref (prior.original i) r.pos
  have layout := host_layout G P Q pads (high P d G θ) F
  have c := host_conditions pads fd extra away
  have b := prior.restore (fun i => pick i) r.scale r.positive r.upper r.bp r.hj le_rfl
    r.trim mu layout
    (fun i => G.working_receivers P Q pads (prior.original i) r.hj r.trim r.budget)
    c r.en r.es (r.budget.trans (half_le_self (Nat.cast_nonneg d)))
  obtain ⟨A,t⟩ := b
  exact ⟨F,f,A,t,fun i => first_property fd (prior.original i) (t.paid i) r.positive r.upper⟩

end
end MultiTotal.Protect
