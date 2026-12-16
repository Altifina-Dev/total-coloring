import MultiTransfer.Contact
import MultiTransfer.Exterior

/-! Each nonzero light contact needs an actual neighbor. Counting
those neighbors from either end bounds the incidence and support of
the contact tests independently of the order of the host. -/

namespace MultiTotal.First.Contacts

open Finset TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V Y : Type} {H : SimpleGraph V} [DecidableRel H.Adj] {d m : ℕ}
    {O : Finset V} {W : Finset (Finset V)} {z : ℝ}

private theorem neighbor_of_light (j : V ↪ Y) {θ : ℝ} (s : ↥W) {x : V} (hx : x ∈ O)
    (nz : light H d θ O W j s (j x) ≠ 0) : (s.val.filter (H.Adj x)).Nonempty := by
  by_contra empty
  rw [light_map H d θ O W j s hx] at nz
  simp [degreeTo, not_nonempty_iff_eq_empty.mp empty] at nz

variable [Fintype V] (hc : MultiTotal.First.Contacts H d z O W)
include hc

theorem light_incidence (j : V ↪ Y) (θ : ℝ) (y : Y) :
    (univ.filter fun s => light H d θ O W j s y ≠ 0).card ≤ d := by
  by_cases hy : y ∈ O.map j
  · obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    let B := univ.filter fun s => light H d θ O W j s (j x) ≠ 0
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      (B.card : ℝ) = ∑ _s ∈ B, (1:ℝ) := by simp
      _ ≤ ∑ s ∈ B, degreeTo H s.val x := sum_le_sum fun s hs =>
        Nat.one_le_cast.mpr (card_pos.mpr (neighbor_of_light j s hx (mem_filter.mp hs).2))
      _ ≤ ∑ s : ↥W, degreeTo H s.val x := sum_le_sum_of_subset_of_nonneg
        (subset_univ B) fun s _ _ => degreeTo_nonneg H s.val x
      _ ≤ d := (sum_attach W (fun s => degreeTo H s x)).trans_le (hc.row x)
  simp [fun s => light_off H d θ O W j s hy]

theorem light_support [Fintype Y] (j : V ↪ Y) (θ : ℝ)
    (size : ∀ s ∈ W, s.card ≤ m) (s : ↥W) :
    (univ.filter fun y => light H d θ O W j s y ≠ 0).card ≤ m*d := by
  let f (v : V) := (H.neighborFinset v).map j
  have sub : univ.filter (fun y => light H d θ O W j s y ≠ 0) ⊆ s.val.biUnion f := by
    intro y hy
    have nz := (mem_filter.mp hy).2
    have inO : y ∈ O.map j := by_contra fun h => nz (light_off H d θ O W j s h)
    obtain ⟨x,hx,rfl⟩ := mem_map.mp inO
    obtain ⟨v,hv⟩ := neighbor_of_light j s hx nz
    obtain ⟨inS,adj⟩ := mem_filter.mp hv
    exact mem_biUnion.mpr ⟨v,inS,mem_map.mpr ⟨x,(H.mem_neighborFinset v x).mpr adj.symm,rfl⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _v ∈ s.val, d := by
      refine sum_le_sum fun v _ => ?_
      simp only [f, card_map, SimpleGraph.card_neighborFinset_eq_degree]
      exact hc.degrees v
    _ = s.val.card * d := by simp
    _ ≤ m*d := Nat.mul_le_mul_right _ (size s.val s.property)

end
end MultiTotal.First.Contacts

namespace MultiTotal.Graph.Extraction

open Finset Selection
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ z a : ℝ} (X : G.Extraction D n N J α z a β γ)
    (c : Cutoffs N n)

theorem target_size
    (bounds : G.PadBounds (X.later.hostParts (X.later.tests c) X.bound X.positive X.first) N D) :
    ∀ s ∈ (X.later.absorb (X.later.tests c)).targets G D X.A, s.card ≤ (N+2)*D := by
  intro s hs
  rcases ((X.later.absorb (X.later.tests c)).mem_targets.mp hs) with old | ⟨i,_,rfl⟩
  · exact bounds.size (.inl ⟨s,old⟩)
  · exact bounds.size (.inr i)

end MultiTotal.Graph.Extraction
