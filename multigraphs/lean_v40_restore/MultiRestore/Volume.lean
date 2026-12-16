import MultiMain.StageMeans

/-! A directed test counts each incident edge name separately.
Its total weight is bounded by the degree sum on the receiving set. -/

namespace MultiTotal.Restore

open Finset Stage
open scoped Classical
noncomputable section

variable {V E : Type} (G : Graph V E) (D : Finset E)

private theorem toward_iff (x y : V) (e : E) :
    e ∈ toward G D x y ↔ e ∈ D ∧ x ≠ y ∧ G.Inc x e ∧ G.Inc y e := by
  rw [toward,mem_filter,G.mem_star]
  constructor
  · rintro ⟨⟨he,hx⟩,rfl⟩
    obtain ⟨ne,hy⟩ := G.other_spec hx
    exact ⟨he,ne,hx,hy⟩
  · rintro ⟨he,ne,hx,hy⟩
    exact ⟨⟨he,hx⟩,opposite_eq hx hy ne.symm⟩

theorem toward_symm (x y : V) : toward G D x y = toward G D y x := by
  ext e
  rw [toward_iff,toward_iff]
  exact and_congr Iff.rfl (and_congr ne_comm and_comm)

theorem toward_volume [Fintype V] (y : V) :
    (∑ x, (toward G D x y).card) = (G.star D y).card := by
  have maps : (↑(G.star D y) : Set E).MapsTo (G.other y) ↑(univ : Finset V) :=
    fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise maps]
  exact sum_congr rfl fun x _ => congrArg card (toward_symm G D x y)

def incomingWeight (Y : Finset V) (x : V) : ℕ := ∑ y ∈ Y, (toward G D x y).card

theorem incoming_volume [Fintype V] (Y R : Finset V) :
    (∑ x ∈ R, incomingWeight G D Y x) ≤ ∑ y ∈ Y, (G.star D y).card := by
  unfold incomingWeight
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [← toward_volume]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ R) fun _ _ _ => Nat.zero_le _

theorem incoming_le (Y : Finset V) (x : V) :
    incomingWeight G D Y x ≤ (G.star D x).card := by
  have dis : (Y : Set V).PairwiseDisjoint (toward G D x) := by
    intro y _ z _ ne
    refine disjoint_left.mpr fun e hy hz => ne ?_
    exact (mem_filter.mp hy).2.symm.trans (mem_filter.mp hz).2
  rw [incomingWeight,← card_biUnion dis]
  apply card_le_card
  intro e he
  obtain ⟨_,_,hit⟩ := mem_biUnion.mp he
  exact (mem_filter.mp hit).1

theorem toward_bundle [Fintype E] [DecidableEq E] (x y : V) :
    toward G D x y = G.bundle x y ∩ D := by
  ext e
  rw [toward_iff,mem_inter,Graph.bundle,mem_filter,and_iff_right (mem_univ _),and_comm]

theorem incoming_mult [Fintype E] [DecidableEq E] (Y R : Finset V) {μ : ℕ}
    (reg : Y ⊆ R) (mult : ∀ x ∈ R, ∀ y ∈ R, (G.bundle x y ∩ D).card ≤ μ)
    (x : V) (hx : x ∈ R) : incomingWeight G D Y x ≤ μ * Y.card := by
  unfold incomingWeight
  calc
    _ ≤ ∑ _y ∈ Y, μ := sum_le_sum fun y hy => by
      rw [toward_bundle]
      exact mult x hx y (reg hy)
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

end
end MultiTotal.Restore
