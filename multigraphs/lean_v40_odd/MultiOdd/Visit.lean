import MultiOdd.Charge
import MultiOdd.Split
import MultiOdd.Bundle

/-! A group met by a vertex set either pays enough by itself,
meets the set in a single representative, or has every
representative in the set. -/

namespace MultiTotal.Odd

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E) (p : ℕ)

structure Visit (θ : ℝ) (U S : Finset V) : Prop where
  basic : 0.88*(p:ℝ) ≤ charge G p U S
  shortfall : charge G p U S < p →
    (∃ x, U ∩ S = {x} ∧ ((G.star (G.inside U) x).card:ℝ) ≤ p/50) ∨
    ((1-4*θ)*p ≤ charge G p U S ∧ (p:ℝ)/50 ≤ (G.boundary S).card ∧
      (U ⊆ S → G.boundary S ⊆ G.boundary U))

variable {U S : Finset V} {θ : ℝ} {x : V}

theorem isolated_bound (hit : U ∩ S = {x}) :
    (G.star (G.inside U) x) ⊆ G.star (G.boundary S) x := by
  intro e he
  rw [G.mem_star] at he ⊢
  obtain ⟨he,hx⟩ := he
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hx⟩
  have a : G.a e ∈ S ↔ G.a e = x := by
    have hu := (mem_filter.mp he).2.1
    rw [← mem_singleton,← hit,mem_inter,and_iff_right hu]
  have b : G.b e ∈ S ↔ G.b e = x := by
    have hu := (mem_filter.mp he).2.2
    rw [← mem_singleton,← hit,mem_inter,and_iff_right hu]
  rw [a,b]
  unfold Graph.Inc at hx
  have ne := G.ne e
  grind

theorem one_visit (x : V) (met : (U ∩ {x}).Nonempty)
    (low : (G.deg x:ℝ) ≤ p/50) : Visit G p θ U {x} := by
  have hx : U ∩ {x} = {x} := by
    obtain ⟨v,hv⟩ := met
    obtain ⟨hu,he⟩ := mem_inter.mp hv
    obtain rfl := mem_singleton.mp he
    exact inter_eq_right.mpr (singleton_subset_iff.mpr hu)
  constructor
  · rw [charge,hx,sum_singleton,slack]
    linarith only [low,Nat.cast_nonneg (α := ℝ) p,
      Nat.cast_nonneg (α := ℝ) (G.boundary U ∩ G.inside {x}).card]
  · intro _
    refine Or.inl ⟨x,hx,le_trans ?_ low⟩
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (subset_univ _)))

variable {C : Type} [Fintype C] (f : C ↪ V) {y : V}

theorem present_one (group : S = insert y (univ.map f)) (out : y ∉ U)
    (one : (present f U).card = 1) : ∃ x, U ∩ S = {f x} := by
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  refine ⟨x,?_⟩
  have eq : U ∩ S = (present f U).map f := by
    ext v
    rw [mem_inter,group,mem_insert,mem_map]
    simp only [present,mem_map,mem_filter,mem_univ,true_and]
    grind
  rw [eq,hx,map_singleton]

theorem present_full (group : S = insert y (univ.map f)) (closed : G.star univ y ⊆ G.inside S)
    (full : Fintype.card C - (present f U).card = 0) (sub : U ⊆ S) :
    G.boundary S ⊆ G.boundary U := by
  have all : present f U = univ := eq_univ_of_card (present f U) (by
    have := card_le_univ (present f U)
    omega)
  intro e he
  have n : ¬ G.Inc y e := fun h =>
    (mem_filter.mp he).2 (iff_of_true (mem_filter.mp (closed
      ((G.mem_star).mpr ⟨mem_univ _,h⟩))).2.1 (mem_filter.mp (closed
      ((G.mem_star).mpr ⟨mem_univ _,h⟩))).2.2)
  have iff (v : V) (ne : y ≠ v) : v ∈ U ↔ v ∈ S := by
    refine ⟨fun h => sub h,fun h => ?_⟩
    rw [group,mem_insert] at h
    obtain ⟨i,_,rfl⟩ := mem_map.mp (h.resolve_left (Ne.symm ne))
    exact (mem_filter.mp (show i ∈ present f U by rw [all]; exact mem_univ _)).2
  exact mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp he).2
    ((iff _ (fun h => n (Or.inl h.symm))).symm.trans (h.trans (iff _ (fun h => n (Or.inr h.symm)))))⟩

theorem mapped_visit (group : S = insert y (univ.map f))
    (closed : G.star univ y ⊆ G.inside S)
    (low : ∀ i, ((G.star (G.boundary S) (f i)).card:ℝ) ≤ p/50)
    (enough : (p:ℝ)/50 ≤ (G.boundary S).card)
    (pay : Contribution p θ (present f U).card (Fintype.card C - (present f U).card)
      (decide (y ∈ U)) (charge G p U S)) :
    Visit G p θ U S := by
  refine ⟨pay.basic, fun lt => ?_⟩
  rcases pay.needs_help lt with ⟨one,no⟩|full
  · have hy : y ∉ U := of_decide_eq_false no
    obtain ⟨i,hi⟩ := present_one f group hy one
    exact Or.inl ⟨_,hi,(Nat.cast_le.mpr (card_le_card (isolated_bound G hi))).trans (low i)⟩
  · exact Or.inr ⟨pay.full full,enough,present_full G f group closed full⟩

end
end MultiTotal.Odd
