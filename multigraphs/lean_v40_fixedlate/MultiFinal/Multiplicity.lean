import MultiOdd.Criterion

/-! The multiplicity bound is used only on vertices outside the replacement groups. -/

namespace MultiTotal.FinalStep

open Finset MultiTotal.Odd
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E) (p : ℕ)

def Bounded (μ : ℕ) (Y : Finset V) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, (G.bundle x y).card ≤ μ

variable {μ : ℕ}

theorem Bounded.mono {G : Graph V E} {Y U : Finset V} (h : Bounded G μ Y) (sub : U ⊆ Y) :
    Bounded G μ U := fun x hx y hy => h x (sub hx) y (sub hy)

theorem Bounded.incident {G : Graph V E} {U : Finset V} (h : Bounded G μ U) {x : V}
    (hx : x ∈ U) : (G.star (G.inside U) x).card ≤ (U.card - 1) * μ := by
  rw [G.star_inside hx]
  exact (sum_le_sum (s := U.erase x) (g := fun _ => μ)
    (fun y hy => h x hx y (mem_erase.mp hy).2)).trans_eq (by simp [card_erase_of_mem hx])

theorem Bounded.inside {G : Graph V E} {U : Finset V} (h : Bounded G μ U) :
    2 * (G.inside U).card ≤ μ * U.card * (U.card - 1) := by
  rw [← G.inside_twice]
  exact (sum_le_sum (s := U) (g := fun _ => (U.card - 1) * μ)
    (fun _ hx => h.incident hx)).trans_eq (by simp [mul_comm,mul_left_comm,mul_assoc])

theorem short {U : Finset V} (thin : Bounded G μ U) (pos : 1 ≤ U.card) (few : μ*U.card ≤ p) :
    (p:ℝ) ≤ phi G p U :=
  (test G p pos).mpr (thin.inside.trans (Nat.mul_le_mul_right _ few))

def room (μ : ℕ) (θ : ℝ) (S : Finset V) (x : V) : Prop :=
  4*θ*p ≤ slack G p x ∨ 4*((μ:ℝ)+1)*θ*p ≤ ((away G S x).card:ℝ)

variable {U S : Finset V} {x : V} {θ : ℝ}

theorem loss_bound (hx : x ∈ U \ S) (thin : Bounded G μ (U \ S)) :
    (away G S x).card ≤ (away G S x ∩ G.boundary U).card + (U \ S).card * μ := by
  have sub : away G S x ⊆ (away G S x ∩ G.boundary U) ∪
      G.star (G.inside (U \ S)) x := by
    intro e he
    by_cases cut : e ∈ G.boundary U
    · exact mem_union_left _ (mem_inter.mpr ⟨he,cut⟩)
    apply mem_union_right
    have hu := (mem_sdiff.mp hx).1
    simp only [away,G.mem_star,mem_filter,mem_univ,true_and] at he
    simp only [Graph.boundary,mem_filter,mem_univ,true_and,not_not] at cut
    simp only [G.mem_star,Graph.inside,mem_filter,mem_univ,true_and,mem_sdiff]
    unfold Graph.Inc at he ⊢
    grind
  have le := thin.incident hx
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl (le.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))))

theorem full_outside (deg : ∀ x, G.deg x + 1 ≤ p) (thin : Bounded G μ (U \ S))
    (base : (1-4*θ)*p ≤ charge G p U S) {x : V} (hx : x ∈ U \ S)
    (room : room G p μ θ S x) :
    (p:ℝ) ≤ phi G p U := by
  by_cases many : 4*θ*p ≤ ((U \ S).card:ℝ)
  · linarith only [base,many,charge_count G p deg (U := U) (S := S)]
  rcases room with big|manyEdges
  · linarith only [base,big,charge_vertex G p deg hx]
  have loss := (Nat.cast_le (α := ℝ)).mpr (loss_bound G hx thin)
  rw [Nat.cast_add,Nat.cast_mul] at loss
  have gain := charge_edge G p deg (U := U) (S := S)
    (D := away G S x ∩ G.boundary U) inter_subset_right (away_apart G)
  have cost := mul_le_mul_of_nonneg_right (le_of_not_ge many) (Nat.cast_nonneg (α := ℝ) μ)
  linarith only [base,cost,manyEdges,loss,gain]

theorem full_alone (deg : ∀ x, G.deg x + 1 ≤ p) (base : (1-4*θ)*p ≤ charge G p U S)
    (enough : 4*θ*p ≤ (G.boundary S).card)
    (out : G.boundary S ⊆ G.boundary U) :
    (p:ℝ) ≤ phi G p U := by
  have dis : Disjoint (G.boundary S) (G.inside S) := by
    refine disjoint_left.mpr fun e he hi => ?_
    have ends := (mem_filter.mp hi).2
    exact (mem_filter.mp he).2 (iff_of_true ends.1 ends.2)
  linarith only [base,enough,charge_edge G p deg out dis]

end
end MultiTotal.FinalStep
