import MultiOdd.Potential

/-! Edges from a vertex outside the group to other vertices
outside the group. Few of these edges can stay inside a small set. -/

namespace MultiTotal.Odd

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E) (p : ℕ)

def away (S : Finset V) (x : V) :=
  G.star (univ.filter fun e => G.a e ∉ S ∧ G.b e ∉ S) x

def free (θ : ℝ) (S : Finset V) (x : V) : Prop :=
  4*θ*p ≤ slack G p x ∨ 12*θ*p ≤ ((away G S x).card:ℝ)

variable {U S : Finset V} {x : V}

theorem away_loss (hx : x ∈ U \ S) (thin : Thin G (U \ S)) :
    (away G S x).card ≤ (away G S x ∩ G.boundary U).card + 2 * (U \ S).card := by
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
    (Nat.add_le_add_left (by omega) _))

theorem away_apart : Disjoint (away G S x ∩ G.boundary U) (G.inside S) := by
  refine disjoint_left.mpr fun e he hi => ?_
  have h := (mem_inter.mp he).1
  simp only [away,G.mem_star,mem_filter] at h
  exact h.1.2.1 (mem_filter.mp hi).2.1

theorem free_paired (θ : ℝ) (small : θ ≤ 1/40)
    (degree : (G.deg x : ℝ) ≤ p - p/10) : free G p θ S x := by
  left
  unfold slack
  linarith only [degree,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) p)]

theorem free_exterior (θ θ₁ : ℝ) (scale : θ = θ₁ / 10^5)
    (count : θ₁*p/20 ≤ ((away G S x).card:ℝ)) : free G p θ S x := by
  right
  rw [scale]
  linarith only [count,Nat.cast_nonneg (α := ℝ) (away G S x).card]

end
end MultiTotal.Odd
