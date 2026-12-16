import MultiOdd.Away
import MultiOdd.Charge
import MultiOdd.Singleton

/-! When exactly one group is met, its internal contribution
can fall short in just two cases. Both cases use the vertices
outside the group, or the boundary of the group itself. -/

namespace MultiTotal.Odd

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E) (p : ℕ)

variable {U S : Finset V} {θ : ℝ}

theorem isolated (deg : ∀ x, G.deg x + 1 ≤ p) (thin : Thin G (U \ S))
    (big : 3 ≤ U.card) (base : 0.88*(p:ℝ) ≤ charge G p U S)
    {x : V} (hx : U ∩ S = {x}) (few : ((G.star (G.inside U) x).card:ℝ) ≤ p/50) :
    (p:ℝ) ≤ phi G p U := by
  by_cases many : 0.12*(p:ℝ) ≤ ((U \ S).card:ℝ)
  · linarith only [base,many,charge_count G p deg (U := U) (S := S)]
  have live : x ∈ U := (mem_inter.mp (show x ∈ U ∩ S from hx.symm ▸ mem_singleton_self x)).1
  have eq : U \ S = U.erase x := by
    ext v
    have test : v ∈ U ∧ v ∈ S ↔ v = x := by rw [← mem_inter,hx,mem_singleton]
    rw [mem_sdiff,mem_erase]
    tauto
  rw [eq] at thin many
  exact single G p live thin big few (lt_of_not_ge many)

theorem full_outside (deg : ∀ x, G.deg x + 1 ≤ p) (thin : Thin G (U \ S))
    (base : (1-4*θ)*p ≤ charge G p U S) {x : V} (hx : x ∈ U \ S)
    (room : free G p θ S x) :
    (p:ℝ) ≤ phi G p U := by
  by_cases many : 4*θ*p ≤ ((U \ S).card:ℝ)
  · linarith only [base,many,charge_count G p deg (U := U) (S := S)]
  rcases room with big|manyEdges
  · linarith only [base,big,charge_vertex G p deg hx]
  have loss := (Nat.cast_le (α := ℝ)).mpr (away_loss G hx thin)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at loss
  have gain := charge_edge G p deg (U := U) (S := S)
    (D := away G S x ∩ G.boundary U) inter_subset_right (away_apart G)
  linarith only [base,many,manyEdges,loss,gain]

theorem full_alone (deg : ∀ x, G.deg x + 1 ≤ p) (base : (1-4*θ)*p ≤ charge G p U S)
    (small : θ ≤ 1/200) (enough : (p:ℝ)/50 ≤ (G.boundary S).card)
    (out : G.boundary S ⊆ G.boundary U) :
    (p:ℝ) ≤ phi G p U := by
  have dis : Disjoint (G.boundary S) (G.inside S) := by
    refine disjoint_left.mpr fun e he hi => ?_
    have ends := (mem_filter.mp hi).2
    exact (mem_filter.mp he).2 (iff_of_true ends.1 ends.2)
  have pay := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) p)
  linarith only [base,pay,enough,charge_edge G p deg out dis]

end
end MultiTotal.Odd
