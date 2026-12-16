import MultiLate.ContactChange
import MultiLate.Live

/-! Reserve names at a vertex. The loss of previously uncolored names
is bounded by the number of changed colors. The test set can restrict
the other endpoint to an arbitrary part. -/

namespace MultiTotal.Walk.SiteCounts

open Finset
open scoped Classical
noncomputable section

variable {V E C J : Type} [Fintype C] [Fintype E] [DecidableEq E] {G : Graph V E}
    {U Y' : C → Finset E} {part : J → Finset V} {m d : ℕ}

variable (h : SiteCounts G U Y' part m d) (old : ∀ c, G.Matching (U c))
    (new : ∀ c, G.Matching (Y' c)) (sep : Pairwise fun i j => Disjoint (U i) (U j))
    (sep' : Pairwise fun i j => Disjoint (Y' i) (Y' j))

include h old new sep sep'

theorem reserve (x : V) (D : Finset E) :
    |((G.star (uncolored Y' ∩ D) x).card : ℝ) - (G.star (uncolored U ∩ D) x).card| ≤
      (d:ℝ)^((7:ℝ)/8) + (Real.log d)^2 := by
  have split (Y : C → Finset E) (dis : Pairwise fun i j => Disjoint (Y i) (Y j)) :
      ((G.star (uncolored Y ∩ D) x).card : ℝ) + (∑ c, ((G.star (Y c ∩ D) x).card : ℝ)) =
        (G.star D x).card := by
    exact_mod_cast star_uncolored_sum G dis D x
  have eq : ((G.star (uncolored Y' ∩ D) x).card : ℝ) - (G.star (uncolored U ∩ D) x).card =
      (∑ c, ((G.star (U c ∩ D) x).card : ℝ)) - ∑ c, ((G.star (Y' c ∩ D) x).card : ℝ) := by
    linarith only [split U sep,split Y' sep']
  rw [eq,abs_sub_comm]
  exact h.color_total old new x D

theorem consumed (x : V) :
    ((G.star (uncolored U \ uncolored Y') x).card : ℝ) ≤
      (d:ℝ)^((7:ℝ)/8) + (Real.log d)^2 := by
  have bound := (abs_le.mp (h.reserve old new sep sep' x (uncolored U \ uncolored Y'))).1
  have left : uncolored Y' ∩ (uncolored U \ uncolored Y') = ∅ := by
    ext e
    simp only [mem_inter, mem_sdiff, notMem_empty, iff_false]
    exact fun h => h.2.2 h.1
  have right : uncolored U ∩ (uncolored U \ uncolored Y') = uncolored U \ uncolored Y' :=
    inter_eq_right.mpr sdiff_subset
  rw [left,right] at bound
  simpa only [Graph.star, filter_empty, card_empty, Nat.cast_zero, zero_sub, neg_le_neg_iff]
    using bound

omit h old new sep sep' [Fintype E] in
private theorem count_split (D W : Finset E) (x : V) :
    ((G.star (D \ W) x).card : ℝ) + (G.star (W ∩ D) x).card = (G.star D x).card := by
  rw [inter_comm W D]
  exact_mod_cast Factor.retained G D W x

theorem reserve_lower (x : V) (D : Finset E) {f : ℝ}
    (initial : ((G.star (D \ uncolored U) x).card : ℝ) ≤ f) :
    ((G.star D x).card : ℝ) - (f + (d:ℝ)^((7:ℝ)/8) + (Real.log d)^2) ≤
      (G.star (uncolored Y' ∩ D) x).card := by
  linarith only [initial, count_split (G := G) D (uncolored U) x,
    (abs_le.mp (h.reserve old new sep sep' x D)).1]

theorem reserve_used (x : V) (D : Finset E) {f : ℝ}
    (initial : ((G.star (D \ uncolored U) x).card : ℝ) ≤ f) :
    ((G.star (D \ uncolored Y') x).card : ℝ) ≤
      f + (d:ℝ)^((7:ℝ)/8) + (Real.log d)^2 := by
  linarith only [h.reserve_lower old new sep sep' x D initial,
    count_split (G := G) D (uncolored Y') x]

end
end MultiTotal.Walk.SiteCounts

namespace MultiTotal.Walk

open Finset
open scoped Classical

theorem narrow_reserve_cost {V E C : Type} [Fintype C] [Fintype E] [DecidableEq E]
    (G : Graph V E) (X : Finset V) (T : C → Finset E) (R R' F : Finset E)
    (avoid : ∀ c, Disjoint (T c) (R' ∪ F)) {f : ℝ}
    (cost : ∀ v, ((G.star (R \ R') v).card : ℝ) ≤ f)
    (x : ↥X) {D : Finset (↥(G.inside X))} (sub : D ⊆ narrow G X R) :
    (((induced G X).star (D \ uncolored (fun c => narrow G X (T c))) x).card : ℝ) ≤ f := by
  have ss : D \ uncolored (fun c => narrow G X (T c)) ⊆ narrow G X (R \ R') := by
    intro e he
    obtain ⟨hit,used⟩ := mem_sdiff.mp he
    refine (mem_narrow G X).mpr (mem_sdiff.mpr ⟨(mem_narrow G X).mp (sub hit),?_⟩)
    intro hr
    exact used (mem_uncolored.mpr fun c hc => disjoint_left.mp (avoid c)
      ((mem_narrow G X).mp hc) (mem_union_left _ hr))
  exact (Nat.cast_le.mpr ((card_le_card (filter_subset_filter _ ss)).trans
    (narrow_star_le G X (R \ R') x))).trans (cost x.val)

end MultiTotal.Walk
