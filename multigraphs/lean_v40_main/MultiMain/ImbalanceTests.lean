import MultiMain.Imbalance
import MultiMain.StageDirected

/-!
## The two directed tests for the nonvirtual names

For a fixed source, summing over the other vertices counts exactly
the two directed tests. Taking a union of names before counting can
only decrease these totals. In particular a reciprocal choice on one
nonvirtual name can be counted twice by the tests.
-/

namespace MultiTotal.Stage.Erasure

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {R D : Finset E} {Q : V → Finset E} {m : V → ℕ} {d : ℕ} (a : Erasure G R D m d Q)

include a

theorem boundary_tally (Y : Finset V) (B : Finset E) :
    (∑ y ∈ Y, (G.star (univ.biUnion Q ∩ B) y).card) ≤
      tally Q (leave B Y) + tally Q (enter G B Y) := by
  have bound (y : V) :
      (G.star (univ.biUnion Q ∩ B) y).card ≤ ∑ x, (G.star (Q x ∩ B) y).card := by
    refine le_trans (card_le_card ?_) (card_biUnion_le (s := univ)
      (t := fun x => G.star (Q x ∩ B) y))
    intro e he
    obtain ⟨hit, inc⟩ := G.mem_star.mp he
    obtain ⟨all, mem⟩ := mem_inter.mp hit
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp all
    exact mem_biUnion.mpr ⟨x, mem_univ _, G.mem_star.mpr ⟨mem_inter.mpr ⟨hx, mem⟩, inc⟩⟩
  refine le_trans (sum_le_sum fun y _ => bound y) ?_
  rw [sum_comm, tally, tally, ← sum_add_distrib]
  refine le_of_eq (sum_congr rfl fun x _ => ?_)
  rw [G.sum_inc, ← filter_mem_eq_inter, sum_filter, card_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have inc := (G.mem_star.mp (a.eligible x he)).2
  by_cases hb : e ∈ B
  · by_cases hx : G.a e = x
    · simp [leave, enter, hb, Graph.other, hx]
    · have hy := inc.resolve_left hx
      simp [leave, enter, hb, Graph.other, hx, hy, add_comm]
  · simp [leave, enter, hb]

theorem imbalance (L Z : Finset V) (B : Finset E) (cross : Opposite G D B L Z) :
    |(deficits G Q L : ℝ) - deficits G Q Z + (∑ x ∈ L, (m x : ℝ)) - ∑ x ∈ Z, (m x : ℝ)| ≤
      (tally Q (leave B (L ∪ Z)) : ℝ) + tally Q (enter G B (L ∪ Z)) := by
  have bound (Y : Finset V) (sub : Y ⊆ L ∪ Z) :
      (∑ x ∈ Y, ((G.star (univ.biUnion Q ∩ B) x).card : ℝ)) ≤
      (tally Q (leave B (L ∪ Z)) : ℝ) + tally Q (enter G B (L ∪ Z)) := by
    rw [← Nat.cast_sum, ← Nat.cast_add]
    apply Nat.cast_le.mpr
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans
      (a.boundary_tally (L ∪ Z) B)
  have eq := congrArg (Nat.cast : ℕ → ℝ) (a.balance L Z B cross)
  simp only [Nat.cast_add, Nat.cast_sum] at eq
  have nn (Y : Finset V) : 0 ≤ ∑ x ∈ Y, ((G.star (univ.biUnion Q ∩ B) x).card : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [abs_le]
  constructor
  · linarith only [eq, nn L, bound Z subset_union_right]
  · linarith only [eq, nn Z, bound L subset_union_left]

end
end MultiTotal.Stage.Erasure
