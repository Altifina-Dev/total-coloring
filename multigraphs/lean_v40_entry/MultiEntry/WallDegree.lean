import MultiEntry.Cells

/-!
For a union of cells, charge each crossing name to its incident vertex
in that union. A bound on the number of such vertices pays for all
crossing names, independently of the number of cells.
-/

namespace MultiTotal.Entry

open Finset Division
open scoped Classical

variable {V E J : Type} {G : Graph V E} {p : ℕ} (P : Plan G J p)
    [DecidableEq E] {A : Finset E}

theorem wall_degree (I : Finset J) (S : Finset V)
    (mem : ∀ x, x ∈ S ↔ ∃ i ∈ I, P.cell x = some i) {u : ℕ}
    (cap : ∀ x, (G.star A x).card ≤ u) {n : ℕ} (size : S.card ≤ n) :
    P.wall A I ≤ (u:ℝ)*n := by
  unfold Plan.wall
  rw [← Nat.cast_mul,Nat.cast_le]
  refine le_trans (card_le_card (t := S.biUnion (G.star A)) ?_) ?_
  · intro e he
    obtain ⟨hit,_,cross⟩ := mem_filter.mp he
    by_cases h : G.a e ∈ S
    · exact mem_biUnion.mpr ⟨G.a e,h,G.mem_star.mpr ⟨hit,.inl rfl⟩⟩
    · have other : G.b e ∈ S := by
        by_contra miss
        exact cross (iff_of_false (mt (mem _).mpr h) (mt (mem _).mpr miss))
      exact mem_biUnion.mpr ⟨G.b e,other,G.mem_star.mpr ⟨hit,.inr rfl⟩⟩
  · refine (card_biUnion_le.trans (sum_le_sum (g := fun _ => u) (fun x _ => cap x))).trans ?_
    rw [sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left u size

theorem wall_deleted [Fintype E] (D : Finset E) (I : Finset J) :
    |P.wall (univ \ D) I - P.wall univ I| = P.wall D I := by
  have split : P.wall (univ \ D) I + P.wall D I = P.wall univ I := by
    unfold Plan.wall
    simp only [← sum_boole]
    rw [← sum_union sdiff_disjoint,sdiff_union_of_subset (subset_univ D)]
  rw [← split,sub_add_cancel_left,abs_neg,abs_of_nonneg]
  unfold Plan.wall
  positivity

end MultiTotal.Entry
