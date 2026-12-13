import TotalColoring.FlowWatchUsed

/-! A transfer meets only tests attached to its own vertices.
Each vertex contributes its single global test and all the watched
sets containing it, in the color of the transfer. -/

namespace TotalColoring.Flow

open Finset
open scoped Classical
noncomputable section

variable {V C : Type} [DecidableEq V] {S : C → Finset V} {n k b : ℕ}

private def atVertex (U : Finset (Finset V)) (c : C) (v : V) : Finset (Test C V) :=
  insert (.inr v) ((U.filter fun Y => v ∈ Y).image fun Y => .inl (c,Y))

private theorem atVertex_card (U : Finset (Finset V)) (c : C)
    (few : ∀ v, (U.filter fun Y => v ∈ Y).card ≤ b) (v : V) :
    (atVertex U c v).card ≤ b+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (few v)) _)

variable [Fintype V] [Fintype C]

theorem visit_incidence (U : Finset (Finset V)) (hn : 0 < n)
    (few : ∀ v, (U.filter fun Y => v ∈ Y).card ≤ b)
    (i : Index S) (a : Pick V n) :
    (∑ t, if visitTest U t i a then (1/2 : ℝ)^k else 0) ≤
      ((2*n+1 : ℝ) * (b+1)) * (1/2 : ℝ)^k := by
  let row := (i.2.val :: Pick.tail a).toFinset
  have length : row.card ≤ 2*n+1 :=
    (List.toFinset_card_le _).trans (Nat.succ_le_succ (Pick.tail_length hn _))
  have sub : (univ.filter fun t => visitTest U t i a) ⊆ row.biUnion (atVertex U i.1) := by
    rintro (⟨c,Y⟩|v) ht
    · obtain ⟨hy, rfl, v, hv, mem⟩ := (mem_filter.mp ht).2
      refine mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr mem, mem_insert_of_mem ?_⟩
      exact mem_image.mpr ⟨Y, mem_filter.mpr ⟨hy, hv⟩, rfl⟩
    · exact mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr (mem_filter.mp ht).2, mem_insert_self ..⟩
  have bound : (univ.filter fun t => visitTest U t i a).card ≤ (2*n+1)*(b+1) := by
    refine ((card_le_card sub).trans card_biUnion_le).trans ?_
    refine (sum_le_sum (s := row) fun v _ => atVertex_card U i.1 few v).trans ?_
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ length
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (by positivity)

end
end TotalColoring.Flow
