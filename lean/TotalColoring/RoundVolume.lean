import TotalColoring.RoundChange

/-! A deleted matching edge can change the volume in a row only
at a site in the closed neighborhood of the deletion set. -/

namespace TotalColoring.Round

open Finset
open scoped Classical

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (A H : SimpleGraph (I × V)) (U : Finset (I × V))

private theorem site_loss (a : Thin A) (sub : A ≤ H) (S : Finset V) (x : V) (i : I) :
    |∑ y ∈ S, (bit (dropSites A U) i x y - bit A i x y)| ≤
      if (i, x) ∈ near H U then 1 else 0 := by
  have zero (y : V) (no : ¬ A.Adj (i, x) (i, y)) :
      bit (dropSites A U) i x y - bit A i x y = 0 := by
    simp [bit, dropSites, no]
  by_cases hit : ∃ y ∈ S, A.Adj (i, x) (i, y)
  · obtain ⟨y, hy, adj⟩ := hit
    have unique (z : V) (_ : z ∈ S) (ne : z ≠ y) :
        bit (dropSites A U) i x z - bit A i x z = 0 := by
      exact zero z (fun h => ne (congrArg Prod.snd (a _ _ _ h adj)))
    rw [sum_eq_single_of_mem y hy unique]
    by_cases close : (i, x) ∈ near H U
    · rw [ite_eq_left close]
      by_cases keep : (dropSites A U).Adj (i, x) (i, y) <;> norm_num [bit, keep, adj]
    · have keep : (dropSites A U).Adj (i, x) (i, y) :=
        ⟨adj, fun h => close (mem_near.mpr (.inl h)),
          fun h => close (mem_near.mpr (.inr ⟨(i, y), h, sub adj⟩))⟩
      simp [bit, adj, keep, close]
  · rw [sum_eq_zero (fun y hy => zero y (fun h => hit ⟨y, hy, h⟩)), abs_zero]
    split <;> simp

theorem volume_loss (a : Thin A) (sub : A ≤ H) {n : ℕ}
    (few : ∀ x : V, (((univ : Finset I) ×ˢ ({x} : Finset V)) ∩ near H U).card ≤ n)
    (S : Finset V) :
    |volume (dropSites A U) S - volume A S| ≤ (n : ℝ) * S.card := by
  have count (x : V) : (univ.filter fun i => (i, x) ∈ near H U).card ≤ n := by
    refine le_trans ?_ (few x)
    refine card_le_card_of_injOn (fun i => (i, x)) ?_ ?_
    · intro i hi
      exact mem_inter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_singleton_self _⟩,
        (mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ eq => congrArg Prod.fst eq
  unfold volume
  simp only [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ S, (n : ℝ) := by
      apply sum_le_sum
      intro x _
      rw [sum_comm]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
        (fun i _ => site_loss A H U a sub S x i)).trans ?_)
      rw [sum_boole]
      exact Nat.cast_le.mpr (count x)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

end TotalColoring.Round
