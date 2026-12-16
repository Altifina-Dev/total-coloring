import MultiDivision.OrdinaryParity

/-! Give one unused slot to each remaining odd column. The support
sum shows that the leftover slots come in pairs. Distinct colors
can receive these pairs because the order is at most twice the
palette size. -/

namespace MultiTotal.Ordinary

open Finset
open scoped Classical

theorem unused_plan {C : Type} [Fintype C] (m : ℕ) (h : C → ℕ) {e : ℕ}
    (room : m ≤ 2*Fintype.card C) (fit : (columns m h).card ≤ m)
    (total : (∑ c, (m-h c)) = 2*e + m) :
    ∃ U : C → ℕ, (∑ c, U c) = m ∧ (∀ c, U c ≤ 3) ∧
      ∀ c, U c ≤ m-h c → Even (m-h c-U c) := by
  have odd : (∑ c, (m-h c) % 2) = (columns m h).card := by
    rw [columns,card_filter]
    refine sum_congr rfl fun c _ => ?_
    simp only [Nat.odd_iff]
    split <;> omega
  have split : (∑ c, ((m-h c) % 2 + 2*((m-h c)/2))) = ∑ c, (m-h c) :=
    sum_congr rfl fun c _ => Nat.mod_add_div _ _
  rw [sum_add_distrib,← mul_sum,odd,total] at split
  let k := (m-(columns m h).card)/2
  have left : (columns m h).card + 2*k = m := by unfold k; omega
  obtain ⟨R,_,size⟩ := exists_subset_card_eq (s := (univ : Finset C)) (n := k)
    (by rw [card_univ]; omega)
  let U (c : C) := (m-h c) % 2 + 2*(if c ∈ R then 1 else 0)
  refine ⟨U,?_,?_,?_⟩
  · unfold U
    rw [sum_add_distrib,← mul_sum,odd,← card_filter,filter_mem_eq_inter,univ_inter,size]
    exact left
  · intro c
    unfold U
    split <;> omega
  · intro c le
    rw [Nat.even_iff]
    unfold U at le ⊢
    split_ifs at * <;> omega

end MultiTotal.Ordinary
