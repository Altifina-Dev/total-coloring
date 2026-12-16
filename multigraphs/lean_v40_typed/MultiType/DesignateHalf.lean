import MultiSlot.PairedCounts

/-!
# Designating slots on at most half the colors, rounded up

Split the colors carrying initial slots into two sets whose sizes differ
by at most one. The set carrying more slots has enough for the entire
designation. Cancel slots of excluded colors only after this choice.
-/

namespace MultiTotal.Typed

open Finset
open scoped Classical

variable {C : Type} [Fintype C]

private theorem heavier (a : C → ℕ) :
    ∃ B : Finset C, 2*B.card ≤ (univ.filter fun c => 0 < a c).card + 1 ∧
      (∑ c, a c) ≤ 2*∑ c ∈ B, a c := by
  let S := univ.filter fun c => 0 < a c
  have total : ∑ c ∈ S, a c = ∑ c, a c := by
    apply sum_subset (filter_subset _ _)
    intro c hc off
    exact Nat.eq_zero_of_not_pos fun pos => off (mem_filter.mpr ⟨hc,pos⟩)
  obtain ⟨A,sub,size⟩ := exists_subset_card_eq (s := S) (n := S.card/2) (by omega)
  have split : (∑ c ∈ S \ A, a c) + (∑ c ∈ A, a c) = ∑ c, a c :=
    (sum_sdiff sub).trans total
  by_cases large : (∑ c, a c) ≤ 2*∑ c ∈ A, a c
  · exact ⟨A,by change 2*A.card ≤ S.card+1; omega,large⟩
  refine ⟨S \ A,?_,by omega⟩
  change 2*(S \ A).card ≤ S.card+1
  rw [card_sdiff_of_subset sub]
  omega

theorem designate_side (a : C → ℕ) (F : Finset C) {g k : ℕ}
    (cap : ∀ c, a c ≤ g) (need : 2*k ≤ (∑ c, a c) + 1) :
    ∃ X : C → ℕ, (∀ c, X c ≤ a c) ∧ (∀ c ∈ F, X c = 0) ∧
      2*(univ.filter fun c => 0 < X c).card ≤ (univ.filter fun c => 0 < a c).card+1 ∧
      (∑ c, X c) ≤ k ∧ k ≤ (∑ c, X c) + g*F.card := by
  obtain ⟨B,size,large⟩ := heavier a
  let b c := if c ∈ B then a c else 0
  have enough : k ≤ ∑ c, b c := by
    have eq : ∑ c, b c = ∑ c ∈ B, a c := by
      rw [show (∑ c, b c) = ∑ c ∈ univ.filter (fun c => c ∈ B), a c from
        (sum_filter ..).symm,filter_mem_eq_inter,univ_inter]
    omega
  obtain ⟨x,count,le⟩ := Slots.Paired.subcounts b enough
  have bound (c) : x c ≤ a c := (le c).trans (by unfold b; split <;> omega)
  let X c := if c ∈ F then 0 else x c
  have sub (c) : X c ≤ x c := by unfold X; split <;> omega
  have split : (∑ c, X c) + (∑ c ∈ F, x c) = k := by
    have all : (univ.filter fun c => c ∈ F) = F := by ext; simp
    conv_lhs => rhs; rw [← all,sum_filter]
    rw [← sum_add_distrib,← count]
    exact sum_congr rfl fun c _ => by unfold X; split <;> simp
  have lost : (∑ c ∈ F, x c) ≤ g*F.card := by
    rw [mul_comm]
    simpa only [sum_const,Nat.nsmul_eq_mul] using
      sum_le_sum (s := F) (fun c _ => (bound c).trans (cap c))
  refine ⟨X,fun c => (sub c).trans (bound c),fun c hc => by simp [X,hc],?_,by omega,by omega⟩
  have inside : (univ.filter fun c => 0 < X c) ⊆ B := by
    intro c hc
    by_contra hb
    have pos := ((mem_filter.mp hc).2.trans_le (sub c)).trans_le (le c)
    simp [b,hb] at pos
  exact (Nat.mul_le_mul_left 2 (card_le_card inside)).trans size

end MultiTotal.Typed
