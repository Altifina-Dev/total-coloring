import MultiSlot.PairedCounts

/-! Choose the two disjoint sets of additional colors outside both
exclusion sets and all designated colors. A capacity of eighteen per
color realizes the required totals on the two sides. -/

namespace MultiTotal.FixedColor.Paired

open Finset Slots.Paired
open scoped Classical

variable {C : Type} [Fintype C]

private theorem fill (S : Finset C) {m : ℕ} (room : m ≤ 18*S.card) :
    ∃ f : C → ℕ, (∑ c, f c) = m ∧ (∀ c, f c ≤ 18) ∧ ∀ c ∉ S, f c = 0 := by
  let a (c : C) := if c ∈ S then 18 else 0
  have enough : m ≤ ∑ c, a c := by
    simpa [a,← sum_filter,mul_comm] using room
  obtain ⟨f,count,bound⟩ := subcounts a enough
  refine ⟨f,count,fun c => (bound c).trans ?_,fun c hc => ?_⟩
  · unfold a
    split <;> omega
  · exact Nat.eq_zero_of_le_zero (by simpa [a,hc] using bound c)

structure Added (F H : Finset C) (x y u v : C → ℕ) (a b : ℕ) : Prop where
  left : ∑ c, u c = a
  right : ∑ c, v c = b
  capA : ∀ c, u c ≤ 18
  capB : ∀ c, v c ≤ 18
  apart : ∀ c, u c = 0 ∨ v c = 0
  avoid : ∀ c, 0 < x c + y c ∨ c ∈ F ∨ c ∈ H → u c = 0 ∧ v c = 0

theorem fresh (F H : Finset C) (x y : C → ℕ) {a b k n : ℕ}
    (total : (∑ c, x c) + ∑ c, y c = k)
    (room : k + F.card + H.card + 2*n ≤ Fintype.card C)
    (left : a ≤ 18*n) (right : b ≤ 18*n) :
    ∃ u v : C → ℕ, Added F H x y u v a b := by
  let old := univ.filter (fun c => 0 < x c + y c)
  let bad := old ∪ F ∪ H
  have used : old.card ≤ k := by
    rw [← total,← sum_add_distrib]
    unfold old
    rw [card_filter]
    exact sum_le_sum fun c _ => by split <;> omega
  have size : bad.card ≤ k + F.card + H.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right used _)) _)
  obtain ⟨A,subA,countA⟩ := exists_subset_card_eq (s := badᶜ) (n := n)
    (by rw [card_compl]; omega)
  obtain ⟨B,subB,countB⟩ := exists_subset_card_eq (s := badᶜ \ A) (n := n)
    (by rw [card_sdiff_of_subset subA,card_compl]; omega)
  obtain ⟨u,ca,ua,freeA⟩ := fill A (m := a) (by rwa [countA])
  obtain ⟨v,cb,vb,freeB⟩ := fill B (m := b) (by rwa [countB])
  refine ⟨u,v,ca,cb,ua,vb,?_,?_⟩
  · intro c
    by_cases h : c ∈ A
    · exact .inr (freeB c fun e => (mem_sdiff.mp (subB e)).2 h)
    exact .inl (freeA c h)
  · intro c hc
    have mem : c ∈ bad := by
      simp only [bad,old,mem_union,mem_filter,mem_univ,true_and,or_assoc]
      exact hc
    exact ⟨freeA c fun ha => mem_compl.mp (subA ha) mem,
      freeB c fun hb => mem_compl.mp (mem_sdiff.mp (subB hb)).1 mem⟩

end MultiTotal.FixedColor.Paired
