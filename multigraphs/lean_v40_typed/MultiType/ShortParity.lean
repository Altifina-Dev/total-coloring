import MultiDivision.OrdinaryParity

/-! For an ordinary core smaller than the palette, the nonedges
reduce the number of classes. If the set of odd columns is small,
the pairs alone save enough changes of parity. Otherwise select
at least half the odd columns as vertex colors. -/

namespace MultiTotal.Slots.Short

open Finset Ordinary
open scoped Classical

variable {V C : Type} [Fintype C] [DecidableEq C]

theorem select (T F : Finset C) {m p : ℕ} (small : m < Fintype.card C)
    (enough : Fintype.card C ≤ 2*(m-p)) (few : F.card ≤ p) :
    ∃ W : Finset C, W ⊆ univ \ F ∧ W.card = m-p ∧
      (T.card ≤ 2*(T ∩ W).card ∨ T.card + 2*W.card ≤ 2*m) := by
  obtain ⟨R,sub,count⟩ := exists_subset_card_eq (min_le_left (T \ F).card (m-p))
  have incl : R ⊆ univ \ F :=
    fun x hx => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp (sub hx)).2⟩
  have room : m-p ≤ (univ \ F).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  obtain ⟨W,low,high,size⟩ := exists_subsuperset_card_eq incl (by omega) room
  have bound : R.card ≤ (T ∩ W).card :=
    card_le_card fun _ h => mem_inter.mpr ⟨(mem_sdiff.mp (sub h)).1,low h⟩
  have missing : T.card ≤ (T \ F).card + F.card := by
    exact (card_le_card (show T ⊆ (T \ F) ∪ F by
      intro c hc
      by_cases good : c ∈ F
      · exact mem_union_right _ good
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hc,good⟩))).trans (card_union_le _ _)
  have := card_le_univ T
  exact ⟨W,high,size,by omega⟩

theorem parity (S : Finset V) (f : V → C) (h : C → ℕ) (W : Finset C)
    (seen : S.image f = W) (cap : ∀ c, (S.filter fun x => f x = c).card ≤ 2)
    (fit : (columns S.card h).card ≤ 2*(columns S.card h ∩ W).card ∨
      (columns S.card h).card + 2*W.card ≤ 2*S.card) :
    (columns S.card (fun c => h c + (S.filter fun x => f x = c).card)).card ≤ S.card := by
  let v (c : C) := (S.filter fun x => f x = c).card
  let T := columns S.card h
  let after := columns S.card (fun c => h c + v c)
  have used (c : C) : c ∈ W ↔ 0 < v c := by
    unfold v
    rw [← seen,mem_image,card_pos]
    exact ⟨fun ⟨x,hx,eq⟩ => ⟨x,mem_filter.mpr ⟨hx,eq⟩⟩,
      fun ⟨x,hx⟩ => ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩⟩
  have post (c) : c ∈ after ↔ (S.card - (h c + v c)) % 2 = 1 := by
    simp [after,columns,Nat.odd_iff]
  have pre (c) : c ∈ T ↔ (S.card - h c) % 2 = 1 := by
    simp [T,columns,Nat.odd_iff]
  have tally (I : Finset C) : (∑ c, if c ∈ I then 1 else 0) = I.card := by
    rw [← card_filter,filter_mem_eq_inter,univ_inter]
  have count : (∑ c, v c) = S.card := by
    simpa [v] using sum_card_fiberwise_eq_card_filter S univ f
  change T.card ≤ 2*(T ∩ W).card ∨ T.card + 2*W.card ≤ 2*S.card at fit
  change after.card ≤ S.card
  rcases fit with half | few
  · have point (c : C) :
        (if c ∈ after then 1 else 0) + 2*(if c ∈ T ∩ W then 1 else 0) ≤
          (if c ∈ T then 1 else 0) + v c := by
      simp only [mem_inter,post,pre,used]
      split_ifs <;> omega
    have le := sum_le_sum (s := univ) fun c _ => point c
    rw [sum_add_distrib,← mul_sum,sum_add_distrib,tally,tally,tally,count] at le
    omega
  · have point (c : C) :
        (if c ∈ after then 1 else 0) + v c ≤
          (if c ∈ T then 1 else 0) + 2*(if c ∈ W then 1 else 0) := by
      have lim : v c ≤ 2 := cap c
      simp only [post,pre,used]
      split_ifs <;> omega
    have le := sum_le_sum (s := univ) fun c _ => point c
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,tally,tally,tally,count] at le
    omega

end MultiTotal.Slots.Short
