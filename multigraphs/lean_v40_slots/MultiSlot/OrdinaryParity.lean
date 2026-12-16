import MultiSlot.Ordinary

/-! Any permutation of the selected slots preserves proper vertex
coloring within an ordinary core. A chosen odd column saves two in
the bound on remaining odd columns, including when a pair receives it. -/

namespace MultiTotal.Ordinary.Plan

open Finset
open scoped Classical
noncomputable section

variable {V C : Type} [DecidableEq C] {d : ℕ} {G : SimpleGraph V}
    {S : Finset V} {T F : Finset C} (p : Plan G S T F d)
    (σ : Equiv.Perm (Fin (min S.card (d+2)))) (f : V → C)
    (placed : ∀ i, ∀ x ∈ p.U i, f x = p.slots (σ i))

include placed

theorem proper (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (adj : G.Adj x y) :
    f x ≠ f y := by
  obtain ⟨i,hi⟩ := p.cover x hx
  obtain ⟨j,hj⟩ := p.cover y hy
  intro eq
  rw [placed i _ hi,placed j _ hj] at eq
  have ij := σ.injective (p.slots.injective eq)
  subst j
  exact p.independent i x hi y hj adj

theorem vertices (c : C) : (S.filter fun x => f x = c).card ≤ 2 := by
  by_cases h : ∃ i, p.slots (σ i) = c
  · obtain ⟨i,rfl⟩ := h
    refine (card_le_card ?_).trans (p.small i)
    intro x hx
    obtain ⟨hs,he⟩ := mem_filter.mp hx
    obtain ⟨j,hj⟩ := p.cover x hs
    rw [placed j _ hj] at he
    have := σ.injective (p.slots.injective he)
    rwa [← this]
  · have eq : (S.filter fun x => f x = c) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro x hx
      obtain ⟨hs,he⟩ := mem_filter.mp hx
      obtain ⟨i,hi⟩ := p.cover x hs
      exact h ⟨i,(placed i _ hi).symm.trans he⟩
    simp [eq]

theorem parity [Fintype C] (h : C → ℕ) (eq : T = columns S.card h) :
    (columns S.card (fun c => h c + (S.filter fun x => f x = c).card)).card ≤ S.card := by
  let v (c : C) := (S.filter fun x => f x = c).card
  let after := columns S.card (fun c => h c + v c)
  let chosen := T ∩ univ.map p.slots
  have pos (c : C) (hc : c ∈ chosen) : 0 < v c := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp (mem_inter.mp hc).2
    obtain ⟨x,hx⟩ := p.positive (σ.symm i)
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨p.inside _ hx,by rw [placed _ _ hx,σ.apply_symm_apply]⟩⟩
  have point (c : C) :
      (if c ∈ after then 1 else 0) + 2*(if c ∈ chosen then 1 else 0) ≤
        (if c ∈ T then 1 else 0) + v c := by
    have post : c ∈ after ↔ (S.card - (h c + v c)) % 2 = 1 := by
      simp [after,columns,Nat.odd_iff]
    have before : c ∈ T ↔ (S.card - h c) % 2 = 1 := by
      simp [eq,columns,Nat.odd_iff]
    by_cases hc : c ∈ chosen
    · have hp := pos c hc
      have hb := before.mp (mem_inter.mp hc).1
      simp only [hc,ite_true,post,before]
      split_ifs <;> omega
    · simp only [hc,ite_false,post,before]
      split_ifs <;> omega
  have total := sum_le_sum (s := univ) fun c _ => point c
  have tally (I : Finset C) : (∑ c, if c ∈ I then 1 else 0) = I.card := by
    rw [← card_filter,filter_mem_eq_inter,univ_inter]
  have count : (∑ c, v c) = S.card := by
    simpa [v] using sum_card_fiberwise_eq_card_filter S univ f
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,tally,tally,tally,count] at total
  have enough : T.card ≤ 2*chosen.card := p.half
  change after.card ≤ S.card
  omega

end
end MultiTotal.Ordinary.Plan
