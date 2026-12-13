import TotalColoring.SlotsTightHall

/-! Disjoint slot triples. Hall's theorem assigns a different sign
to each triple. Every sign controls at most two slots. Consequently
in any subfamily either every triple has a slot outside the assigned
signs, or a triple has only one slot among those signs. -/

namespace TotalColoring.LateChoice

open Finset
open scoped Classical
noncomputable section

variable {I X B : Type} [Fintype X] [DecidableEq X] [DecidableEq B]

structure Triples (T : I → Finset X) (v : X → B) : Prop where
  three : ∀ i, (T i).card = 3
  disjoint : ∀ i j, i ≠ j → Disjoint (T i) (T j)
  two : ∀ b, (univ.filter fun x => v x = b).card ≤ 2

namespace Triples

variable {T : I → Finset X} {v : X → B} (h : Triples T v)

include h

theorem capacity (s : Finset I) (U : Finset B) :
    (∑ i ∈ s, ((T i).filter fun x => v x ∈ U).card) ≤ U.card * 2 := by
  let row (i : I) := (T i).filter fun x => v x ∈ U
  let col (b : B) := univ.filter fun x => v x = b
  have dis : (s : Set I).PairwiseDisjoint row := by
    intro i _ j _ ne
    exact (h.disjoint i j ne).mono (filter_subset _ _) (filter_subset _ _)
  have sub : s.biUnion row ⊆ U.biUnion col := by
    intro x hx
    obtain ⟨i, _, hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨v x, (mem_filter.mp hx).2, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  rw [← card_biUnion dis]
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  simpa only [sum_const, smul_eq_mul] using sum_le_sum (s := U) (fun b _ => h.two b)

theorem representatives [Fintype I] :
    ∃ r : I ↪ B, ∀ i, ∃ x ∈ T i, v x = r i := by
  let row (i : I) := (T i).image v
  have hall (s : Finset I) : s.card ≤ (s.biUnion row).card := by
    have cap := h.capacity s (s.biUnion row)
    have all (i) (hi : i ∈ s) :
        ((T i).filter fun x => v x ∈ s.biUnion row).card = 3 := by
      rw [filter_true_of_mem (fun x hx =>
        mem_biUnion.mpr ⟨i, hi, mem_image_of_mem v hx⟩), h.three]
    rw [sum_congr rfl all, sum_const, smul_eq_mul] at cap
    omega
  obtain ⟨r, inj, hr⟩ := (all_card_le_biUnion_card_iff_existsInjective' row).mp hall
  exact ⟨⟨r, inj⟩, fun i => mem_image.mp (hr i)⟩

theorem peel (r : I ↪ B) (s : Finset I) :
    (∀ i ∈ s, ∃ x ∈ T i, v x ∉ s.image r) ∨
    ∃ i ∈ s, ((T i).filter fun x => v x ∈ s.image r).card ≤ 1 := by
  by_contra! hbad
  obtain ⟨⟨i, hi, inside⟩, big⟩ := hbad
  have full : ((T i).filter fun x => v x ∈ s.image r).card = 3 := by
    rw [filter_true_of_mem inside, h.three]
  have low : (∑ _j ∈ s, 2) < ∑ j ∈ s, ((T j).filter fun x => v x ∈ s.image r).card :=
    sum_lt_sum (fun j hj => big j hj) ⟨i, hi, by rw [full]; decide⟩
  have high := low.trans_le (h.capacity s (s.image r))
  rw [card_image_of_injective _ r.injective, sum_const, smul_eq_mul] at high
  exact lt_irrefl _ high

end Triples
end
end TotalColoring.LateChoice
