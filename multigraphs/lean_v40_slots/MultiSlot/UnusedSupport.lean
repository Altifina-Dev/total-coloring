import MultiSlot.UnusedHall
import MultiBalance.StripPainting

/-! The three reasons for omitting a color are disjoint at each
vertex of a valid assignment. The unused-slot matching only has
to avoid the first two reasons. -/

namespace MultiTotal.Slots

open Finset
open scoped Classical

variable {V E C : Type} {G : Graph V E} [DecidableEq C]

private theorem support_count (A : G.Painting C) (S : Finset V) (f u : V → C)
    (free : ∀ x ∈ S, ¬A.hit (f x) x)
    (valid : ∀ x ∈ S, ¬A.hit (u x) x ∧ f x ≠ u x) (c : C) :
    A.coverage S c + (S.filter fun x => f x = c).card +
      (S.filter fun x => u x = c).card +
      (S.filter fun x => ¬A.hit c x ∧ f x ≠ c ∧ u x ≠ c).card = S.card := by
  have first : Disjoint (S.filter (A.hit c)) (S.filter fun x => f x = c) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨mem,rfl⟩ := mem_filter.mp hy
    exact free x mem (mem_filter.mp hx).2
  have second : Disjoint (S.filter (A.hit c) ∪ S.filter fun x => f x = c)
      (S.filter fun x => u x = c) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨mem,rfl⟩ := mem_filter.mp hy
    rcases mem_union.mp hx with hit | eq
    · exact (valid x mem).1 (mem_filter.mp hit).2
    · exact (valid x mem).2 (mem_filter.mp eq).2
  rw [Graph.Painting.coverage,← card_union_of_disjoint first,← card_union_of_disjoint second]
  have eq : S.filter (A.hit c) ∪ S.filter (fun x => f x = c) ∪ S.filter (fun x => u x = c) =
      S.filter (fun x => ¬(¬A.hit c x ∧ f x ≠ c ∧ u x ≠ c)) := by
    ext x
    simp only [mem_union,mem_filter,ne_eq]
    tauto
  rw [eq,add_comm]
  exact card_filter_add_card_filter_not _

theorem support_bound (A : G.Painting C) (S : Finset V) (f u : V → C)
    (free : ∀ x ∈ S, ¬A.hit (f x) x)
    (valid : ∀ x ∈ S, ¬A.hit (u x) x ∧ f x ≠ u x) (c : C) :
    A.coverage S c + (S.filter fun x => f x = c).card +
      (S.filter fun x => u x = c).card ≤ S.card :=
  Nat.le.intro (support_count A S f u free valid c)

theorem support_eq (A : G.Painting C) (S : Finset V) (f u : V → C)
    (free : ∀ x ∈ S, ¬A.hit (f x) x)
    (valid : ∀ x ∈ S, ¬A.hit (u x) x ∧ f x ≠ u x) (c : C) :
    (S.filter fun x => ¬A.hit c x ∧ f x ≠ c ∧ u x ≠ c).card =
      S.card - (A.coverage S c + (S.filter fun x => f x = c).card +
        (S.filter fun x => u x = c).card) := by
  have := support_count A S f u free valid c
  omega

theorem assign_unused [Fintype C] [Nonempty C] {R : Finset E}
    (A : (G.spanning R).Painting C) (S : Finset V) (f : V → C) (U : C → ℕ)
    {b w : ℝ} {k : ℕ} (total : (∑ c, U c) = S.card)
    (degree : ∀ x ∈ S, ((G.star R x).card:ℝ) ≤ w)
    (col : ∀ c, (A.coverage S c : ℝ) + (S.filter fun x => f x = c).card ≤ b)
    (room : ∃ T : C → ℕ, (∀ c, T c ≤ U c) ∧ (∀ c, T c ≤ k) ∧
      b+k*(w+1) ≤ ∑ c, (T c : ℝ)) :
    ∃ u : V → C, (∀ x ∈ S, ¬A.hit (u x) x ∧ f x ≠ u x) ∧
      ∀ c, (S.filter fun x => u x = c).card = U c := by
  let ban (x : V) := insert (f x) (univ.filter fun c => A.hit c x)
  have column (c : C) : ((S.filter fun x => c ∈ ban x).card : ℝ) ≤ b := by
    have sub : (S.filter fun x => c ∈ ban x) ⊆
        S.filter (A.hit c) ∪ S.filter (fun x => f x = c) := by
      intro x hx
      obtain ⟨mem,h⟩ := mem_filter.mp hx
      rcases mem_insert.mp h with eq | hit
      · exact mem_union_right _ (mem_filter.mpr ⟨mem,eq.symm⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem,(mem_filter.mp hit).2⟩)
    refine le_trans ?_ (col c)
    rw [Graph.Painting.coverage,← Nat.cast_add]
    exact Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _))
  have row (x : V) (hx : x ∈ S) : ((ban x).card : ℝ) ≤ w+1 := by
    have h := card_insert_le (f x) (univ.filter fun c => A.hit c x)
    rw [A.hit_card,G.spanning_deg] at h
    refine (Nat.cast_le.mpr h).trans ?_
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (degree x hx) _
  obtain ⟨u,ok,count⟩ := place_unused S U ban total column row room
  refine ⟨u,fun x hx => ?_,count⟩
  have avoid := ok x hx
  exact ⟨fun hit => avoid (mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,hit⟩))),
    fun eq => avoid (mem_insert.mpr (.inl eq.symm))⟩

end MultiTotal.Slots
