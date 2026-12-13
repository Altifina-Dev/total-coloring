import TotalColoring.SlotsOrdinary

/-!
# Assigning unused colors on one part of a bipartite core

Some colors may have many correction slots. A vertex might exclude all
of them, so charge their entire number once. Only the remaining slots
are charged per forbidden color. The resulting two omission bounds give
a Hall bijection between vertices and distinguished slots.
-/

namespace TotalColoring.AssignedCore

open SimpleGraph Finset Overfull Conformability
open scoped Classical
open private slot_fiber from TotalColoring.SlotsOrdinary

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {P : PartialTotalColoring G (Fin (d + 2))} (C : AssignedCore P)

/-- Here u is the prescribed number of slots, and w counts the correction
slots before any are used as vertex colors. The excess over w has cap M. -/
theorem place_on_part (S : Finset (Fin C.n)) (u w : Fin (d + 2) → ℕ)
    (total : (∑ c, u c) = S.card)
    (M r h : ℕ) (cap : ∀ c, u c ≤ w c + M)
    (row : ∀ x ∈ S, (C.boundaryColors x).card ≤ r)
    (col : ∀ c, C.boundaryCount S c + C.vertices S c ≤ h)
    (room : (∑ c, w c) + (r + 1) * M + h < S.card) :
    ∃ unused : Fin C.n → Fin (d + 2), (∀ x ∈ S, P.Free (C.inclusion x) (unused x)) ∧
      ∀ c, (S.filter fun x => unused x = c).card = u c := by
  let Y := Σ c, Fin (u c)
  let allowed (x : S) := univ.filter fun y : Y => P.Free (C.inclusion x.val) y.1
  have size : Fintype.card Y = S.card := by
    simpa [Y, Fintype.card_sigma] using total
  have right (y : Y) : (univ.filter fun x => y ∉ allowed x).card ≤ h := by
    let bad := (S.filter fun x => C.hit x y.1) ∪
      (S.filter fun x => P.vertex (C.inclusion x) = y.1)
    have bound : bad.card ≤ h := (card_union_le _ _).trans (col y.1)
    apply le_trans _ bound
    apply card_le_card_of_injOn Subtype.val
    · intro x hx
      by_cases v : P.vertex (C.inclusion x.val) = y.1
      · exact mem_union_right _ (mem_filter.mpr ⟨x.property, v⟩)
      by_cases e : C.hit x.val y.1
      · exact mem_union_left _ (mem_filter.mpr ⟨x.property, e⟩)
      exact ((mem_filter.mp hx).2 (mem_filter.mpr ⟨mem_univ _, v,
        fun a ha eq => e ⟨a, ha, eq⟩⟩)).elim
    · exact fun _ _ _ _ eq => Subtype.ext eq
  have left (x : S) : Fintype.card Y - (allowed x).card ≤
      (∑ c, w c) + (r + 1) * M := by
    let bad := insert (P.vertex (C.inclusion x.val)) (C.boundaryColors x.val)
    have sub : (allowed x)ᶜ ⊆ univ.filter (fun y : Y => y.1 ∈ bad) := by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra good
      have avoid := not_or.mp (mt mem_insert.mpr good)
      exact (mem_compl.mp hy) (mem_filter.mpr ⟨mem_univ _, Ne.symm avoid.1,
        fun e he eq => avoid.2 (mem_filter.mpr ⟨mem_univ _, e, he, eq⟩)⟩)
    rw [← card_compl]
    apply (card_le_card sub).trans
    rw [← sum_card_fiberwise_eq_card_filter univ bad (fun y : Y => y.1)]
    calc
      _ ≤ ∑ c ∈ bad, (w c + M) := sum_le_sum fun c _ => (slot_fiber u c).trans_le (cap c)
      _ = (∑ c ∈ bad, w c) + bad.card * M := by simp [sum_add_distrib]
      _ ≤ _ := add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ bad)
          (fun _ _ _ => Nat.zero_le _))
        (Nat.mul_le_mul_right M ((card_insert_le _ _).trans
          (Nat.add_le_add_right (row x.val x.property) 1)))
  obtain ⟨f, ok⟩ := hall_of_bounded_omissions allowed ((∑ c, w c) + (r + 1) * M) h
    (by rw [size, Fintype.card_coe]) left right (by rwa [size])
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, by rw [size, Fintype.card_coe]⟩).surjective
  let g (x : Fin C.n) := if hx : x ∈ S then (f ⟨x, hx⟩).1 else 0
  have eq (x : Fin C.n) (hx : x ∈ S) : g x = (f ⟨x, hx⟩).1 := dite_eq_left hx
  refine ⟨g, fun x hx => ?_, fun c => ?_⟩
  · rw [eq x hx]
    exact (mem_filter.mp (ok ⟨x, hx⟩)).2
  · rw [← slot_fiber u c]
    apply card_bij (fun x hx => f ⟨x, (mem_filter.mp hx).1⟩)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,
        (eq x (mem_filter.mp hx).1).symm.trans (mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ same => congrArg Subtype.val (f.injective same)
    · intro y hy
      obtain ⟨x, rfl⟩ := onto y
      exact ⟨x.val, mem_filter.mpr ⟨x.property,
        (eq x.val x.property).trans (mem_filter.mp hy).2⟩, rfl⟩

/-- Combine the two assignments. The common output labels are available
at every vertex and realize both multiplicity vectors. -/
theorem combine_parts {A B : Finset (Fin C.n)} (apart : Disjoint A B) (cover : A ∪ B = univ)
    {u v : Fin (d + 2) → ℕ} (f g : Fin C.n → Fin (d + 2))
    (hf : ∀ x ∈ A, P.Free (C.inclusion x) (f x))
    (hg : ∀ x ∈ B, P.Free (C.inclusion x) (g x))
    (left : ∀ c, (A.filter fun x => f x = c).card = u c)
    (right : ∀ c, (B.filter fun x => g x = c).card = v c) :
    ∃ unused : Fin C.n → Fin (d + 2), (∀ x, P.Free (C.inclusion x) (unused x)) ∧
      (∀ c, (A.filter fun x => unused x = c).card = u c) ∧
      (∀ c, (B.filter fun x => unused x = c).card = v c) := by
  let unused (x) := if x ∈ A then f x else g x
  refine ⟨unused, ?_, ?_, ?_⟩
  · intro x
    by_cases h : x ∈ A
    · simpa [unused, h] using hf x h
    · have hB := (mem_union.mp (show x ∈ A ∪ B by rw [cover]; exact mem_univ _)).resolve_left h
      simpa [unused, h] using hg x hB
  · intro c
    rw [← left]
    exact congrArg card (filter_congr fun x hx => by simp [unused, hx])
  · intro c
    rw [← right]
    exact congrArg card (filter_congr fun x hx => by
      simp [unused, show x ∉ A from fun ha => Finset.disjoint_left.mp apart ha hx])

end TotalColoring.AssignedCore
