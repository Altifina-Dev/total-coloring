import TotalColoring.SlotsBipartite

/-!
# Choosing tight bipartite vertex-slot counts

Designate half the correction slots as vertex slots. Their colors each
belong to one part. The other vertex slots are drawn from two disjoint
sets of fresh colors, using each at most six times. The numbers are
chosen independently of the placement of these slots at actual vertices.
-/

namespace TotalColoring.AssignedCore

open SimpleGraph Finset Overfull Conformability
open scoped Classical
open private subcounts from TotalColoring.SlotsBipartitePlan

/-- A plan specifies vertex-color multiplicities on both parts, including
the multiplicities designated from the original correction slots. -/
structure TightPlan {q : ℕ} (φ : Fin q → ℤ) (m n k p : ℕ) where
  left : Fin q → ℕ
  right : Fin q → ℕ
  sumLeft : ∑ c, left c = m
  sumRight : ∑ c, right c = n
  apart : ∀ c, left c = 0 ∨ right c = 0
  capLeft : ∀ c, left c ≤ p + 6
  capRight : ∀ c, right c ≤ p + 6
  designated : ∃ x y : Fin q → ℕ, (∑ c, x c) + (∑ c, y c) = k ∧
    (∀ c, x c ≤ (-φ c).toNat ∧ x c ≤ left c) ∧ (∀ c, y c ≤ (φ c).toNat ∧ y c ≤ right c)

private theorem fresh_counts {q : ℕ} (S : Finset (Fin q)) (m : ℕ) (room : m ≤ 6 * S.card) :
    ∃ f : Fin q → ℕ, (∑ c, f c) = m ∧ (∀ c, f c ≤ 6) ∧ ∀ c ∉ S, f c = 0 := by
  let cap (c : Fin q) := if c ∈ S then 6 else 0
  have large : m ≤ ∑ c, cap c := by
    simpa [cap, ← sum_filter, mul_comm] using room
  obtain ⟨f, count, bound⟩ := subcounts cap large
  refine ⟨f, count, ?_, ?_⟩
  · intro c
    exact (bound c).trans (by unfold cap; split <;> omega)
  · intro c hc
    exact Nat.eq_zero_of_le_zero (by simpa [cap, hc] using bound c)

/-- For v66 one can take s equal to the integer part of d/5, and p
equal to the discrepancy cap. Only the displayed arithmetic is needed. -/
theorem exists_tight_plan {q m n k p s : ℕ} (φ : Fin q → ℤ)
    (total : (∑ c, (φ c).natAbs) = 2 * k)
    (correction : ∀ c, (φ c).natAbs ≤ p)
    (low : k ≤ min m n) (high : max m n ≤ 6 * s) (fresh : k + 2 * s ≤ q) :
    Nonempty (TightPlan φ m n k p) := by
  obtain ⟨t, count, bound⟩ := subcounts (fun c => (φ c).natAbs) (k := k) (by omega)
  let x c := min (t c) (-φ c).toNat
  let y c := t c - x c
  have add (c) : x c + y c = t c := by unfold y x; omega
  have sums : (∑ c, x c) + (∑ c, y c) = k := by
    rw [← sum_add_distrib]
    exact (sum_congr rfl fun c _ => add c).trans count
  have xle (c) : x c ≤ (-φ c).toNat := min_le_right _ _
  have yle (c) : y c ≤ (φ c).toNat := by
    have := bound c
    unfold y x
    omega
  let old := univ.filter (fun c => 0 < t c)
  have oldBound : old.card ≤ k := by
    rw [← count]
    unfold old
    rw [card_filter]
    exact sum_le_sum fun c _ => by split <;> omega
  obtain ⟨A, subA, sizeA⟩ := exists_subset_card_eq (s := oldᶜ) (n := s)
    (by rw [card_compl, Fintype.card_fin]; omega)
  obtain ⟨B, subB, sizeB⟩ := exists_subset_card_eq (s := oldᶜ \ A) (n := s)
    (by rw [card_sdiff_of_subset subA, card_compl, Fintype.card_fin]; omega)
  obtain ⟨f, sumF, capF, freeF⟩ := fresh_counts A (m - ∑ c, x c) (by omega)
  obtain ⟨g, sumG, capG, freeG⟩ := fresh_counts B (n - ∑ c, y c) (by omega)
  refine ⟨⟨fun c => x c + f c, fun c => y c + g c, ?_, ?_, ?_, ?_, ?_,
    x, y, sums, fun c => ⟨xle c, Nat.le_add_right _ _⟩,
    fun c => ⟨yle c, Nat.le_add_right _ _⟩⟩⟩
  · rw [sum_add_distrib]
    omega
  · rw [sum_add_distrib]
    omega
  · intro c
    have h := add c
    by_cases hc : c ∈ old
    · have ha : c ∉ A := fun ha => mem_compl.mp (subA ha) hc
      have hb : c ∉ B := fun hb => mem_compl.mp (mem_sdiff.mp (subB hb)).1 hc
      rw [freeF c ha, freeG c hb]
      have := xle c
      have := yle c
      omega
    · have zero : t c = 0 := by simpa [old] using hc
      by_cases ha : c ∈ A
      · have hb : c ∉ B := fun hb => (mem_sdiff.mp (subB hb)).2 ha
        rw [freeG c hb]
        omega
      · rw [freeF c ha]
        omega
  · intro c
    have := (bound c).trans (correction c)
    have := add c
    have := capF c
    omega
  · intro c
    have := (bound c).trans (correction c)
    have := add c
    have := capG c
    omega

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {P : PartialTotalColoring G (Fin (d + 2))} (C : AssignedCore P)
    (A B : Finset (Fin C.n))

/-- Once a simultaneous vertex coloring realizes the two plans, the signed
condition for assigning unused slots follows automatically. -/
theorem overlap_of_tight_plan {p : ℕ}
    (plan : TightPlan (C.discrepancy A B) A.card B.card (C.halfDiscrepancy A B) p)
    (left : ∀ c, C.vertices A c = plan.left c) (right : ∀ c, C.vertices B c = plan.right c) :
    C.halfDiscrepancy A B ≤ ∑ c, C.overlap A B c := by
  obtain ⟨x, y, sum, hx, hy⟩ := plan.designated
  exact C.overlap_of_designated A B x y sum.ge
    (fun c => ⟨(hx c).1, (hx c).2.trans_eq (left c).symm⟩)
    (fun c => ⟨(hy c).1, (hy c).2.trans_eq (right c).symm⟩)

end TotalColoring.AssignedCore
