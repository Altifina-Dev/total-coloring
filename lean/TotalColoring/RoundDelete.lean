import TotalColoring.RoundDeleteRisk

/-! Hit every long set while deleting few elements in every short set. -/

namespace TotalColoring.Round

open Finset Selection

theorem delete (p : ℕ) (hp : 8 ≤ p) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {P : Type} [Fintype P] [DecidableEq P]
      (A B : Finset (Finset P)), (∀ s ∈ A, s.card ≤ d ^ 3) →
      (∀ s ∈ B, d ^ 8 ≤ s.card ∧ s.card ≤ d ^ p) →
      (∀ i, ((A ∪ B).filter fun s => i ∈ s).card ≤ d ^ p) →
      ∃ U : Finset P, (∀ s ∈ A, (s ∩ U).card ≤ 2 * p + 2) ∧
        ∀ s ∈ B, (s ∩ U).Nonempty := by
  refine ⟨max 4 (2 * p + 2), ?_⟩
  intro d hd P _ _ A B small big few
  obtain ⟨four, kd⟩ := max_le_iff.mp hd
  have separate (s : Finset P) (hs : s ∈ B) : s ∉ A := by
    intro ha
    have lt : d ^ 3 < d ^ 8 := Nat.pow_lt_pow_right (by omega) (by decide)
    exact lt.not_ge ((big s hs).1.trans (small s ha))
  let E (s : Finset P) : (P → Bool) → Prop :=
    if s ∈ A then fun f => 2 * p + 2 ≤ (s.filter fun i => f i).card
    else pattern ∅ s
  have loc (s : Finset P) : Depends s (E s) := by
    intro x y agree
    unfold E
    split
    · have eq : (s.filter fun i => x i) = s.filter fun i => y i :=
        filter_congr fun i hi => by rw [agree i hi]
      simp only [eq]
    · apply and_congr
      · simp
      · exact forall_congr' fun i => forall_congr' fun hi => by rw [agree i hi]
  have size (s : Finset P) (hs : s ∈ A ∪ B) : s.card ≤ d ^ p := by
    rcases mem_union.mp hs with ha | hb
    · exact (small s ha).trans (Nat.pow_le_pow_right (by omega) (by omega))
    · exact (big s hb).2
  have risk (s : Finset P) (hs : s ∈ A ∪ B) :
      (Deletion.draw P four).law.prob (E s) * (d : ℝ) ^ (2 * p + 2) ≤ 1 := by
    rcases mem_union.mp hs with ha | hb
    · simp only [E, ite_eq_left ha]
      exact Deletion.short four _ s (small s ha)
    · simp only [E, ite_eq_right (separate s hb)]
      exact Deletion.long four kd s (big s hb).1
  obtain ⟨f, good⟩ := avoid p four (Deletion.draw P four) (A ∪ B) id E loc size few risk
  let U := univ.filter fun i => f i
  refine ⟨U, ?_, ?_⟩
  · intro s hs
    have low := good s (mem_union_left _ hs)
    simp only [E, ite_eq_left hs] at low
    have eq : s ∩ U = s.filter fun i => f i := by ext i; simp [U]
    rw [eq]
    exact (lt_of_not_ge low).le
  · intro s hs
    have hit := good s (mem_union_right _ hs)
    simp only [E, ite_eq_right (separate s hs)] at hit
    by_contra miss
    refine hit ⟨by simp, ?_⟩
    intro i hi yes
    exact miss ⟨i, mem_inter.mpr ⟨hi, mem_filter.mpr ⟨mem_univ _, yes⟩⟩⟩

end TotalColoring.Round
