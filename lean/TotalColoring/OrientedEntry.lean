import TotalColoring.Oriented

/-! Pass from directed weights to the row and entry bounds for selection.
A non-real endpoint with positive weight belongs to at most one path. -/

namespace TotalColoring.Oriented

open Finset Selection
open scoped Classical
noncomputable section

variable {V C I : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]
    [Fintype V] [Fintype C] [Fintype I] (S : Finset V)
    (N : Node V C I → Finset (Node V C I)) (F : C → V → V → I → ℝ)

def pairOnly (u v : V) (c : C) (x y : V) (i : I) :=
  if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then F c x y i else 0

omit [Fintype V] [Fintype C] [DecidableEq I] [DecidableEq C] in
theorem pair_mass (u v : V) (c : C) (x y : V) :
    mass (pairOnly F u v) c x y =
      if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then mass F c x y else 0 := by
  simp only [mass, pairOnly, ← ite_sum_zero]

theorem real_entry (sym : ∀ c, ∀ x ∈ S, ∀ y ∈ S, mass F c x y = mass F c y x)
    (u : V) (hu : u ∈ S) (v : V) (hv : v ∈ S) (c : C) :
    ∑ p ∈ ((incidence S N).row (.inl u) c).filter
      (fun p => oppositeEnd first (last S) (.inl u) p = .inl v), full S F p =
      mass F c u v := by
  have symmetry : ∀ c, ∀ x ∈ S, ∀ y ∈ S,
      mass (pairOnly F u v) c x y = mass (pairOnly F u v) c y x := by
    intro b x hx y hy
    rw [pair_mass, pair_mass, sym b x hx y hy]
    simp only [and_comm, or_comm]
  rw [sum_filter]
  refine Eq.trans ?_ ((real_row S N (pairOnly F u v) symmetry u hu c).trans ?_)
  · refine sum_congr rfl fun p hp => ?_
    obtain ⟨a | b, _⟩ := (mem_row S N _ _ p).mp hp
    · have eq : p.2.1 = u := (Sum.inl.inj a).symm
      by_cases endreal : p.2.2.1 ∈ S
      · by_cases eq' : p.2.2.1 = v
        · simp [oppositeEnd, first, last, full, pairOnly, hv, eq, eq']
        · have miss : ¬(u = v ∧ p.2.2.1 = u) := fun h => eq' (h.2.trans h.1)
          simp [oppositeEnd, first, last, full, pairOnly, endreal, eq, eq', miss]
      · have ne : p.2.2.1 ≠ v := fun h => endreal (h.symm ▸ hv)
        have ne' : p.2.2.1 ≠ u := fun h => endreal (h.symm ▸ hu)
        simp [oppositeEnd, first, last, full, pairOnly, endreal, eq, ne, ne']
    · unfold last at b
      split at b
      · have eq : p.2.2.1 = u := (Sum.inl.inj b).symm
        by_cases h : p.2.1 = u
        · simp [oppositeEnd, first, last, full, pairOnly, h, eq, hu, keep]
        · by_cases t : p.2.1 = v
          · simp [oppositeEnd, first, full, pairOnly, eq, t, show v ≠ u by rwa [← t]]
          · simp [oppositeEnd, first, full, pairOnly, eq, h, t]
      · contradiction
  · rw [sum_eq_single v]
    · simp [pair_mass]
    · intro y _ h
      rw [pair_mass, ite_eq_right]
      rintro (⟨_, e⟩ | ⟨a, b⟩)
      · exact h e
      · exact h (b.trans a)
    · simp

omit [Fintype C] [Fintype I] [DecidableEq I] [DecidableEq C] [DecidableEq V] in
theorem bounds (nn : ∀ c x y i, 0 ≤ F c x y i) (p : Path V C I) :
    0 ≤ full S F p ∧ full S F p ≤ F p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold full
  split
  · exact ⟨nn _ _ _ _, le_rfl⟩
  · exact ⟨le_rfl, nn _ _ _ _⟩

theorem upper (nn : ∀ c x y i, 0 ≤ F c x y i)
    (sym : ∀ c, ∀ x ∈ S, ∀ y ∈ S, mass F c x y = mass F c y x)
    (sum : ∀ c x, ∑ y, mass F c x y ≤ 1) (u : Node V C I) (c : C) :
    ∑ p ∈ (incidence S N).row u c, full S F p ≤ 1 := by
  rcases u with x | p
  · by_cases hx : x ∈ S
    · rw [real_row S N F sym x hx c]
      exact sum c x
    refine le_trans (le_of_eq (sum_eq_zero ?_)) zero_le_one
    intro p hp
    rcases ((mem_row S N _ _ p).mp hp).1 with a | b
    · have eq : p.2.1 = x := (Sum.inl.inj a).symm
      simp [full, keep, eq, hx]
    · unfold last at b
      split at b
      · rename_i h
        exact (hx ((Sum.inl.inj b).symm ▸ h)).elim
      · contradiction
  · have sub : (incidence S N).row (.inr p) c ⊆ {p} := by
      intro q hq
      rcases ((mem_row S N _ _ q).mp hq).1 with a | b
      · contradiction
      unfold last at b
      split at b
      · contradiction
      · exact mem_singleton.mpr (Sum.inr.inj b).symm
    refine (sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => (bounds S F nn q).1)).trans ?_
    rw [sum_singleton]
    refine (bounds S F nn p).2.trans (le_trans ?_ (sum p.1 p.2.1))
    have hmass (y : V) : 0 ≤ mass F p.1 p.2.1 y := sum_nonneg fun _ _ => nn _ _ _ _
    exact (single_le_sum (f := F p.1 p.2.1 p.2.2.1)
      (fun i _ => nn _ _ _ i) (mem_univ p.2.2.2)).trans
        (single_le_sum (f := mass F p.1 p.2.1) (fun y _ => hmass y) (mem_univ p.2.2.1))

end
end TotalColoring.Oriented
