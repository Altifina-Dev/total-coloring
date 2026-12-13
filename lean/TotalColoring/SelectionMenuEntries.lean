import TotalColoring.SelectionMenu

/-!
# Endpoint entries and the weight lost by excluding partners

The real-vertex rows suffice when all leaves are private. For a simple
path, the opposite end differs from the starting end. Deleting adjacent
ends therefore costs the size of the open neighbourhood times the
entry bound. The same estimate allows an additional set of forbidden
real partners.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P V C : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]

/-- Every path has a real end. A row at a leaf is either empty or
contained in the row at that path's real end. -/
theorem Incidence.upper_of_private (I : Incidence P V C) (Y : Finset V)
    (f : P → ℝ) (hf : ∀ p, 0 ≤ f p)
    (start : ∀ p, ∃ y ∈ Y, y ∈ I.ends p)
    (unique : ∀ u ∉ Y, ∀ p q, u ∈ I.ends p → u ∈ I.ends q → p = q)
    (upper : ∀ y ∈ Y, ∀ c, ∑ p ∈ I.row y c, f p ≤ 1) (u : V) (c : C) :
    ∑ p ∈ I.row u c, f p ≤ 1 := by
  by_cases hu : u ∈ Y
  · exact upper u hu c
  rcases (I.row u c).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · simp [he]
  obtain ⟨y, hy, hend⟩ := start p
  have sub : I.row u c ⊆ I.row y c := by
    intro q hq
    have eq := unique u hu p q (mem_filter.mp (mem_inter.mp hp).1).2
      (mem_filter.mp (mem_inter.mp hq).1).2
    subst q
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hend⟩, (mem_inter.mp hp).2⟩
  exact (sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => hf q)).trans (upper y hy c)

/-- The endpoint entries partition the incident family even when the
path carries its two ends in an arbitrary order. -/
theorem Incidence.sum_entries [Fintype V] (I : Incidence P V C) (a b : P → V)
    (f : P → ℝ) (x : V) (c : C) :
    ∑ y, ∑ p ∈ (I.row x c).filter (fun p => oppositeEnd a b x p = y), f p =
    ∑ p ∈ I.row x c, f p := by
  simp_rw [sum_filter]
  rw [sum_comm]
  simp

namespace MenuData

variable (D : MenuData P V C)

theorem other_ne {p : P} (hne : D.a p ≠ D.b p) (x : V) : D.other x p ≠ x := by
  unfold other oppositeEnd
  split
  · rename_i h
    exact fun h' => hne (h.trans h'.symm)
  · assumption

/-- This lower bound applies in particular to the set of bad partners
in one round, with its cardinality left as a variable. -/
theorem partner_mass (simple : ∀ p, D.full p ≠ 0 → D.a p ≠ D.b p)
    (x : V) (hx : x ∈ D.real) (c : C) (hm : x ∉ D.missed c)
    (B : Finset V) (hB : B ⊆ D.real) :
    1 - D.tau - (1 + (B.card : ℝ) / D.degree) * D.tau₁ ≤
      ∑ p ∈ D.avoid x c B, D.weight p := by
  let N := (D.graph.closed x).erase x
  let U := N ∪ B
  let K := D.avoid x c U
  have hN : N ⊆ D.real := fun _ h => D.closed_sub x (mem_erase.mp h).2
  have hU : U ⊆ D.real := union_subset hN hB
  have hsize : (U.card : ℝ) ≤ D.degree + B.card := by
    have he : (N.card : ℝ) + 1 = (D.graph.closed x).card := by
      exact_mod_cast card_erase_add_one (D.refl x hx)
    have hu : (U.card : ℝ) ≤ (N.card : ℝ) + B.card := by exact_mod_cast card_union_le N B
    linarith only [he, hu, D.size x]
  have hdrop : ∑ p ∈ D.graph.row x c \ K, D.full p ≤
      (1 + (B.card : ℝ) / D.degree) * D.tau₁ := by
    refine le_trans (row_cover _ U
      (fun y => (D.graph.row x c).filter (fun p => D.other x p = y)) _ D.nonneg ?_
      (fun y hy => D.entry x hx y (hU hy) c)) ?_
    · intro p hp
      obtain ⟨hr, hk⟩ := mem_sdiff.mp hp
      have hy : D.other x p ∈ U := by
        by_contra h
        exact hk (mem_filter.mpr ⟨hr, h⟩)
      exact ⟨_, hy, mem_filter.mpr ⟨hr, rfl⟩⟩
    · have hpos : 0 < D.degree := by linarith only [D.degree_ge]
      refine (mul_le_mul_of_nonneg_right hsize (div_nonneg D.tau₁_nonneg hpos.le)).trans_eq ?_
      rw [← mul_div_assoc, ← div_mul_eq_mul_div, add_div, div_self hpos.ne']
  have hsum : ∑ p ∈ K, D.full p ≤ ∑ p ∈ D.avoid x c B, D.weight p := by
    have sub : K ⊆ D.avoid x c B := by
      intro p hp
      obtain ⟨hr, hn⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hr, fun h => hn (mem_union_right _ h)⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => (D.weights p).1))
    apply sum_le_sum
    intro p hp
    by_cases hz : D.full p = 0
    · exact hz.le.trans (D.weights p).1
    obtain ⟨hr, hn⟩ := mem_filter.mp hp
    exact (D.retained hr (fun h => hn (mem_union_left _
      (mem_erase.mpr ⟨D.other_ne (simple p hz) x, h⟩)))).symm.le
  have hrow := D.lower x hx c hm
  have sub : K ⊆ D.graph.row x c := filter_subset _ _
  rw [← sum_sdiff sub] at hrow
  linarith only [hrow, hsum, hdrop]

end MenuData

end

end TotalColoring.Selection
