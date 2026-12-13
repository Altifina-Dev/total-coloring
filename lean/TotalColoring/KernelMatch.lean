import TotalColoring.KernelMatchEntries

/-! Section 7. A free vertex can only move to an opposite part.
In a paired core the discrepancy bounds the lost row mass by four
divided by the size parameter. -/

namespace TotalColoring.Host.Parts

open Finset
open scoped Classical

variable {V I C : Type} [Fintype V] [Fintype I] (P : Parts I V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {L : ℝ} {d : ℕ} {F : SimpleGraph (P.Vertex G L d)}
    (B : Oriented.System.Classes F C) (c : C)
    {i : I} {x : P.Vertex G L d}

theorem matching_occupied (busy : ¬B.free c x) : ∑ y, P.matching G B c x y = 1 := by
  obtain ⟨y, edge⟩ := not_forall.mp busy
  have adj := not_not.mp edge
  rw [sum_eq_single y]
  · exact P.matching_edge G B c adj
  · intro z _ ne
    refine le_antisymm (le_of_not_gt ?_) (P.matching_nn G B c x z)
    intro pos
    rcases P.matching_pos G B c pos with e | ⟨_, _, _, _, fx, _⟩
    · exact ne (B.unique e adj)
    · exact busy fx
  · simp

theorem matching_away (away : ∀ i, P.opposite i ≠ i → x ∉ P.originalPart G L d i)
    (free : B.free c x) : ∑ y, P.matching G B c x y = 0 := by
  refine sum_eq_zero fun y _ => le_antisymm (le_of_not_gt ?_) (P.matching_nn G B c x y)
  intro pos
  rcases P.matching_pos G B c pos with e | ⟨i, paired, hx, _⟩
  · exact free y e
  · exact away i paired hx

theorem matching_live (hx : x ∈ P.liveZone G L d) (free : B.free c x) :
    ∑ y, P.matching G B c x y = 0 := by
  refine P.matching_away G B c ?_ free
  intro i paired hit
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hit
  exact (P.mem_liveZone G L d _).mp hx i paired
    (mem_map.mpr ⟨.inl (.inl ⟨y, hy⟩), mem_univ _, rfl⟩)

theorem matching_ratio (paired : P.opposite i ≠ i) (hx : x ∈ P.originalPart G L d i)
    (free : B.free c x) :
    ∑ y, P.matching G B c x y =
      P.freeCount G B c (P.opposite i) /
        max (P.freeCount G B c i) (P.freeCount G B c (P.opposite i)) := by
  let T := P.freePart G B c (P.opposite i)
  let m := max (P.freeCount G B c i) (P.freeCount G B c (P.opposite i))
  have row (y) : P.matching G B c x y = if y ∈ T then 1 / m else 0 := by
    split
    next hy =>
      obtain ⟨mem, fy⟩ := mem_filter.mp hy
      exact P.matching_shortcut G B c paired hx mem free fy
    next hy =>
      refine le_antisymm (le_of_not_gt ?_) (P.matching_nn G B c x y)
      intro pos
      rcases P.matching_pos G B c pos with e | ⟨j, _, hj, mem, _, fy⟩
      · exact free y e
      · have eq := P.originalPart_unique G L d hx hj
        subst j
        exact hy (mem_filter.mpr ⟨mem, fy⟩)
  rw [sum_congr rfl (fun y _ => row y), Fintype.sum_ite_mem T (fun _ => 1 / m),
    sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  rfl

theorem matching_row (x : P.Vertex G L d) : ∑ y, P.matching G B c x y ≤ 1 := by
  by_cases free : B.free c x
  · by_cases hit : ∃ i, P.opposite i ≠ i ∧ x ∈ P.originalPart G L d i
    · obtain ⟨i, paired, hx⟩ := hit
      rw [P.matching_ratio G B c paired hx free]
      exact div_le_one_of_le₀ (le_max_right _ _) (le_max_of_le_right (P.freeCount_nonneg G B c _))
    · rw [P.matching_away G B c (fun i paired hx => hit ⟨i, paired, hx⟩) free]
      exact zero_le_one
  · exact (P.matching_occupied G B c free).le

theorem matching_kernel : StoppedWalk.Kernel (P.matching G B c) :=
  ⟨P.matching_nn G B c, P.matching_sym G B c, P.matching_row G B c⟩

theorem matching_lower {m : ℝ} (paired : P.opposite i ≠ i) (hx : x ∈ P.originalPart G L d i)
    (free : B.free c x) (mp : 0 < m) (large : m / 2 ≤ P.freeCount G B c i)
    (gap : |B.discrepancy (P.originalPart G L d i) (P.originalPart G L d (P.opposite i)) c| ≤ 2) :
    1 - 4 / m ≤ ∑ y, P.matching G B c x y := by
  rw [P.matching_ratio G B c paired hx free]
  rw [← P.freeCount_difference G B c, abs_le] at gap
  let t := max (P.freeCount G B c i) (P.freeCount G B c (P.opposite i))
  have lo : m / 2 ≤ t := large.trans (le_max_left _ _)
  have hi : t ≤ P.freeCount G B c (P.opposite i) + 2 :=
    max_le (by linarith only [gap.1]) (by linarith)
  have tp : 0 < t := lt_of_lt_of_le (by positivity) lo
  have cost : 2 ≤ 4 / m * t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ mp]
    linarith only [lo]
  apply (le_div_iff₀ tp).mpr
  linarith only [cost, hi]

end TotalColoring.Host.Parts
