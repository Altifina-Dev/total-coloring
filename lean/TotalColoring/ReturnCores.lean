import TotalColoring.KernelInput
import TotalColoring.KernelRound

/-! Section 7. A nonexceptional row sends little mass into a set
with small cut and few live vertices. Rounding charges the changed
vertices at the entry bound and the remaining parts at the core bound. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset StoppedWalk
open scoped Classical symmDiff

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η : ℝ} {d N j : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    [DecidableEq (P.Vertex G L d)]
    (h : P.WalkInput G R Q N j γ η) {ε₀ ε₁ m b : ℝ}

include h

theorem whole_mass (e0 : 0 ≤ ε₀) (x : P.Vertex G L d) (live : x ∈ P.liveZone G L d)
    (nonexceptional : ∀ i, P.opposite i ≠ i →
      ∑ y ∈ P.originalCore G L d i, P.transition G Q x y ≤ ε₀)
    (T : Finset (P.Vertex G L d))
    (whole : ∀ i, P.opposite i ≠ i →
      P.originalCore G L d i ⊆ T ∨ Disjoint (P.originalCore G L d i) T)
    (size : (T.card : ℝ) ≤ 2 * m * d) :
    ∑ y ∈ T \ P.liveZone G L d, P.transition G Q x y ≤ 3 * m * ε₀ := by
  let A := univ.filter fun i => P.opposite i ≠ i ∧ P.originalPart G L d i ⊆ T
  let E := A.biUnion (P.originalPart G L d)
  let D := T \ P.liveZone G L d
  have dis : (↑A : Set I).PairwiseDisjoint (P.originalPart G L d) :=
    fun i _ j _ ne => P.originalPart_disjoint G L d i j ne
  have sub : E ⊆ T := by
    intro y hy
    obtain ⟨i, hi, hit⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp hi).2.2 hit
  have number : (A.card : ℝ) ≤ 3 * m := by
    have total : (∑ i ∈ A, (2:ℝ) / 3 * d) ≤ 2 * m * d := by
      refine le_trans (b := ∑ i ∈ A, ((P.originalPart G L d i).card : ℝ)) ?_ ?_
      · apply sum_le_sum
        intro i hi
        rw [originalPart, card_map]
        linarith only [h.sizes.low i (mem_filter.mp hi).2.1, Nat.cast_nonneg (α := ℝ) d]
      · rw [← Nat.cast_sum, ← card_biUnion dis]
        exact (Nat.cast_le.mpr (card_le_card sub)).trans size
    rw [sum_const, nsmul_eq_mul] at total
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr h.ready.pos : (0:ℝ) < d)
    linarith only [total]
  have off (y) (hy : y ∈ D) (miss : y ∉ D ∩ E) : P.transition G Q x y = 0 := by
    obtain ⟨inside, out⟩ := mem_sdiff.mp hy
    have aux : P.aux G L d y := by
      by_contra active
      obtain ⟨i, ne, hit⟩ := (P.active_cases G L d active).resolve_left out
      have all := (whole i ne).resolve_right fun sep =>
        disjoint_left.mp sep (mem_union_left _ hit) inside
      exact miss (mem_inter.mpr ⟨hy, mem_biUnion.mpr
        ⟨i, mem_filter.mpr ⟨mem_univ _, ne, subset_union_left.trans all⟩, hit⟩⟩)
    rw [transition, Matrix.add_apply, P.extra_live G Q live, add_zero, P.jump_apply]
    exact ite_eq_right fun e => e.2.2 aux
  calc
    _ = ∑ y ∈ D ∩ E, P.transition G Q x y := (sum_subset inter_subset_left off).symm
    _ ≤ ∑ y ∈ E, P.transition G Q x y := sum_le_sum_of_subset_of_nonneg
      inter_subset_right fun y _ _ => h.jump_law.nn x y
    _ ≤ ∑ _i ∈ A, ε₀ := by
      rw [show E = A.biUnion (P.originalPart G L d) from rfl, sum_biUnion dis]
      apply sum_le_sum
      intro i hi
      refine le_trans ?_ (nonexceptional i (mem_filter.mp hi).2.1)
      exact sum_le_sum_of_subset_of_nonneg subset_union_left fun y _ _ => h.jump_law.nn x y
    _ ≤ 3 * m * ε₀ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right number e0

theorem jump_mass (e0 : 0 ≤ ε₀) (scale : 2.5 * b ≤ min ε₁ m)
    (x : P.Vertex G L d) (live : x ∈ P.liveZone G L d)
    (nonexceptional : ∀ i, P.opposite i ≠ i →
      ∑ y ∈ P.originalCore G L d i, P.transition G Q x y ≤ ε₀)
    (U : Finset (P.Vertex G L d)) (size : (U.card : ℝ) ≤ m * d)
    (few : ((U ∩ P.liveZone G L d).card : ℝ) < ε₁ * d)
    (small : cut (P.transition G Q) U ≤ b * d) :
    ∑ y ∈ U, P.transition G Q x y ≤ 10 * ε₁ / γ + 3 * m * ε₀ := by
  have pos (i) (hi : P.opposite i ≠ i) : 0 < P.width i := by
    linarith only [h.sizes.width_low i hi, h.ready.degree]
  obtain ⟨T, _, whole, change, _⟩ :=
    P.round_cut G _ h.jump_law P.width pos (h.sizes.width_bound h.reg) h.jump_cross U
  have delta : ((U ∆ T).card : ℝ) ≤ 2.5 * b * d := by linarith only [change, small]
  have total : (T.card : ℝ) ≤ 2 * m * d := by
    have sub : T ⊆ U ∪ (U ∆ T) := by
      intro y hy
      by_cases inside : y ∈ U
      · exact mem_union_left _ inside
      · exact mem_union_right _ (mem_symmDiff.mpr (.inr ⟨hy, inside⟩))
    have le := (Nat.cast_le (α := ℝ)).mpr ((card_le_card sub).trans (card_union_le _ _))
    rw [Nat.cast_add] at le
    linarith only [le, size, delta,
      mul_le_mul_of_nonneg_right (le_min_iff.mp scale).2 (Nat.cast_nonneg d)]
  let D := T \ P.liveZone G L d
  have left : ((U \ D).card : ℝ) ≤ 2 * ε₁ * d := by
    have sub : U \ D ⊆ (U ∩ P.liveZone G L d) ∪ (U ∆ T) := by
      intro y hy
      obtain ⟨inside, out⟩ := mem_sdiff.mp hy
      by_cases hy : y ∈ P.liveZone G L d
      · exact mem_union_left _ (mem_inter.mpr ⟨inside, hy⟩)
      · exact mem_union_right _ (mem_symmDiff.mpr (.inl
          ⟨inside, fun hit => out (mem_sdiff.mpr ⟨hit, hy⟩)⟩))
    have le := (Nat.cast_le (α := ℝ)).mpr ((card_le_card sub).trans (card_union_le _ _))
    rw [Nat.cast_add] at le
    linarith only [le, few, delta,
      mul_le_mul_of_nonneg_right (le_min_iff.mp scale).1 (Nat.cast_nonneg d)]
  rw [← sum_inter_add_sum_sdiff U D (P.transition G Q x), add_comm]
  refine add_le_add ?_ ((sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun y _ _ => h.jump_law.nn x y)).trans (h.whole_mass e0 x live nonexceptional T whole total))
  have dp := h.ready.pos
  have gp := h.gp
  calc
    _ ≤ ∑ _y ∈ U \ D, 5 / (γ * d) := sum_le_sum fun y _ => h.jump_cap x y
    _ = ((U \ D).card : ℝ) * (5 / (γ * d)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * ε₁ * d * (5 / (γ * d)) := mul_le_mul_of_nonneg_right left (by positivity)
    _ = _ := by field_simp; ring

end TotalColoring.Host.Parts.WalkInput
