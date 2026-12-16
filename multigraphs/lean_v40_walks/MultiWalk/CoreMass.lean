import TotalColoring.KernelRoundSets

/-! The parts of a high level carrying more than half of a core
meet only a bounded number of cores. The small intersections are
charged to the cost of rounding. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

def full (C : I → Finset V) (U : Finset V) : Finset I :=
  univ.filter (fun i => (C i \ U).card ≤ (C i ∩ U).card)

omit [Fintype V] [Fintype I] in
theorem blocks_sum (C : I → Finset V) (U : Finset V) (F : V → ℝ)
    (dis : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (J : Finset I) :
    (∑ i ∈ J, ∑ y ∈ C i ∩ U, F y) = ∑ y ∈ J.biUnion (fun i => C i ∩ U), F y := by
  symm
  apply sum_biUnion
  intro i _ j _ ne
  exact (dis i j ne).mono inter_subset_left inter_subset_left

omit [Fintype V] in
theorem full_card {C : I → Finset V} {U : Finset V} {D N : ℝ} (dp : 0 < D)
    (dis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (large : ∀ i, 0.49 * D ≤ (C i).card) (size : (U.card : ℝ) ≤ N * D) :
    ((full C U).card : ℝ) ≤ 6 * N := by
  have bound (i) (hi : i ∈ full C U) : D ≤ 6 * ((C i ∩ U).card : ℝ) := by
    have e := card_sdiff_add_card_inter (C i) U
    have many := (mem_filter.mp hi).2
    have d : ((C i).card : ℝ) ≤ 2 * ((C i ∩ U).card : ℝ) := by
      exact_mod_cast (show (C i).card ≤ 2 * (C i ∩ U).card by omega)
    linarith only [dp,d,large i]
  have sub : (full C U).biUnion (fun i => C i ∩ U) ⊆ U := by
    intro x hx
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp h).2
  have count : (∑ i ∈ full C U, ((C i ∩ U).card : ℝ)) ≤ N * D := by
    have r := blocks_sum C U (fun _ => 1) dis (full C U)
    simp only [sum_const, nsmul_eq_mul, mul_one] at r
    rw [r]
    exact (Nat.cast_le.mpr (card_le_card sub)).trans size
  have b := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul,← mul_sum] at b
  exact le_of_mul_le_mul_right (by linarith only [count,b]) dp

omit [Fintype V] in
theorem core_mass {C : I → Finset V} {U : Finset V} {p ε : ℝ} (F : V → ℝ)
    (pos : ∀ y, 0 ≤ F y) (cap : ∀ y, F y ≤ p) (pn : 0 ≤ p)
    (light : ∀ i, ∑ y ∈ C i, F y ≤ ε) :
    ∑ i, ∑ y ∈ C i ∩ U, F y ≤
      (full C U).card * ε + p * ∑ i, min ((C i ∩ U).card : ℝ) ((C i \ U).card : ℝ) := by
  have one (i) :
      ∑ y ∈ C i ∩ U, F y ≤ (if i ∈ full C U then ε else 0) +
        p * min ((C i ∩ U).card : ℝ) ((C i \ U).card : ℝ) := by
    split
    · exact (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun y _ _ => pos y)).trans
        ((light i).trans (le_add_of_nonneg_right (by positivity)))
    next hi =>
      have lt : (C i ∩ U).card < (C i \ U).card := by simpa [full] using hi
      rw [zero_add, min_eq_left (Nat.cast_le.mpr lt.le)]
      refine (sum_le_sum (s := C i ∩ U) (fun y _ => cap y)).trans_eq ?_
      rw [sum_const,nsmul_eq_mul,mul_comm]
  have r := sum_le_sum (s := univ) (fun i _ => one i)
  rwa [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    nsmul_eq_mul,← mul_sum] at r

omit [Fintype V] in
theorem all_mass {C : I → Finset V} {U W : Finset V} (F : V → ℝ) (pos : ∀ y, 0 ≤ F y)
    (dis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (cover : ∀ y, y ∈ W ∨ ∃ i, y ∈ C i) :
    ∑ y ∈ U, F y ≤ (∑ y ∈ U ∩ W, F y) + ∑ i, ∑ y ∈ C i ∩ U, F y := by
  rw [blocks_sum C U F dis univ]
  let Z := univ.biUnion (fun i => C i ∩ U)
  have sub : U ⊆ (U ∩ W) ∪ Z := by
    intro y hy
    rcases cover y with h|⟨i,hi⟩
    · exact mem_union_left _ (mem_inter.mpr ⟨hy,h⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨hi,hy⟩⟩)
  refine (sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => pos y)).trans ?_
  have nonneg : 0 ≤ ∑ y ∈ (U ∩ W) ∩ Z, F y := sum_nonneg fun y _ => pos y
  exact (le_add_of_nonneg_right nonneg).trans_eq sum_union_inter

end
end MultiTotal.Walk
