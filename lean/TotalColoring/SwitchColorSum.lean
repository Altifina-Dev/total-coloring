import TotalColoring.SwitchMatching

/-! For a fixed color the selected paths visit disjoint vertex sets.
A signed change computed on each path therefore adds without overlap.
Summing absolute changes over colors costs at most one unit per terminal
in the support of the test function. -/

namespace TotalColoring.Oriented.System

open Finset
open scoped Classical

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {G : SimpleGraph V} {S : Finset V} {n : ℕ} {T τ : ℝ} {D : System C S n T τ}
    {H : Transfers V C} {A : Classes G C} {K : Trial V C n → Prop}
    (F : D.Pack H K) (R : D.Realization H A) (f : V → ℝ)
    (path : ∀ p, K p →
      (∑ x ∈ visits p, if (F.switched R).free p.1 x then f x else 0) -
        (∑ x ∈ visits p, if A.free p.1 x then f x else 0) = f p.2.2.1)

include path

theorem Pack.color_sum (c : C) :
    (∑ x, if (F.switched R).free c x then f x else 0) -
      (∑ x, if A.free c x then f x else 0) =
      ∑ p, if K p ∧ p.1 = c then f p.2.2.1 else 0 := by
  let s := univ.filter (fun p => K p ∧ p.1 = c)
  let g (x : V) := (if (F.switched R).free c x then f x else 0) -
    (if A.free c x then f x else 0)
  have dis : (s : Set (Trial V C n)).PairwiseDisjoint visits := by
    intro p hp q hq ne
    obtain ⟨kp, cp⟩ := (mem_filter.mp hp).2
    obtain ⟨kq, cq⟩ := (mem_filter.mp hq).2
    exact disjoint_left.mpr fun _ xp xq => ne (F.same kp kq (cp.trans cq.symm) xp xq)
  calc
    _ = ∑ x ∈ s.biUnion visits, g x := by
      rw [← sum_sub_distrib]
      symm
      apply sum_subset (subset_univ _)
      intro x _ no
      have off : ¬changed K c x := by
        rintro ⟨p, hp, hc, hx⟩
        exact no (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hp, hc⟩, hx⟩)
      simp only [g, F.free_off R off, sub_self]
    _ = ∑ p ∈ s, ∑ x ∈ visits p, g x := sum_biUnion dis
    _ = ∑ p ∈ s, f p.2.2.1 := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨kp, cp⟩ := (mem_filter.mp hp).2
      have localSum := path p kp
      rw [cp, ← sum_sub_distrib] at localSum
      exact localSum
    _ = _ := by rw [show s = univ.filter (fun p => K p ∧ p.1 = c) from rfl, sum_filter]

theorem Pack.abs_color_sum (U : Finset V) (bounded : ∀ x ∈ U, |f x| ≤ 1)
    (off : ∀ x ∉ U, f x = 0) :
    (∑ c, |(∑ x, if (F.switched R).free c x then f x else 0) -
      (∑ x, if A.free c x then f x else 0)|) ≤
      ((univ.filter fun p => K p ∧ p.2.2.1 ∈ U).card : ℝ) := by
  simp_rw [F.color_sum R f path]
  calc
    _ ≤ ∑ c, ∑ p, |if K p ∧ p.1 = c then f p.2.2.1 else 0| :=
      sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = ∑ p, if K p then |f p.2.2.1| else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_eq_single p.1]
      · by_cases hp : K p <;> simp [hp]
      · intro c _ ne
        simp [Ne.symm ne]
      · simp
    _ ≤ ∑ p, if K p ∧ p.2.2.1 ∈ U then (1 : ℝ) else 0 := by
      refine sum_le_sum fun p _ => ?_
      by_cases hp : K p
      · by_cases hu : p.2.2.1 ∈ U
        · simpa only [hp, hu, and_self, ite_true] using bounded _ hu
        · simp [hp, hu, off _ hu]
      · simp [hp]
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

end TotalColoring.Oriented.System
