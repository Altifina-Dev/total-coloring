import TotalColoring.FlowChoiceLocal
import TotalColoring.FlowChoiceLaw

/-! A conflict on an unordered pair of variables is charged just
once at each end. Its price uses the conditional partner mass. -/

namespace TotalColoring.FlowChoice

open Finset Selection
open scoped Classical

variable {I A : Type} [DecidableEq I] (C : I → A → I → A → Prop)

def clash (S : Finset I) (x : I → A) : Prop :=
  ∃ i j, i ≠ j ∧ S = {i, j} ∧ C i (x i) j (x j)

theorem clash_local (S : Finset I) : Depends S (clash C S) := by
  intro x y agree
  apply exists_congr
  intro i
  apply exists_congr
  intro j
  refine and_congr_right fun _ => and_congr_right fun eq => ?_
  rw [agree i (by simp [eq]), agree j (by simp [eq])]

variable (sym : ∀ i a j b, C i a j b → C j b i a)

include sym

theorem partner {S : Finset I} {x : I → A} {i : I} (hi : i ∈ S) (bad : clash C S x) :
    ∃ j, j ≠ i ∧ S = {i, j} ∧ C i (x i) j (x j) := by
  obtain ⟨j, k, ne, rfl, hit⟩ := bad
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact ⟨k, ne.symm, rfl, hit⟩
  · exact ⟨j, ne, pair_comm _ _, sym _ _ _ _ hit⟩

variable [Fintype I] [Fintype A] (D : Source I A)

theorem clash_price (i j : I) (ne : i ≠ j) :
    price D (clash C) {i, j} ≤ 4 * ∑ a, D.atom i a * chance D j (C i a j) := by
  have less : D.law.prob (clash C {i, j}) ≤ D.law.prob (fun x => C i (x i) j (x j)) := by
    apply D.law.prob_mono
    intro x hit
    obtain ⟨k, diff, eq, conflict⟩ := partner C sym (mem_insert_self i {j}) hit
    have mem : k ∈ ({i, j} : Finset I) := eq.symm ▸ (by simp : k ∈ ({i, k} : Finset I))
    have same := (mem_insert.mp mem).resolve_left diff
    rwa [mem_singleton.mp same] at conflict
  rw [price, card_pair ne, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left (less.trans (two_hits D i j ne (fun a => C i a j)))
    (by norm_num)

theorem clash_cost {p : ℝ} (i : I)
    (cap : ∀ a, 0 < D.atom i a → ∑ j ∈ univ.erase i, chance D j (C i a j) ≤ p) :
    ∑ S ∈ row i, price D (clash C) S ≤ 4 * p := by
  let T := (univ.erase i).image fun j => ({i, j} : Finset I)
  have sub : T ⊆ row i := by
    intro S hs
    obtain ⟨j, _, rfl⟩ := mem_image.mp hs
    exact mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _⟩
  have off (S : Finset I) (hs : S ∈ row i) (miss : S ∉ T) : price D (clash C) S = 0 := by
    have none (x : I → A) : ¬clash C S x := by
      intro bad
      obtain ⟨j, ne, eq, _⟩ := partner C sym (mem_filter.mp hs).2 bad
      exact miss (mem_image.mpr ⟨j, mem_erase.mpr ⟨ne, mem_univ _⟩, eq.symm⟩)
    simp [price, Law.prob, none]
  have inj : Set.InjOn (fun j => ({i, j} : Finset I)) (↑(univ.erase i) : Set I) := by
    intro j hj k _ eq
    change ({i, j} : Finset I) = {i, k} at eq
    have mem : j ∈ ({i, k} : Finset I) := eq ▸ (by simp : j ∈ ({i, j} : Finset I))
    exact mem_singleton.mp ((mem_insert.mp mem).resolve_left (mem_erase.mp hj).1)
  rw [← sum_subset sub off]
  unfold T
  rw [sum_image inj]
  refine (sum_le_sum fun j hj => clash_price C sym D i j (mem_erase.mp hj).1.symm).trans ?_
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (avg_bound D i _ cap) (by norm_num)

end TotalColoring.FlowChoice
