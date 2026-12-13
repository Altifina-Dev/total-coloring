import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The dyadic blocks of a finite family have a common finite cutoff.
Each positive weight at most one belongs to exactly one block. -/

namespace TotalColoring.Divide

open Finset
open scoped Classical
noncomputable section

variable {X I : Type} [Fintype X]

def block (w : X → ℝ) (j : ℕ) : Finset X :=
  univ.filter fun x => (1 / 2 : ℝ) ^ j / 2 < w x ∧ w x ≤ (1 / 2 : ℝ) ^ j

theorem mem_block {w : X → ℝ} {x : X} {j : ℕ} :
    x ∈ block w j ↔ (1 / 2 : ℝ) ^ j / 2 < w x ∧ w x ≤ (1 / 2 : ℝ) ^ j := by
  simp only [block, mem_filter, mem_univ, true_and]

theorem block_cutoff [Fintype I] (w : I → X → ℝ) :
    ∃ n : ℕ, ∀ i j, n ≤ j → block (w i) j = ∅ := by
  have stop (i : I) (x : X) : ∃ n : ℕ, ∀ j ≥ n, x ∉ block (w i) j := by
    by_cases h : 0 < w i x
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h (show (1 / 2 : ℝ) < 1 by norm_num)
      refine ⟨n, fun j hj hx => ?_⟩
      exact hn.not_ge ((mem_block.mp hx).2.trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj))
    · exact ⟨0, fun j _ hx => h (lt_trans (by positivity) (mem_block.mp hx).1)⟩
  choose n hn using stop
  refine ⟨∑ i, ∑ x, n i x, ?_⟩
  intro i j hj
  apply eq_empty_of_forall_notMem
  intro x
  have lo : n i x ≤ ∑ y, n i y := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x)
  have hi : (∑ y, n i y) ≤ ∑ a, ∑ y, n a y :=
    single_le_sum (f := fun a => ∑ y, n a y) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact hn i x j (lo.trans (hi.trans hj))

theorem exists_block {w : X → ℝ} {x : X} (pos : 0 < w x) (le : w x ≤ 1) :
    ∃ j, x ∈ block w j := by
  have h := exists_pow_lt_of_lt_one pos (show (1 / 2 : ℝ) < 1 by norm_num)
  have ne : Nat.find h ≠ 0 := by
    intro eq
    have low := Nat.find_spec h
    rw [eq, pow_zero] at low
    exact low.not_ge le
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero ne
  have high : w x ≤ (1 / 2 : ℝ) ^ j := le_of_not_gt (Nat.find_min h (by omega))
  have low := Nat.find_spec h
  rw [hj, pow_succ, mul_one_div] at low
  exact ⟨j, mem_block.mpr ⟨low, high⟩⟩

theorem block_unique {w : X → ℝ} {x : X} {j k : ℕ}
    (hj : x ∈ block w j) (hk : x ∈ block w k) : j = k := by
  have no {a b : ℕ} (ha : x ∈ block w a) (hb : x ∈ block w b) (h : a < b) : False := by
    have upper : w x ≤ (1 / 2 : ℝ) ^ (a + 1) :=
      (mem_block.mp hb).2.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
    rw [pow_succ, mul_one_div] at upper
    exact (mem_block.mp ha).1.not_ge upper
  exact le_antisymm (le_of_not_gt (no hk hj)) (le_of_not_gt (no hj hk))

theorem sum_blocks {w : X → ℝ} {n : ℕ} (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (stop : ∀ j, n ≤ j → block w j = ∅) (f : X → ℝ) (off : ∀ x, w x = 0 → f x = 0) :
    ∑ j ∈ range n, ∑ x ∈ block w j, f x = ∑ x, f x := by
  have dis : (range n : Set ℕ).PairwiseDisjoint (block w) := by
    intro j _ k _ ne
    exact disjoint_left.mpr fun _ hj hk => ne (block_unique hj hk)
  rw [← sum_biUnion dis]
  apply sum_subset (subset_univ _)
  intro x _ no
  apply off
  by_contra nz
  obtain ⟨j, hj⟩ := exists_block (lt_of_le_of_ne (hw x).1 (Ne.symm nz)) (hw x).2
  have lt : j < n := by
    by_contra! h
    rw [stop j h] at hj
    exact notMem_empty _ hj
  exact no (mem_biUnion.mpr ⟨j, mem_range.mpr lt, hj⟩)

end
end TotalColoring.Divide
