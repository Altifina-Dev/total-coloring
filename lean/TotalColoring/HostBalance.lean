import TotalColoring.HostSums

/-!
# Correcting column degrees

A unit transfer preserves every row size and removes a unit of total
deficit. A rectangle gains at most one edge in the transfer. Minimize
deficit subject to keeping these inequalities for all rectangles.
-/

namespace TotalColoring.Host

open Finset
open scoped Classical

noncomputable section

variable {X Z : Type} [DecidableEq Z]

def transfer (F : X → Finset Z) (x : X) (z w : Z) : X → Finset Z :=
  Function.update F x (insert w ((F x).erase z))

theorem transfer_size (F : X → Finset Z) {x : X} {z w : Z}
    (hz : z ∈ F x) (hw : w ∉ F x) (y : X) : (transfer F x z w y).card = (F y).card := by
  by_cases h : y = x
  · have fresh : w ∉ (F x).erase z := fun a => hw (mem_erase.mp a).2
    rw [h, transfer, Function.update_self, card_insert_of_notMem fresh, card_erase_add_one hz]
  · rw [transfer, Function.update_of_ne h]

theorem transfer_col (F : X → Finset Z) {x : X} {z w : Z}
    (hz : z ∈ F x) (hw : w ∉ F x) (A : Finset X) (v : Z) :
    colSum (transfer F x z w) A v = colSum F A v +
      (if x ∈ A then (if v = w then 1 else 0) - (if v = z then 1 else 0) else 0) := by
  let change := (if v = w then (1 : ℝ) else 0) - (if v = z then 1 else 0)
  have one (y : X) : hit (transfer F x z w y) v = hit (F y) v +
      if y = x then change else 0 := by
    by_cases h : y = x
    · have hne : w ≠ z := fun e => hw (e.symm ▸ hz)
      subst y
      rw [transfer, Function.update_self]
      by_cases a : v = w
      · simp [hit, change, a, hw, hne]
      by_cases b : v = z
      · simp [hit, change, b, hz, hne.symm]
      simp [hit, change, a, b]
    · simp [transfer, h]
  unfold colSum
  simp_rw [one]
  rw [sum_add_distrib, sum_ite_eq']

theorem transfer_count (F : X → Finset Z) {x : X} {z w : Z}
    (hz : z ∈ F x) (hw : w ∉ F x) (A : Finset X) (B : Finset Z) :
    count (transfer F x z w) A B ≤ count F A B + 1 := by
  unfold count
  simp_rw [transfer_col F hz hw]
  by_cases hx : x ∈ A
  · simp only [hx, ↓reduceIte, sum_add_distrib, sum_sub_distrib, sum_ite_eq']
    split_ifs <;> linarith
  · simp [hx]

variable [Fintype X]

def column (F : X → Finset Z) (z : Z) : Finset X := univ.filter fun x => z ∈ F x

theorem column_card (F : X → Finset Z) (z : Z) :
    colSum F univ z = (column F z).card := by
  unfold colSum hit
  rw [← sum_filter]
  simp [column]

variable [Fintype Z]

def deficit (F : X → Finset Z) (d : ℕ) : ℝ :=
  ∑ z, max ((d : ℝ) - colSum F univ z) 0

theorem deficit_nonneg (F : X → Finset Z) (d : ℕ) : 0 ≤ deficit F d :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem deficit_le (F : X → Finset Z) (d : ℕ) :
    deficit F d ≤ ∑ z, |colSum F univ z - d| :=
  sum_le_sum fun z _ => max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)

theorem transfer_deficit (F : X → Finset Z) {x : X} {z w : Z} {d : ℕ}
    (hz : z ∈ F x) (hw : w ∉ F x)
    (over : (d : ℝ) < colSum F univ z) (under : colSum F univ w < d) :
    deficit (transfer F x z w) d = deficit F d - 1 := by
  have above : (d : ℝ) + 1 ≤ colSum F univ z := by
    rw [column_card] at over ⊢
    exact_mod_cast Nat.succ_le_of_lt (show d < (column F z).card by exact_mod_cast over)
  have below : colSum F univ w + 1 ≤ d := by
    rw [column_card] at under ⊢
    exact_mod_cast Nat.succ_le_of_lt (show (column F w).card < d by exact_mod_cast under)
  have ne : w ≠ z := fun e => hw (e.symm ▸ hz)
  have one (v : Z) : max ((d : ℝ) - colSum (transfer F x z w) univ v) 0 =
      max ((d : ℝ) - colSum F univ v) 0 - (if v = w then 1 else 0) := by
    rw [transfer_col F hz hw, ite_eq_left (mem_univ _)]
    by_cases a : v = w
    · rw [a, ite_eq_left rfl, ite_eq_right ne, max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    by_cases b : v = z
    · rw [b, ite_eq_right ne.symm, ite_eq_left rfl, max_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring
    simp [a, b]
  simp only [deficit, one, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte]

theorem excess_and_deficit (F : X → Finset Z) {d : ℕ}
    (total : mass F univ = Fintype.card Z * (d : ℝ))
    (bad : ¬ ∀ z, colSum F univ z = d) :
    (∃ z, (d : ℝ) < colSum F univ z) ∧ (∃ w, colSum F univ w < d) := by
  have eq : ∑ z, colSum F univ z = ∑ _ : Z, (d : ℝ) := by
    rw [sum_colSum, total, sum_const, card_univ, nsmul_eq_mul]
  constructor
  · by_contra! h
    apply bad
    intro z
    exact (h z).antisymm (le_of_not_gt fun a =>
      (sum_lt_sum (s := univ) (fun v _ => h v) ⟨z, mem_univ _, a⟩).ne eq)
  · by_contra! h
    apply bad
    intro z
    exact le_antisymm (le_of_not_gt fun a =>
      (sum_lt_sum (s := univ) (fun v _ => h v) ⟨z, mem_univ _, a⟩).ne eq.symm) (h z)

/-- Correction costs at most the initial total deficit in every rectangle. -/
theorem balance (F : X → Finset Z) {d : ℕ}
    (total : mass F univ = Fintype.card Z * (d : ℝ)) :
    ∃ T : X → Finset Z, (∀ x, (T x).card = (F x).card) ∧
      (∀ z, colSum T univ z = d) ∧
      ∀ A B, count T A B ≤ count F A B + deficit F d := by
  let good := fun T : X → Finset Z => (∀ x, (T x).card = (F x).card) ∧
    ∀ A B, count T A B + deficit T d ≤ count F A B + deficit F d
  let choices := univ.filter good
  have yes : F ∈ choices := mem_filter.mpr ⟨mem_univ _, fun _ => rfl, fun _ _ => le_rfl⟩
  obtain ⟨T, ht, best⟩ := exists_min_image choices (fun T => deficit T d) ⟨F, yes⟩
  obtain ⟨width, bound⟩ := (mem_filter.mp ht).2
  refine ⟨T, width, ?_, fun A B => le_trans (le_add_of_nonneg_right (deficit_nonneg T d))
    (bound A B)⟩
  by_contra bad
  have totalT : mass T univ = Fintype.card Z * (d : ℝ) := by
    simp only [mass, width] at total ⊢
    exact total
  obtain ⟨⟨z, hz⟩, w, hw⟩ := excess_and_deficit T totalT bad
  have ns : ¬ column T z ⊆ column T w := by
    intro sub
    have lt := lt_trans hw hz
    rw [column_card, column_card] at lt
    exact lt.not_ge (by exact_mod_cast card_le_card sub)
  obtain ⟨x, h1, h2⟩ := not_subset.mp ns
  simp only [column, mem_filter, mem_univ, true_and] at h1 h2
  have cost := transfer_deficit T h1 h2 hz hw
  have allow : transfer T x z w ∈ choices := by
    refine mem_filter.mpr ⟨mem_univ _, fun y => (transfer_size T h1 h2 y).trans (width y), ?_⟩
    intro A B
    linarith only [transfer_count T h1 h2 A B, cost, bound A B]
  linarith only [cost, best _ allow]

end

end TotalColoring.Host
