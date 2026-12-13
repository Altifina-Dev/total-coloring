import TotalColoring.DivideSumBlocks

/-! Sum the block deviations in the palette division lemma.
The finite geometric sum contributes at most four, and the block
cardinalities weighted by their upper endpoints cost at most twice
the original test weight. -/

namespace TotalColoring.Divide

open Finset
open scoped Classical

private theorem geometric (n : ℕ) :
    ∑ j ∈ range n, (1 / 2 : ℝ) ^ j * ((j : ℝ) + 1) ≤ 4 := by
  let f (j : ℕ) := (1 / 2 : ℝ) ^ j * (2 * j + 4)
  have step (j : ℕ) :
      (1 / 2 : ℝ) ^ j * ((j : ℝ) + 1) = -f (j + 1) - -f j := by
    unfold f
    rw [pow_succ]
    push_cast
    ring
  calc
    _ = ∑ j ∈ range n, (-f (j + 1) - -f j) := sum_congr rfl fun j _ => step j
    _ = -f n - -f 0 := sum_range_sub (fun j => -f j) n
    _ ≤ 4 := by
      have init : f 0 = 4 := by norm_num [f]
      have nn : 0 ≤ f n := by unfold f; positivity
      linarith only [init, nn]

private theorem margin {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) (split : 2 * r ^ 4 = s ^ 4) :
    101 * s ^ 3 ≤ 170 * r ^ 3 := by
  by_contra! h
  have cmp := pow_le_pow_left₀ (by positivity) h.le 4
  have eq := congrArg (fun a : ℝ => a ^ 3) split
  linarith only [cmp, eq, show 0 < s ^ 12 by positivity]

variable {X : Type} [Fintype X] (w : X → ℝ) (tag : X → Bool) {s r : ℝ}

theorem block_mass (j : ℕ) :
    ((block w j).card : ℝ) * (1 / 2 : ℝ) ^ j ≤ 2 * ∑ x ∈ block w j, w x := by
  rw [← nsmul_eq_mul, ← sum_const, mul_sum]
  exact sum_le_sum fun x hx => by linarith only [(mem_block.mp hx).1]

variable (hs : 85 ≤ s) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (total : (∑ x, w x) ≤ s ^ 4 + 85 * s ^ 3)
    (good : ∀ j, |(∑ x ∈ block w j, if tag x then w x else 0) -
        (∑ x ∈ block w j, w x) / 2| ≤
      (1 / 2 : ℝ) ^ j * (((block w j).card : ℝ) / s + s ^ 3 * ((j : ℝ) + 1)))

include hs hw total good in
theorem deviation :
    |(∑ x, if tag x then w x else 0) - (∑ x, w x) / 2| ≤ 8 * s ^ 3 := by
  obtain ⟨n, stop⟩ := block_cutoff (fun _ : Unit => w)
  have pos : 0 < s := by linarith only [hs]
  let M (j : ℕ) := ∑ x ∈ block w j, w x
  let H (j : ℕ) := ∑ x ∈ block w j, if tag x then w x else 0
  have all : ∑ j ∈ range n, M j = ∑ x, w x :=
    sum_blocks hw (stop ()) w (fun _ h => h)
  have half : ∑ j ∈ range n, H j = ∑ x, if tag x then w x else 0 :=
    sum_blocks hw (stop ()) (fun x => if tag x then w x else 0) (fun _ h => by simp [h])
  have piece (j : ℕ) :
      |H j - M j / 2| ≤ (2 / s) * M j + s ^ 3 * ((1 / 2 : ℝ) ^ j * ((j : ℝ) + 1)) := by
    have mass : ((block w j).card : ℝ) * (1 / 2 : ℝ) ^ j ≤ 2 * M j := block_mass w j
    refine (good j).trans ?_
    have bound := div_le_div_of_nonneg_right mass pos.le
    simp only [div_eq_mul_inv] at bound ⊢
    linarith only [bound]
  have budget : (2 / s) * (∑ x, w x) ≤ 4 * s ^ 3 := by
    have cap : (∑ x, w x) ≤ 2 * s ^ 4 := by
      linarith only [total, mul_le_mul_of_nonneg_right hs (show 0 ≤ s ^ 3 by positivity)]
    refine (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 2 / s)).trans_eq ?_
    field_simp
    ring
  have mean : (∑ j ∈ range n, M j / 2) = (∑ j ∈ range n, M j) / 2 := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [← half, ← all, ← mean, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => piece j)).trans ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, all]
  linarith only [budget, mul_le_mul_of_nonneg_left (geometric n) (show 0 ≤ s ^ 3 by positivity)]

include hs hw total in
theorem halves (hr : 0 ≤ r) (split : 2 * r ^ 4 = s ^ 4)
    (bound : ∀ j, |(∑ x ∈ block w j, if tag x then w x else 0) -
        (∑ x ∈ block w j, w x) / 2| ≤
      (1 / 2 : ℝ) ^ j * (((block w j).card : ℝ) / s + s ^ 3 * ((j : ℝ) + 1)))
    (b : Bool) : (∑ x, if tag x = b then w x else 0) ≤ r ^ 4 + 85 * r ^ 3 := by
  have cmp := margin (by linarith only [hs]) hr split
  have gap := abs_le.mp (deviation w tag hs hw total bound)
  cases b
  · have partition : (∑ x, if tag x = false then w x else 0) +
        (∑ x, if tag x then w x else 0) = ∑ x, w x := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => by cases tag x <;> simp
    linarith only [total, cmp, split, partition, gap.1]
  · linarith only [total, cmp, split, gap.2]

end TotalColoring.Divide
