import TotalColoring.KernelShortcutEntries

/-! Section 7. A lower bound on the larger deficit controls the
entries. The difference of deficits controls the lost mass of a
completed row. -/

namespace TotalColoring.Host.Parts

open Finset Matrix StoppedWalk
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {L γ η m : ℝ} {d : ℕ}
    (F : Matrix (P.Vertex G L d) (P.Vertex G L d) ℝ)

theorem jumpMax_lower (i : I) (enough : (9 / 10 + 2 * η) * d ≤ ((P.part i).card : ℝ))
    (total : ∑ x ∈ P.originalPart G L d i, ∑ y, F x y ≤ 2 * η * d) :
    9 / 10 * (d : ℝ) ≤ P.jumpMax G F i := by
  refine le_max_of_le_left ?_
  rw [P.jumpDeficit_eq]
  linarith only [enough, total]

theorem jumpMax_upper (hF : Kernel F) (i : I) :
    P.jumpMax G F i ≤ max ((P.part i).card : ℝ) ((P.part (P.opposite i)).card : ℝ) := by
  have cap (j : I) : P.jumpDeficit G F j ≤ ((P.part j).card : ℝ) := by
    rw [P.jumpDeficit_eq]
    exact sub_le_self _ (sum_nonneg fun x _ => sum_nonneg fun y _ => hF.nn x y)
  exact max_le_max (cap _) (cap _)

variable {i : I} {x y : P.Vertex G L d}

theorem jumpShortcut_le (hF : Kernel F) (dp : 0 < d) (paired : P.opposite i ≠ i)
    (hx : x ∈ P.originalPart G L d i) (hy : y ∈ P.originalPart G L d (P.opposite i))
    (low : 9 / 10 * (d : ℝ) ≤ P.jumpMax G F i) :
    P.jumpShortcut G F x y ≤ 1 / (9 / 10 * (d : ℝ)) := by
  have unit (z) : 1 - ∑ t, F z t ≤ 1 :=
    sub_le_self _ (sum_nonneg fun t _ => hF.nn z t)
  have pos : 0 < 9 / 10 * (d : ℝ) := by positivity
  have num := (mul_le_of_le_one_left (sub_nonneg.mpr (hF.row y)) (unit x)).trans (unit y)
  rw [P.jumpShortcut_eq G F paired hx hy, div_le_div_iff₀ (pos.trans_le low) pos]
  exact mul_le_mul num low pos.le zero_le_one

theorem jumpShortcut_bounds (hF : Kernel F) (dp : 0 < d) (paired : P.opposite i ≠ i)
    (hx : x ∈ P.originalPart G L d i) (hy : y ∈ P.originalPart G L d (P.opposite i))
    (low : 9 / 10 * (d : ℝ) ≤ P.jumpMax G F i) (high : P.jumpMax G F i ≤ m)
    (gx : ∑ z, F x z ≤ 2 / 10000) (gy : ∑ z, F y z ≤ 2 / 10000) :
    99 / 100 / m ≤ P.jumpShortcut G F x y ∧
    P.jumpShortcut G F x y ≤ 1 / (9 / 10 * (d : ℝ)) := by
  refine ⟨?_, P.jumpShortcut_le G F hF dp paired hx hy low⟩
  have pos : 0 < P.jumpMax G F i := lt_of_lt_of_le (by positivity) low
  have base : (99 / 100 : ℝ) ≤ (1 - 2 / 10000) * (1 - 2 / 10000) := by norm_num
  have large : 99 / 100 ≤ (1 - ∑ z, F x z) * (1 - ∑ z, F y z) :=
    base.trans (mul_le_mul (sub_le_sub_left gx 1) (sub_le_sub_left gy 1)
      (by norm_num) (sub_nonneg.mpr (hF.row x)))
  rw [P.jumpShortcut_eq G F paired hx hy, div_le_div_iff₀ (pos.trans_le high) pos]
  exact mul_le_mul large high pos.le (le_trans (by norm_num) large)

theorem jump_row_lower (hF : Kernel F) (dp : 0 < d) (lp : 1 ≤ L) (gp : 0 < γ)
    (paired : P.opposite i ≠ i) (hx : x ∈ P.originalPart G L d i)
    (low : 9 / 10 * (d : ℝ) ≤ P.jumpMax G F i)
    (gap : |(∑ x ∈ P.originalPart G L d i, ∑ y, F x y) -
      (∑ x ∈ P.originalPart G L d (P.opposite i), ∑ y, F x y) -
      (((P.part i).card : ℝ) - (P.part (P.opposite i)).card)| ≤ 51 * (L + 2) / γ) :
    1 - 57 * (L + 2) / (γ * d) ≤ ∑ y, (F + P.jumpShortcut G F) x y := by
  let D := P.jumpMax G F i
  let b := P.jumpDeficit G F (P.opposite i)
  have Dp : 0 < D := lt_of_lt_of_le (by positivity) low
  have lp' : 0 ≤ L + 2 := by linarith only [lp]
  have loss : D - b ≤ 51 * (L + 2) / γ := by
    rw [sub_le_iff_le_add]
    refine max_le ?_ (le_add_of_nonneg_left (by positivity))
    unfold b
    rw [P.jumpDeficit_eq, P.jumpDeficit_eq]
    linarith only [(abs_le.mp gap).1]
  have cap : (D - b) / D ≤ 57 * (L + 2) / (γ * d) := by
    rw [div_le_div_iff₀ Dp (by positivity)]
    have first := mul_le_mul_of_nonneg_right ((le_div_iff₀ gp).mp loss) (Nat.cast_nonneg d)
    have second := mul_le_mul_of_nonneg_left low lp'
    change (D - b) * (γ * d) ≤ 57 * (L + 2) * P.jumpMax G F i
    linarith only [first, second, mul_nonneg lp' (Nat.cast_nonneg d)]
  have share : b / D ≤ 1 := div_le_one_of_le₀ (le_max_right _ _) Dp.le
  have cost := mul_le_of_le_one_right (sum_nonneg (s := univ) fun z _ => hF.nn x z) share
  rw [P.jump_row G F paired hx, mul_div_assoc _ _ (P.jumpMax G F i)]
  rw [sub_div, div_self Dp.ne'] at cap
  change _ ≤ (∑ y, F x y) + (1 - ∑ y, F x y) * (b / D)
  linarith only [cap, cost]

theorem jump_entry_bound (hF : Kernel F) (dp : 0 < d) (gp : 0 < γ) (gl : γ ≤ 1)
    (low : ∀ i, P.opposite i ≠ i → 9 / 10 * (d : ℝ) ≤ P.jumpMax G F i)
    (entry : ∀ x y, F x y ≤ 5 / (γ * d))
    (zero : ∀ i, P.opposite i ≠ i → ∀ x ∈ P.originalPart G L d i,
      ∀ y ∈ P.originalPart G L d (P.opposite i), F x y = 0)
    (x y : P.Vertex G L d) : (F + P.jumpShortcut G F) x y ≤ 5 / (γ * d) := by
  rw [Matrix.add_apply]
  by_cases miss : P.jumpShortcut G F x y = 0
  · rw [miss, add_zero]
    exact entry x y
  obtain ⟨i, paired, hx, hy⟩ := P.jumpShortcut_ne G F miss
  rw [zero i paired x hx y hy, zero_add]
  refine (P.jumpShortcut_le G F hF dp paired hx hy (low i paired)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have nn := Nat.cast_nonneg (α := ℝ) d
  linarith only [mul_le_mul_of_nonneg_right gl nn, nn]

end TotalColoring.Host.Parts
