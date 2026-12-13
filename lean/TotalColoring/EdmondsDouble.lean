import TotalColoring.EdmondsCopies

/-! Section 3. For an odd set in the two copies, their projections
disagree on a nonempty set X. Each edge leaving X crosses in at
least one copy. Large X already supplies enough weight in links. -/

namespace TotalColoring.Edmonds

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V]

private def side (Y : Finset (Bool × V)) (i : Bool) : Finset V :=
  univ.filter fun x => (i, x) ∈ Y

private def different (Y : Finset (Bool × V)) : Finset V :=
  univ.filter fun x => ¬(x ∈ side Y false ↔ x ∈ side Y true)

private theorem mem_different {Y : Finset (Bool × V)} {x : V} :
    x ∈ different Y ↔ ¬(x ∈ side Y false ↔ x ∈ side Y true) := by
  simp [different]

private theorem odd_different (Y : Finset (Bool × V)) (odd : Odd Y.card) :
    (different Y).Nonempty := by
  have count : Y.card = (side Y true).card + (side Y false).card := by
    calc
      _ = ∑ p : Bool × V, if p ∈ Y then 1 else 0 := by
        rw [← card_filter, filter_mem_eq_inter, univ_inter]
      _ = _ := by rw [Fintype.sum_prod_type, Fintype.sum_bool, ← card_filter, ← card_filter]; rfl
  by_contra no
  have eq : side Y false = side Y true := by
    ext x
    exact by_contra fun h => no ⟨x, mem_different.mpr h⟩
  rw [eq] at count
  exact Nat.not_even_iff_odd.mpr odd ⟨_, count⟩

variable [Fintype E] (l r : E → V)

private theorem total_cross (Y : Finset (Bool × V)) (a b : ℝ) :
    wt (cost a b) (cross (first l) (last r) Y) =
      (((cross l r (side Y true)).card + (cross l r (side Y false)).card : ℕ) : ℝ) * a +
        (different Y).card * b := by
  rw [wt, cross, sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [← sum_filter, ← sum_filter, ← sum_filter]
  simp [first, last, cost, cross, side, different, nsmul_eq_mul, add_mul]
  congr 6

private theorem original_cross (Y : Finset (Bool × V)) :
    (cross l r (different Y)).card ≤
      (cross l r (side Y true)).card + (cross l r (side Y false)).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro e he
  rw [mem_union, mem_cross, mem_cross]
  by_contra no
  have a := not_not.mp (not_or.mp no).1
  have b := not_not.mp (not_or.mp no).2
  apply mem_cross.mp he
  rw [mem_different, mem_different, a, b]

private theorem singleton_cross {k : ℕ} (deg : ∀ x, (cross l r {x}).card = k)
    (a b : ℝ) (p : Bool × V) :
    wt (cost a b) (cross (first l) (last r) {p}) = (k : ℝ) * a + b := by
  obtain ⟨i, x⟩ := p
  have proj (j : Bool) : side {(i, x)} j = if j = i then {x} else ∅ := by
    ext y
    by_cases h : j = i <;> simp [side, h]
  have link : different {(i, x)} = {x} := by
    ext y
    cases i <;> simp [mem_different, side]
  have nil : cross l r ∅ = ∅ := by simp [cross]
  rw [total_cross, proj, proj, link]
  cases i <;> simp [nil, deg]

variable {l r}

theorem doubled {k N : ℕ} (kp : 0 < k) (np : 0 < N) (ne : ∀ e, l e ≠ r e)
    (deg : ∀ x, (cross l r {x}).card = k)
    (cut : ∀ S : Finset V, S.Nonempty → S.card ≤ N → k ≤ (cross l r S).card) :
    Feasible (first l) (last r) (cost ((1 - (1 : ℝ) / N) / k) (1 / (N : ℝ))) := by
  let b := 1 / (N : ℝ)
  let a := (1 - b) / k
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr np
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr kp
  have bn : 0 ≤ b := div_nonneg zero_le_one hn.le
  have small : b ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr np) hn.le
  have an : 0 ≤ a := div_nonneg (sub_nonneg.mpr small) hk.le
  have unit : (k : ℝ) * a + b = 1 := by
    rw [show a = (1 - b) / k from rfl, mul_div_cancel₀ _ hk.ne', sub_add_cancel]
  change Feasible (first l) (last r) (cost a b)
  refine ⟨?_, ?_, fun p => (singleton_cross l r deg a b p).trans unit, ?_⟩
  · rintro (_ | _)
    · exact an
    · exact bn
  · rintro (⟨i, e⟩ | x) h
    · exact (ne e (congrArg Prod.snd h)).elim
    · exact (Bool.false_ne_true (congrArg Prod.fst h)).elim
  intro Y odd
  rw [total_cross]
  have hit := odd_different Y odd
  by_cases short : (different Y).card ≤ N
  · have many := (cut _ hit short).trans (original_cross l r Y)
    have one : 1 ≤ ((different Y).card : ℝ) := Nat.one_le_cast.mpr (card_pos.mpr hit)
    exact unit.ge.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr many) an)
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right one bn))
  · have many : (N : ℝ) ≤ (different Y).card := Nat.cast_le.mpr (le_of_not_ge short)
    calc
      1 = (N : ℝ) * b := (mul_div_cancel₀ _ hn.ne').symm
      _ ≤ ((different Y).card : ℝ) * b := mul_le_mul_of_nonneg_right many bn
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) an)

end
end TotalColoring.Edmonds
