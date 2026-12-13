import TotalColoring.StagesBoundsScale
import TotalColoring.StagesOriginal

/-! Misses on small tests, sampled tests and sides of replacement graphs.
The side estimate keeps the fraction r/N until the size bound is used. -/

namespace TotalColoring.Stages.Original

open Finset Split Round

variable {V K : Type} [Fintype V] [DecidableEq V] {d N r n : ℕ} {L γ : ℝ}
    {G R : SimpleGraph V} [DecidableRel G.Adj] {T A : Finset (Finset V)}
    {Y Z U : K → Finset V} {X : V → Finset V} {J : Fin r → SimpleGraph V} {a w : V → ℕ}
    (o : Original G R T A Y Z U X J a w d N n γ L) (h : Bounds d N r n γ L)

include o h

private theorem total (S : Finset V) (hs : S ∈ A) (size : S.card ≤ 1001 * N) :
    (∑ x ∈ S, (requests J x : ℝ)) + 2 ≤
      S.card * ((r : ℝ) / N + 6 / (L * γ)) + Restore.allowance d + ∑ x ∈ S, (w x : ℝ) := by
  have main := (abs_le.mp (o.near S hs)).2
  rw [sum_sub_distrib, sum_sub_distrib,
    show (r : ℝ) * (S.card / (N : ℝ)) = S.card * ((r : ℝ) / N) by ring] at main
  linarith only [main, o.test S hs, h.grant_le S.card size]

private theorem small (S : Finset V) (hs : S ∈ A) (size : S.card ≤ d) :
    (∑ x ∈ S, (requests J x : ℝ)) + 2 ≤ 2 * S.card + Restore.allowance d := by
  have big : S.card ≤ 1001 * N := by have := h.dn; omega
  have cost : (∑ x ∈ S, (w x : ℝ)) ≤ S.card := by
    calc
      _ ≤ ∑ _x ∈ S, (1 : ℝ) := sum_le_sum (fun x _ => by exact_mod_cast o.one x)
      _ = _ := by simp
  have rate : (r : ℝ) / N + 6 / (L * γ) ≤ 1 := by linarith only [h.room, h.ratio]
  linarith only [o.total h S hs big, cost, mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg S.card)]

theorem small_sum (S : Finset V) (hs : S ∈ A) (size : S.card ≤ d) :
    (∑ x ∈ S, (requests J x : ℝ)) ≤ 2 * S.card + Restore.allowance d := by
  linarith only [o.small h S hs size]

theorem singleton (x : V) (hx : {x} ∈ A) : (requests J x : ℝ) ≤ Restore.allowance d := by
  have dp : 0 < d := by exact_mod_cast h.dp
  have le := o.small h {x} hx (by rw [card_singleton]; exact dp)
  rw [sum_singleton, card_singleton, Nat.cast_one] at le
  linarith only [le]

theorem added_le (x : V) : (added G J x : ℝ) ≤ Restore.allowance d := by
  have paid := h.grant_le 0 (Nat.zero_le _)
  rw [Nat.cast_zero, zero_mul, zero_mul] at paid
  have nn : 0 ≤ (n : ℝ) * err d := by unfold err; positivity
  linarith only [o.load x, paid, nn]

theorem test_sum (S : Finset V) (hs : S ∈ A) (mem : S ∈ T) (size : S.card ≤ d) :
    (∑ x ∈ S, (requests J x : ℝ)) ≤ (3 + 6 / γ) * d / L := by
  have big : S.card ≤ 1001 * N := by have := h.dn; omega
  have lp := zero_lt_one.trans_le h.lo
  have gp := h.gp
  have base : S.card * ((r : ℝ) / N + 6 / (L * γ)) ≤
      d * (2 / L + 6 / (L * γ)) := by
    exact mul_le_mul (Nat.cast_le.mpr size) (add_le_add_left h.ratio _) (by positivity)
      (Nat.cast_nonneg _)
  have eq : (3 + 6 / γ) * d / L = d * (2 / L + 6 / (L * γ)) + d / L := by
    field_simp
    ring
  rw [eq]
  linarith only [o.total h S hs big, base, o.sample S mem, h.sample]

theorem side_sum (S : Finset V) (hs : S ∈ A) (B : Finset V) (mem : B ∈ T)
    (sub : S ⊆ B) (size : S.card ≤ 1001 * N) :
    (∑ x ∈ S, (requests J x : ℝ)) ≤ 7008 * d / γ := by
  have lp := zero_lt_one.trans_le h.lo
  have gp := h.gp
  have np := h.dp.trans_le (Nat.cast_le.mpr h.dn)
  have le : (S.card : ℝ) ≤ 1001 * N := by exact_mod_cast size
  have wle : (∑ x ∈ S, (w x : ℝ)) ≤ 2003 * L * eighth d :=
    (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => Nat.cast_nonneg _)).trans (o.sample B mem)
  have main : S.card * ((r : ℝ) / N) ≤ 1001 * d := by
    calc
      _ ≤ 1001 * N * ((r : ℝ) / N) := mul_le_mul_of_nonneg_right le (by positivity)
      _ = 1001 * r := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.rd) (by norm_num)
  have rem : S.card * (6 / (L * γ)) ≤ 6006 * (d / γ) := by
    have cap := le.trans (mul_le_mul_of_nonneg_left h.hi (by norm_num))
    refine (mul_le_mul_of_nonneg_right cap (by positivity : 0 ≤ 6 / (L * γ))).trans_eq ?_
    field_simp
    ring
  have slack : (d : ℝ) / L ≤ d := div_le_self h.dp.le h.lo
  have inflate : (d : ℝ) ≤ d / γ := (le_div_iff₀ gp).mpr (mul_le_of_le_one_right h.dp.le h.gl)
  rw [mul_div_assoc]
  linarith only [o.total h S hs size, main, rem, slack, inflate, wle, h.sample]

end TotalColoring.Stages.Original
