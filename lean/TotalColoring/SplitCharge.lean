import TotalColoring.SplitConnected
import TotalColoring.Selection
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! Local lemma weights for connected tests. At each vertex the number
of tests of order t costs at most d^(2t) of the factor d^(-10t).
Summing the remaining geometric series also bounds the weight seen by
one cycle. -/

namespace TotalColoring.Split

open Finset
open scoped Classical
noncomputable section

variable {V : Type} {d : ℕ}

def price (d : ℕ) (S : Finset V) := Real.exp (-(10 * Real.log d * S.card))

theorem price_eq (hd : 4 ≤ d) (S : Finset V) :
    price d S = 1 / (d : ℝ) ^ (10 * S.card) := by
  have pos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [price, Real.exp_neg, show 10 * Real.log d * S.card =
    ((10 * S.card : ℕ) : ℝ) * Real.log d by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log pos, one_div]

private theorem half (hd : 4 ≤ d) {m : ℕ} (hm : 1 ≤ m) :
    1 / (d : ℝ) ^ m ≤ 1 / 2 := by
  have large : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have low := pow_le_pow_right₀ (show (1 : ℝ) ≤ d by linarith) hm
  rw [pow_one] at low
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [low, large])

theorem price_small (hd : 4 ≤ d) {S : Finset V} (hS : S.Nonempty) :
    0 ≤ price d S ∧ price d S ≤ 1 / 2 := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  rw [price_eq hd]
  have pos := card_pos.mpr hS
  exact half hd (by omega)

private theorem geometric (hd : 4 ≤ d) (N : ℕ) :
    (∑ j ∈ range N, (1 / (d : ℝ) ^ 8) ^ (j + 1)) ≤ 2 / (d : ℝ) ^ 8 := by
  let q := 1 / (d : ℝ) ^ 8
  have nn : 0 ≤ q := by unfold q; positivity
  have small : q ≤ 1 / 2 := half hd (by decide)
  have tail : (∑ j ∈ range N, q ^ (j + 1)) + 2 * q ^ (N + 1) ≤ 2 * q := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ q (n + 1)]
      linarith only [ih, mul_le_mul_of_nonneg_left small (pow_nonneg nn (n + 1))]
  have high := (le_add_of_nonneg_right (show 0 ≤ 2 * q ^ (N + 1) by positivity)).trans tail
  simpa only [q, mul_one_div] using high

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def connectedTests (N : ℕ) := univ.filter fun S : Finset V =>
  S.Nonempty ∧ S.card ≤ N ∧ (G.induce (S : Set V)).Connected

variable [DecidableRel G.Adj] (maxdeg : ∀ x, G.degree x ≤ d) (hd : 4 ≤ d)

include maxdeg hd

theorem price_at_vertex (N : ℕ) (x : V) :
    (∑ S ∈ (connectedTests G N).filter (fun S => x ∈ S), price d S) ≤ 2 / (d : ℝ) ^ 8 := by
  let U := (connectedTests G N).filter (fun S => x ∈ S)
  have data (S) (h : S ∈ U) :
      0 < S.card ∧ S.card ≤ N ∧ x ∈ S ∧ (G.induce (S : Set V)).Connected := by
    obtain ⟨hs, hx⟩ := mem_filter.mp h
    obtain ⟨_, ne, size, conn⟩ := mem_filter.mp hs
    exact ⟨card_pos.mpr ne, size, hx, conn⟩
  have maps : ∀ S ∈ U, S.card - 1 ∈ range N := by
    intro S h
    obtain ⟨pos, size, _⟩ := data S h
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to maps]
  refine le_trans ?_ (geometric hd N)
  apply sum_le_sum
  intro j _
  let F := U.filter fun S => S.card - 1 = j
  have order (S) (h : S ∈ F) : S.card = j + 1 := by
    obtain ⟨h, eq⟩ := mem_filter.mp h
    have pos := (data S h).1
    omega
  have dp : 0 < d := by omega
  have count : (F.card : ℝ) ≤ (d : ℝ) ^ (2 * (j + 1)) := by
    suffices F.card ≤ d ^ (2 * (j + 1)) by exact_mod_cast this
    refine le_trans (card_le_card ?_) (connected_count_le G maxdeg dp x (j + 1))
    intro S h
    exact mem_filter.mpr ⟨mem_univ _, order S h, (data S (mem_filter.mp h).1).2.2⟩
  have fixed (S) (h : S ∈ F) : price d S = 1 / (d : ℝ) ^ (10 * (j + 1)) := by
    rw [price_eq hd, order S h]
  rw [sum_congr rfl fixed, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right count (by positivity)).trans_eq ?_
  rw [one_div_pow, ← pow_mul, show 10 * (j + 1) = 2 * (j + 1) + 8 * (j + 1) by omega,
    pow_add (d : ℝ) (2 * (j + 1))]
  field_simp

theorem price_sum (N : ℕ) (Y : Finset V) (size : Y.card ≤ 2 * d) :
    (∑ S ∈ (connectedTests G N).filter (fun S => ¬ Disjoint S Y), price d S) ≤
      1 / (2 * (d : ℝ)) := by
  have large : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have pos : (0 : ℝ) < d := by linarith
  have cap : (Y.card : ℝ) ≤ 2 * d := by exact_mod_cast size
  refine le_trans (Selection.row_cover _ Y
    (fun x => (connectedTests G N).filter (fun S => x ∈ S)) (price d)
    (fun _ => (Real.exp_pos _).le) ?_ (fun x _ => price_at_vertex G maxdeg hd N x)) ?_
  · intro S h
    obtain ⟨hs, touch⟩ := mem_filter.mp h
    obtain ⟨x, hx, hy⟩ := not_disjoint_iff.mp touch
    exact ⟨x, hy, mem_filter.mpr ⟨hs, hx⟩⟩
  · refine (mul_le_mul_of_nonneg_right cap (by positivity)).trans ?_
    have high : (8 : ℝ) ≤ (d : ℝ) ^ 6 :=
      le_trans (by norm_num : (8 : ℝ) ≤ 4 ^ 6) (pow_le_pow_left₀ (by norm_num) large 6)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right high (sq_nonneg (d : ℝ))]

end
end TotalColoring.Split
