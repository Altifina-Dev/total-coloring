import TotalColoring.FlowCoreCounts

/-! Rounded limits for ordinary transfers to a paired core.
The ceiling minus one enforces a strict real bound even at integers. -/

namespace TotalColoring.Flow

open Finset
open scoped Classical

private theorem core_limits {m d κ τ z r : ℝ} (dp : 0 < d) (rd : r ≤ d)
    (tn : 0 ≤ τ) (tp : τ ≤ 1 / 4) (small : 100 * τ ≤ κ) (zn : 0 ≤ z)
    (size : z ≤ 2 * m) (large : 20 ≤ κ * m) :
    9 ≤ 9 * ⌈m / d⌉₊ ∧ 9 ≤ ⌈κ * m / 2⌉₊ - 1 ∧
    12 * (z * (τ / d)) ≤ ((9 * ⌈m / d⌉₊ : ℕ) : ℝ) ∧
    12 * (r * z * (τ / d)) ≤ ((⌈κ * m / 2⌉₊ - 1 : ℕ) : ℝ) := by
  have mp : 0 < m := pos_of_mul_pos_right (show 0 < κ * m by linarith only [large])
    (show 0 ≤ κ by linarith only [tn, small])
  have cm := Nat.le_ceil (m / d)
  have ca := Nat.le_ceil (κ * m / 2)
  have ten : 10 ≤ ⌈κ * m / 2⌉₊ := by
    exact_mod_cast (show (10 : ℝ) ≤ ⌈κ * m / 2⌉₊ by linarith only [large, ca])
  refine ⟨?_, by omega, ?_, ?_⟩
  · have pos : 0 < ⌈m / d⌉₊ := Nat.cast_pos.mp ((div_pos mp dp).trans_le cm)
    omega
  · push_cast
    calc
      _ ≤ 12 * (2 * m * (τ / d)) := by gcongr
      _ ≤ 9 * (m / d) := by
        field_simp
        linarith only [tp]
      _ ≤ _ := by gcongr
  · rw [Nat.cast_sub (show 1 ≤ ⌈κ * m / 2⌉₊ by omega), Nat.cast_one]
    calc
      _ ≤ 12 * (d * (2 * m) * (τ / d)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul rd size zn dp.le) (div_nonneg tn dp.le)) (by norm_num)
      _ = 24 * τ * m := by field_simp; ring
      _ ≤ _ := by linarith only [ca, large, mul_le_mul_of_nonneg_right small mp.le]

variable {V C : Type} [Fintype C] [Fintype V] {S : C → Finset V} {n d : ℕ} {τ κ : ℝ}

theorem Table.core_counts_scale (T : Table S n) (K : Finset (Finset V)) (m : ↥K → ℝ)
    (sep : (K : Set (Finset V)).PairwiseDisjoint id) (cap : T.EndCap (τ / d))
    (dp : 0 < d) (rd : Fintype.card C ≤ d) (tn : 0 ≤ τ) (tp : τ ≤ 1 / 4)
    (small : 100 * τ ≤ κ) (sizes : ∀ X : K, (X.val.card : ℝ) ≤ 2 * m X)
    (large : ∀ X, 20 ≤ κ * m X) :
    Counts T.law (1 / 128) (CoreCounts K (fun X => 9 * ⌈m X / d⌉₊)
      (fun X => ⌈κ * m X / 2⌉₊ - 1)) := by
  have limits (X : K) := core_limits (Nat.cast_pos.mpr dp) (Nat.cast_le.mpr rd)
    tn tp small (Nat.cast_nonneg _) (sizes X) (large X)
  exact T.core_counts K _ _ sep cap (fun X => (limits X).1)
    (fun X => (limits X).2.1) (fun X => (limits X).2.2.1) (fun X => (limits X).2.2.2)

end TotalColoring.Flow
