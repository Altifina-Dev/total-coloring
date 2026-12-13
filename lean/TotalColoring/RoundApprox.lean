import TotalColoring.RoundMerge
import TotalColoring.Extraction
import TotalColoring.SplitEdgeCount

/-! Sum the frequency estimates over vertices and over ordered
pairs. The latter sum counts each internal edge twice. -/

namespace TotalColoring.Round

open Finset
open scoped Classical

variable {m : ℕ} {a b ε : ℝ}

private theorem frequency_sum {X : Type} [Fintype X] (p : Fin (2 ^ m) → X → Prop)
    (q : X → ℝ) (nn : 0 ≤ ε) (close : ∀ x, |freq (m := m) (fun i => p i x) - q x| ≤ ε)
    (T : Finset X) :
    |(∑ i, ∑ x ∈ T, if p i x then (1 : ℝ) else 0) - 2 ^ m * (∑ x ∈ T, q x)| ≤
      2 ^ m * ((Fintype.card X : ℝ) * ε) := by
  have pos : 0 < (2 : ℝ) ^ m := by positivity
  have point (x : X) :
      |(∑ i, if p i x then (1 : ℝ) else 0) - 2 ^ m * q x| ≤ 2 ^ m * ε := by
    calc
      _ = |(2 : ℝ) ^ m * (freq (m := m) (fun i => p i x) - q x)| := by
        rw [sum_boole, mul_sub, freq, mul_div_cancel₀ _ pos.ne']
      _ ≤ _ := by
        rw [abs_mul, abs_of_pos pos]
        exact mul_le_mul_of_nonneg_left (close x) pos.le
  rw [sum_comm, Finset.mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => point x).trans ?_)
  rw [sum_const, nsmul_eq_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_univ T)) nn) pos.le

variable {V : Type} [Fintype V] {M : Fin (2 ^ m) → SimpleGraph V} {G : SimpleGraph V}

theorem ListBounds.misses (h : ListBounds G m a b ε M) (nn : 0 ≤ ε) (S : Finset V) :
    |(∑ i, losses (M i) S) - 2 ^ m * (b * S.card)| ≤
      2 ^ m * ((Fintype.card V : ℝ) * ε) := by
  have bound := frequency_sum (m := m) (fun i => free (M i)) (fun _ => b) nn h.2.2 S
  rw [sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ) b] at bound
  simpa only [losses, sum_boole] using bound

omit [Fintype V] in
private theorem ordered (H : SimpleGraph V) (S : Finset V) :
    (∑ xy ∈ S ×ˢ S, if H.Adj xy.1 xy.2 then (1 : ℝ) else 0) = 2 * Split.edges H S := by
  rw [sum_product, Split.edges, ← Extraction.sum_degreeTo_self]
  exact sum_congr rfl fun x _ => sum_boole (H.Adj x) S

theorem ListBounds.internal (h : ListBounds G m a b ε M) (nn : 0 ≤ ε) (S : Finset V) :
    |(∑ i, Split.edges (M i) S) - 2 ^ m * (a * Split.edges G S)| ≤
      2 ^ m * ((Fintype.card V : ℝ) ^ 2 * ε) := by
  have point (xy : V × V) :
      |freq (m := m) (fun i => (M i).Adj xy.1 xy.2) -
        a * (if G.Adj xy.1 xy.2 then 1 else 0)| ≤ ε := by
    by_cases adj : G.Adj xy.1 xy.2
    · rw [ite_eq_left adj, mul_one]
      exact h.2.1 _ _ adj
    · have off (i) : ¬ (M i).Adj xy.1 xy.2 := fun e => adj ((h.1 i).1 e)
      simp [freq, off, adj, nn]
  have bound := frequency_sum (m := m) (fun i (xy : V × V) => (M i).Adj xy.1 xy.2)
    (fun xy => a * (if G.Adj xy.1 xy.2 then 1 else 0)) nn point (S ×ˢ S)
  rw [← Finset.mul_sum, ordered, Fintype.card_prod, Nat.cast_mul, ← pow_two] at bound
  simp_rw [ordered] at bound
  rw [← Finset.mul_sum] at bound
  rw [show (2 : ℝ) * (∑ i, Split.edges (M i) S) - 2 ^ m * (a * (2 * Split.edges G S)) =
    2 * ((∑ i, Split.edges (M i) S) - 2 ^ m * (a * Split.edges G S)) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at bound
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)) bound

end TotalColoring.Round
