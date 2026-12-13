import Mathlib.Analysis.Real.Sqrt
import TotalColoring.HostBalance

/-!
# Uniform estimates for the padding lemma

A single degree threshold suffices for all row sets and all prescribed
sizes when both sides have at most `M * d` vertices. The column correction
can be charged globally for sets of size at least `d / 100`. The bound for
smaller sets follows from simplicity.
-/

namespace TotalColoring.Host

open Finset
open scoped Classical

noncomputable section

/-- Scale of the square root of the overlap energy. -/
structure Budget (M d : ℝ) where
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ 1 / 10000
  cost : M ^ 2 * δ ≤ (1 / 1000000) ^ 2
  large : M ^ 2 + M ≤ δ ^ 2 * d

theorem budget_exists {M : ℝ} (hM : 0 < M) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d → Nonempty (Budget M d) := by
  let δ : ℝ := min (1 / 10000) ((1 / 1000000) ^ 2 / M ^ 2)
  have pos : 0 < δ := by unfold δ; positivity
  obtain ⟨D, large⟩ := exists_nat_ge ((M ^ 2 + M) / δ ^ 2)
  refine ⟨D, fun d hd => ⟨⟨δ, pos, min_le_left _ _, ?_, ?_⟩⟩⟩
  · rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < M ^ 2)]
    exact min_le_right _ _
  · rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < δ ^ 2)]
    exact large.trans (by exact_mod_cast hd)

variable {M d : ℝ}

theorem Budget.energy_cap (b : Budget M d) (hd : 0 ≤ d)
    {N : ℝ} (hn : 0 ≤ N) (hn' : N ≤ M * d) :
    N ^ 2 * d + N * d ^ 2 ≤ (b.δ * d ^ 2) ^ 2 := by
  calc
    _ ≤ (M * d) ^ 2 * d + M * d * d ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hn' _) hd)
        (mul_le_mul_of_nonneg_right hn' (sq_nonneg _))
    _ = (M ^ 2 + M) * d ^ 3 := by ring
    _ ≤ (b.δ ^ 2 * d) * d ^ 3 := mul_le_mul_of_nonneg_right b.large (by positivity)
    _ = _ := by ring

theorem Budget.correction (b : Budget M d) {n N : ℝ}
    (hn : 0 ≤ n) (hN : 0 ≤ N) (hn' : n ≤ M * d) (hN' : N ≤ M * d) :
    n * (N * (b.δ * d ^ 2)) ≤ ((1 / 1000000) * d ^ 2) ^ 2 := by
  have pos := b.pos
  calc
    _ = n * N * (b.δ * d ^ 2) := by ring
    _ ≤ (M * d) * (M * d) * (b.δ * d ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hn' hN' hN (hn.trans hn')) (by positivity)
    _ = (M ^ 2 * b.δ) * d ^ 4 := by ring
    _ ≤ (1 / 1000000) ^ 2 * d ^ 4 := mul_le_mul_of_nonneg_right b.cost (by positivity)
    _ = _ := by ring

theorem Budget.rectangle (b : Budget M d) {a c m n : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hm : 0 ≤ m) (hn : 0 < n)
    (size : 900 * a ≤ n) (cap : m ≤ a * d) :
    c * (a * (b.δ * d ^ 2) + m ^ 2 / n) ≤ (1 / 50 * d * (a + c)) ^ 2 := by
  have t : m ^ 2 / n ≤ 1 / 900 * a * d ^ 2 := by
    rw [div_le_iff₀ hn]
    exact (pow_le_pow_left₀ hm cap 2).trans (by
      linarith only [mul_le_mul_of_nonneg_right size (show 0 ≤ a * d ^ 2 by positivity)])
  have h : a * (b.δ * d ^ 2) + m ^ 2 / n ≤ (4 / 2500) * a * d ^ 2 := by
    linarith only [t, mul_le_mul_of_nonneg_right b.small (show 0 ≤ a * d ^ 2 by positivity),
      show 0 ≤ a * d ^ 2 by positivity]
  linarith only [mul_le_mul_of_nonneg_left h hc,
    mul_nonneg (sq_nonneg (a - c)) (sq_nonneg d)]

theorem corrected_small {a c e : ℝ}
    (hd : 0 < d) (ht : 0 < a + c) (simple : e ≤ c * a)
    (cost : e ≤ 1 / 50 * d * (a + c) + 1 / 1000000 * d ^ 2) :
    e < 1 / 40 * d * (a + c) := by
  rcases le_total (a + c) (d / 100) with h | h
  · linarith only [simple, mul_le_mul_of_nonneg_right h ht.le, sq_nonneg (a - c),
      mul_pos hd ht]
  · linarith only [cost, mul_le_mul_of_nonneg_right h hd.le, mul_pos hd ht]

variable {X Z : Type} [Fintype X] [Fintype Z] [DecidableEq Z] [Nonempty Z]

/-- Balanced incidence rows sparse on all sufficiently small rectangles.
The bound only needs the row set to be small compared to the column side. -/
theorem balanced_sparse {d : ℕ} (p : X → ℕ) (b : Budget M d)
    (hd : 0 < d) (hn : (Fintype.card Z : ℝ) ≤ M * d)
    (hN : (Fintype.card X : ℝ) ≤ M * d) (width : d ≤ Fintype.card Z)
    (cap : ∀ x, p x ≤ d) (total : ∑ x, p x = Fintype.card Z * d) :
    ∃ T : X → Finset Z, (∀ x, (T x).card = p x) ∧ (∀ z, colSum T univ z = d) ∧
      ∀ (A : Finset X) (B : Finset Z), 0 < (A.card : ℝ) + B.card →
        900 * (A.card : ℝ) ≤ Fintype.card Z →
        count T A B < 1 / 40 * d * ((A.card : ℝ) + B.card) := by
  obtain ⟨F, rows, bound⟩ := low_energy (Z := Z) univ p cap width
  rw [card_univ] at bound
  have row x := rows x (mem_univ x)
  have bd := bound.trans (b.energy_cap (by positivity) (by positivity) hN)
  have pos := b.pos
  have bn : 0 ≤ b.δ * (d : ℝ) ^ 2 := by positivity
  have allrows : mass F univ = Fintype.card Z * (d : ℝ) := by
    simp only [mass, row]
    exact_mod_cast total
  have correct : deficit F d ≤ 1 / 1000000 * (d : ℝ) ^ 2 := by
    refine (deficit_le F d).trans (le_of_sq_le_sq ?_ (by positivity))
    exact (sum_abs_sq F allrows bn bd).trans (b.correction (by positivity) (by positivity) hn hN)
  obtain ⟨T, size, balanced, error⟩ := balance F allrows
  refine ⟨T, fun x => (size x).trans (row x), balanced, ?_⟩
  intro A B ht small
  have mc : mass F A ≤ A.card * (d : ℝ) := by
    refine le_trans (sum_le_sum (g := fun _ => (d : ℝ)) fun x _ => ?_) (by simp)
    rw [row]
    exact_mod_cast cap x
  have estimate : count F A B ≤ 1 / 50 * d * ((A.card : ℝ) + B.card) := by
    apply le_of_sq_le_sq _ (by positivity)
    exact (count_sq F A B bn bd).trans (b.rectangle (by positivity) (by positivity)
      (sum_nonneg fun x _ => Nat.cast_nonneg _) (by exact_mod_cast Fintype.card_pos) small mc)
  exact corrected_small (by positivity) ht (count_le T A B)
    ((error A B).trans (add_le_add estimate correct))

end

end TotalColoring.Host
