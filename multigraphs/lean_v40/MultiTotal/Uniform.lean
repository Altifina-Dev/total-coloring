import MultiTotal.UniformBridge
import MultiTotal.Counts
import TotalColoring.EdmondsUniform

/-! Section 7, Lemma 7.2. The small-set gap and the bound on multiplicity
together force every nonempty set up to the cutoff to have at least k
boundary edges. The doubled graph then gives the simultaneous edge and
vertex probabilities, without an evenness assumption on k. -/

namespace MultiTotal.Graph

open Finset TotalColoring
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    {k n₀ m : ℕ} {b : ℝ}

omit [Fintype V] in
/-- The degree identity gives the cut formulation of the gap. -/
theorem gap_iff_boundary (reg : ∀ v, G.deg v = k) (U : Finset V) :
    (2 * ((G.inside U).card : ℝ) ≤ (1 - b) * k * U.card) ↔
      b * k * U.card ≤ ((G.boundary U).card : ℝ) := by
  have mass : U.card * k = 2 * (G.inside U).card + (G.boundary U).card := by
    simpa only [reg, sum_const, smul_eq_mul] using G.sum_inside U
  have eq : (U.card : ℝ) * k = 2 * ((G.inside U).card : ℝ) + (G.boundary U).card := by
    exact_mod_cast mass
  constructor <;> intro h <;> linarith only [eq, h]

/-- At small orders the number of internal edges is bounded by the
multiplicity. At larger orders the gap alone suffices. -/
theorem gap_cut (reg : ∀ v, G.deg v = k) (hm : G.mu ≤ m) (hmk : (m : ℝ) ≤ b * k)
    (gap : ∀ U : Finset V, U.card ≤ n₀ →
      2 * ((G.inside U).card : ℝ) ≤ (1 - b) * k * U.card)
    (S : Finset V) (ne : S.Nonempty) (sm : S.card ≤ n₀) :
    k ≤ (G.boundary S).card := by
  by_cases small : m * S.card ≤ k
  · have one : S.card - 1 + 1 = S.card := Nat.sub_add_cancel (card_pos.mpr ne)
    have mass : S.card * k = 2 * (G.inside S).card + (G.boundary S).card := by
      simpa only [reg, sum_const, smul_eq_mul] using G.sum_inside S
    have le : k + 2 * (G.inside S).card ≤ S.card * k := by
      calc
        _ ≤ k + m * S.card * (S.card - 1) := Nat.add_le_add_left (G.inside_le_mu S hm) _
        _ ≤ k + k * (S.card - 1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ small) _
        _ = (S.card - 1 + 1) * k := by rw [Nat.add_mul, one_mul, Nat.mul_comm k, Nat.add_comm]
        _ = S.card * k := by rw [one]
    omega
  · have big : (k : ℝ) ≤ (m : ℝ) * S.card := by exact_mod_cast le_of_not_ge small
    exact (Nat.cast_le (α := ℝ)).mp ((big.trans (mul_le_mul_of_nonneg_right hmk
      (Nat.cast_nonneg S.card))).trans ((G.gap_iff_boundary reg S).mp (gap S sm)))

variable [DecidableEq V] [DecidableEq E]

/-- Uniform matching probabilities for any multiplicity bound m with m ≤ bk. -/
theorem uniform_of_gap (reg : ∀ v, G.deg v = k) (hm : G.mu ≤ m)
    (kp : 0 < k) (np : 0 < n₀) (hmk : (m : ℝ) ≤ b * k)
    (gap : ∀ U : Finset V, U.card ≤ n₀ →
      2 * ((G.inside U).card : ℝ) ≤ (1 - b) * k * U.card) :
    Edmonds.Uniform G.a G.b ((1 - (1 : ℝ) / n₀) / k) (1 / (n₀ : ℝ)) := by
  refine Edmonds.uniform kp np G.ne ?_ ?_
  · intro x
    rw [G.edmonds_unit]
    exact reg x
  · intro S ne sm
    rw [G.edmonds_cross]
    exact G.gap_cut reg hm hmk gap S ne sm

/-- Lemma 7.2 with the paper's degree threshold and gap hypothesis. -/
theorem uniform (reg : ∀ v, G.deg v = k) (hm : G.mu ≤ 2)
    (np : 0 < n₀) (hb : 0 < b) (hk : 2 / b + 2 ≤ (k : ℝ))
    (gap : ∀ U : Finset V, U.card ≤ n₀ →
      2 * ((G.inside U).card : ℝ) ≤ (1 - b) * k * U.card) :
    Edmonds.Uniform G.a G.b ((1 - (1 : ℝ) / n₀) / k) (1 / (n₀ : ℝ)) := by
  have h : (2 : ℝ) / b ≤ k := by linarith only [hk]
  have kp : 0 < k := Nat.cast_pos.mp ((div_pos (by norm_num : (0 : ℝ) < 2) hb).trans_le h)
  have hmk : ((2 : ℕ) : ℝ) ≤ b * k := by
    rw [mul_comm]
    simpa using (div_le_iff₀ hb).mp h
  exact G.uniform_of_gap reg hm kp np hmk gap

omit [DecidableEq V] in
/-- The same law as weights on finite sets of edge names, supported on
matchings of the original multigraph. -/
theorem uniform_marginals (reg : ∀ v, G.deg v = k) (hm : G.mu ≤ 2)
    (np : 0 < n₀) (hb : 0 < b) (hk : 2 / b + 2 ≤ (k : ℝ))
    (gap : ∀ U : Finset V, U.card ≤ n₀ →
      2 * ((G.inside U).card : ℝ) ≤ (1 - b) * k * U.card) :
    ∃ p : Finset E → ℝ, Edmonds.Marginals (fun _ => (1 - (1 : ℝ) / n₀) / k) p ∧
      (∀ M, 0 < p M → G.Matching M) ∧
      ∀ x, (∑ M, if G.star M x = ∅ then p M else 0) = 1 / (n₀ : ℝ) :=
  G.uniform_to_marginals (G.uniform reg hm np hb hk gap)

end MultiTotal.Graph
