import TotalColoring.FlowSpread
import TotalColoring.ReturnEnergy

/-! Section 7, Step 3. Choose the length of the transfer from
the two bounds provided by the balancing tests. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix
open scoped Classical

noncomputable def flowLength (γ l : ℝ) (q : ℕ) : ℕ := ⌈5 * (q : ℝ) ^ 2 * l / γ⌉₊

theorem flowLength_pos {γ l : ℝ} {q : ℕ} (gp : 0 < γ) (lp : 0 < l) (qp : 0 < q) :
    0 < flowLength γ l q := by
  have pos : 0 < 5 * (q : ℝ) ^ 2 * l / γ := by positivity
  exact Nat.cast_pos.mp (pos.trans_le (Nat.le_ceil _))

theorem flowLength_scale {γ l : ℝ} {d : ℕ} (q : ℕ) (gp : 0 < γ) (lp : 0 < l)
    (dp : 0 < d) (T : ℕ) :
    (q : ℝ) ^ 2 * (5 * (6 * 85^4) * T / (γ * d)) ≤
      flowLength γ l q * ((6 * 85^4) * T / (l * d)) := by
  calc
    _ = 5 * (q : ℝ) ^ 2 * l / γ * ((6 * 85^4) * T / (l * d)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

variable {V C : Type} [Fintype V] [DecidableEq V] {A M : Matrix V V ℝ}
    {S : Finset V} {E : V → Option (Finset V)} {d q : ℕ} {γ l : ℝ}
    {G : SimpleGraph V} {B : Oriented.System.Classes G C} {sets : Finset (Finset V)}

theorem Kernel.flow_energy (hA : Kernel A) (hM : Kernel M) (dp : 0 < d)
    (gp : 0 < γ) (lp : 0 < l) (qp : 0 < q)
    (spread : Spread.Bounds B S (triple A S E d γ l q) sets d) (c : C)
    (X : Finset V) (sub : X ⊆ S.filter (B.free c)) (plain : ∀ x ∈ X, E x = none) :
    normSq ((pairAverage A M (flowLength γ l q))ᵀ *ᵥ fun y => if y ∈ X then 1 else 0) ≤
      4 * ((6 * 85^4) * X.card / (l * d)) := by
  obtain ⟨first, last⟩ := hA.triple_energy dp gp lp spread c X sub plain
  exact hA.pair_spread hM _ (flowLength_pos gp lp qp) (by positivity) last
    ((mul_le_mul_of_nonneg_left first (sq_nonneg _)).trans (flowLength_scale q gp lp dp X.card))

theorem endpoint_norm (K : Matrix V V ℝ) (X : Finset V) :
    normSq (Kᵀ *ᵥ fun y => if y ∈ X then 1 else 0) = ∑ y, (∑ x ∈ X, K x y) ^ 2 := by
  simp only [normSq, mulVec, dotProduct, transpose_apply, mul_ite, mul_one, mul_zero,
    sum_ite_mem, univ_inter]

end TotalColoring.StoppedWalk
