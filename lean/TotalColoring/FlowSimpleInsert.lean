import TotalColoring.FlowSimpleInsertFirst

/-! Section 7. Count first jumps in the two possible orientations,
then charge later jumps to the arrival distribution after the first
jump. This also covers coinciding physical labels in the upper bound. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix
open scoped Classical

variable {V : Type*} {n : ℕ}

def pairInserts (u v x : V) (r : PairRoute V n) : Prop :=
  sameEdge u v x r.2.1 ∨ ∃ i, sameEdge u v (r.2.2 i).1 (r.2.2 i).2

private theorem insert_union {a b c d : Prop} [Decidable a] [Decidable b] [Decidable c]
    [Decidable d] (eq : d ↔ (a ∨ b) ∨ c) {w z : ℝ} (le : w ≤ z) (nn : 0 ≤ z) :
    (if d then w else 0) ≤
      (if a then z else 0) + (if b then z else 0) + (if c then z else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    simp only [eq, ha, hb, hc, or_true, or_false, ↓reduceIte] <;> linarith

namespace JumpData

variable [Fintype V] [DecidableEq V] {M R K : Matrix V V ℝ} {S : Finset V}
    {σ t δ b p : ℝ} {good : V → Prop} (h : JumpData S M R K good σ t δ b p)

include h

theorem pair_later (cap : ∀ x y, (R + K) x y ≤ p) (T : Finset V)
    (miss : ∀ x ∈ T, ¬good x) (μ : V → V → PairRoute V n → ℝ)
    (dom : ∀ x y r, μ x y r ≤ 2 * pairWeight (R + K) M n x y r) (u v : V) :
    (∑ x ∈ T, ∑ y, ∑ r : PairRoute V n,
      if ∃ i, sameEdge u v (r.2.2 i).1 (r.2.2 i).2 then μ x y r else 0) ≤
      4 * (n : ℝ) * (b * p) * p := by
  have cost : (∑ x, removed M (mask M (fun _ _ => False)) x) +
      (∑ z, removed (R + K) (mask (R + K) (sameEdge u v)) z) ≤ 2 * p := by
    have zero : ∑ x, removed M M x = 0 := by simp [removed]
    rw [mask_empty, zero, zero_add]
    exact one_edge u v h.original cap
  have main := pair_marked h.matching h.original T (mul_nonneg h.count_nn h.cap_nn)
    (h.pair_first T miss) μ dom (fun _ _ => False) (sameEdge u v)
    (mul_nonneg (by norm_num) h.cap_nn) cost
  simp only [hits_jump] at main
  exact main.trans_eq (by ring)

theorem pair_insert (cap : ∀ x y, (R + K) x y ≤ p) (T : Finset V)
    (miss : ∀ x ∈ T, ¬good x) (μ : V → V → PairRoute V n → ℝ)
    (dom : ∀ x y r, μ x y r ≤ 2 * pairWeight (R + K) M n x y r) (u v : V) :
    (∑ x ∈ T, ∑ y, ∑ r : PairRoute V n, if pairInserts u v x r then μ x y r else 0) ≤
      (if u ∈ T then 2 * p else 0) + (if v ∈ T then 2 * p else 0) +
      4 * (n : ℝ) * (b * p) * p := by
  let w := fun x y r => 2 * pairWeight (R + K) M n x y r
  have win : ∀ x y r, w x y r ≤ 2 * pairWeight (R + K) M n x y r := fun _ _ _ => le_rfl
  have bound := add_le_add (add_le_add (pair_start h.matching h.original cap T w win u v)
    (pair_start h.matching h.original cap T w win v u)) (h.pair_later cap T miss w win u v)
  simp only [← sum_add_distrib] at bound
  refine le_trans ?_ bound
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun r _ => ?_
  exact insert_union (a := x = u ∧ r.2.1 = v) (b := x = v ∧ r.2.1 = u)
    (c := ∃ i, sameEdge u v (r.2.2 i).1 (r.2.2 i).2) (d := pairInserts u v x r)
    Iff.rfl (dom x y r) (mul_nonneg (by norm_num) (h.pair_nn n x y r))

end JumpData
end TotalColoring.StoppedWalk
