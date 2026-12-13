import TotalColoring.PathFamily

/-! Section 7. A single unordered jump edge has at most two affected
entries in the jump matrix. Both possible orientations are counted. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S W : Finset V} {M R K : Matrix V V ℝ} {good : V → Prop}
    {σ t δ b p a N c k L T : ℝ} {n : ℕ}

def sameEdge (u v x y : V) : Prop := (x = u ∧ y = v) ∨ (x = v ∧ y = u)

theorem one_edge (u v : V) {A : Matrix V V ℝ} (ha : Kernel A) (cap : ∀ x y, A x y ≤ p) :
    ∑ z, removed A (mask A (sameEdge u v)) z ≤ 2 * p := by
  let f (z w x y : V) := if x = z then if y = w then p else 0 else 0
  have full (z w : V) : ∑ x, ∑ y, f z w x y = p := by
    have row (x : V) : ∑ y, f z w x y = if x = z then p else 0 := by
      by_cases h : x = z <;> simp [h, f]
    simp [row]
  have point (x y : V) : A x y - mask A (sameEdge u v) x y ≤ f u v x y + f v u x y := by
    have pos := (ha.nn x y).trans (cap x y)
    by_cases h : sameEdge u v x y
    · have eq : mask A (sameEdge u v) x y = 0 := by simp [mask, h]
      rw [eq, sub_zero]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · apply (cap _ _).trans
        exact le_add_of_le_of_nonneg (by simp [f]) (by unfold f; split_ifs <;> linarith)
      · apply (cap _ _).trans
        exact le_add_of_nonneg_of_le (by unfold f; split_ifs <;> linarith) (by simp [f])
    have eq : mask A (sameEdge u v) x y = A x y := by simp [mask, h]
    rw [eq, sub_self]
    unfold f
    split_ifs <;> linarith
  refine (sum_le_sum (s := univ) (fun x _ =>
    sum_le_sum (s := univ) (fun y _ => point x y))).trans ?_
  simp only [sum_add_distrib, full]
  exact le_of_eq (by ring)

theorem JumpData.edge_use (h : JumpData S M R K good σ t δ b p)
    (e : Expansion S W M (R + K) p a N c k L) (u v : V) :
    (∑ x ∈ S, ∑ y, ∑ i ∈ range n, ∑ j : Jumps V (i + 2),
      if ∃ q, sameEdge u v (j q).1 (j q).2 then pathWeight S M R K σ t n T x y i j else 0) ≤
      2 * ((n : ℝ) + 1) * p := by
  have del := mask_deletion h.estimates.toLaw h.matching h.reduced
    (fun _ _ => False) (sameEdge u v)
  rw [mask_empty] at del
  have cap := one_edge u v h.reduced (fun z w => (h.reduced_le z w).trans (e.cap z w))
  have eq (x : V) := path_charge (S := S) (M := M) (R := R) (K := K) (σ := σ) (t := t)
    (n := n) (T := T) (fun _ _ => False) (sameEdge u v) x
  simp only [hits_jump, mask_empty] at eq
  exact (sum_congr rfl fun x _ => eq x).trans_le (edge_load del n _ S cap)

end TotalColoring.StoppedWalk
