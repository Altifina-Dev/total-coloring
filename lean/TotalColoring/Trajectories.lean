import TotalColoring.Loads
import Mathlib.Data.Fin.Tuple.Basic

/-! Represent the matrix entries from Section 7 as finite sums over
actual ordered alternating paths. Each jump stores its two endpoints.
The matching steps between them are determined by the start and end. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*}

abbrev Jumps (V : Type*) (n : ℕ) := Fin n → V × V

def vertices : (n : ℕ) → V → V → Jumps V n → List V
  | 0, x, y, _ => [x, y]
  | n + 1, x, y, j => x :: (j 0).1 :: vertices n (j 0).2 y (Fin.tail j)

theorem vertices_length (n : ℕ) (x y : V) (j : Jumps V n) :
    (vertices n x y j).length = 2 * n + 2 := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [vertices, List.length_cons, List.length_cons, ih]
    omega

inductive Alternates (M A : Matrix V V ℝ) : V → V → List V → Prop
  | last {x y : V} (matching : 0 < M x y) : Alternates M A x y [x, y]
  | step {x z w y : V} {s : List V} (matching : 0 < M x z) (jump : 0 < A z w)
      (rest : Alternates M A w y s) : Alternates M A x y (x :: z :: s)

variable [DecidableEq V]

noncomputable def weight (M A : Matrix V V ℝ) :
    (n : ℕ) → Finset V → V → V → Jumps V n → ℝ
  | 0, B, x, y, _ => avoid M B x y
  | n + 1, B, x, y, j => avoid M B x (j 0).1 * A (j 0).1 (j 0).2 *
      weight M A n (insert x (insert (j 0).1 B)) (j 0).2 y (Fin.tail j)

variable [Fintype V] {M A : Matrix V V ℝ}

theorem weight_nn (hm : Kernel M) (ha : Kernel A) (n : ℕ) (B : Finset V)
    (x y : V) (j : Jumps V n) : 0 ≤ weight M A n B x y j := by
  induction n generalizing B x with
  | zero => exact avoid_nonneg hm B x y
  | succ n ih =>
    rw [weight]
    exact mul_nonneg (mul_nonneg (avoid_nonneg hm _ _ _) (ha.nn _ _)) (ih _ _ _)

omit [Fintype V] in
private theorem fresh {B : Finset V} {x y : V} (diag : ∀ i, M i i = 0)
    (h : 0 < avoid M B x y) : x ∉ B ∧ y ∉ B ∧ x ≠ y ∧ 0 < M x y := by
  unfold avoid at h
  split at h
  · exact (lt_irrefl _ h).elim
  · rename_i free
    exact ⟨fun a => free (.inl a), fun b => free (.inr b),
      fun eq => by subst y; rw [diag] at h; exact lt_irrefl _ h, h⟩

/-- With loopless matching steps every positive term is a simple path. -/
theorem valid (hm : Kernel M) (ha : Kernel A) (diag : ∀ i, M i i = 0)
    (n : ℕ) (B : Finset V) (x y : V) (j : Jumps V n)
    (pos : 0 < weight M A n B x y j) :
    Alternates M A x y (vertices n x y j) ∧ (vertices n x y j).Nodup ∧
      ∀ v ∈ vertices n x y j, v ∉ B := by
  induction n generalizing B x with
  | zero =>
    rw [weight] at pos
    obtain ⟨hx, hy, ne, step⟩ := fresh diag pos
    rw [vertices]
    exact ⟨.last step, by simp [ne], by simp [hx, hy]⟩
  | succ n ih =>
    rw [weight] at pos
    have first := pos_of_mul_pos_left pos (weight_nn hm ha _ _ _ _ _)
    have rest := pos_of_mul_pos_right pos (mul_nonneg (avoid_nonneg hm _ _ _) (ha.nn _ _))
    have edge := pos_of_mul_pos_left first (ha.nn _ _)
    have jump := pos_of_mul_pos_right first (avoid_nonneg hm _ _ _)
    obtain ⟨hx, hz, ne, step⟩ := fresh diag edge
    obtain ⟨path, nd, outside⟩ := ih _ _ _ rest
    rw [vertices]
    refine ⟨.step step jump path, ?_, ?_⟩
    · rw [List.nodup_cons, List.nodup_cons, List.mem_cons]
      exact ⟨fun h => h.elim ne (fun q => outside x q (mem_insert_self _ _)),
        fun q => outside _ q (mem_insert_of_mem (mem_insert_self _ _)), nd⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hx
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hz
      exact fun q => outside v hv (mem_insert_of_mem (mem_insert_of_mem q))

theorem sum_weight (M A : Matrix V V ℝ) (n : ℕ) (B : Finset V) (x y : V) :
    ∑ j : Jumps V n, weight M A n B x y j = slice M A n B x y := by
  induction n generalizing B x with
  | zero => simp [Jumps, weight, slice, base]
  | succ n ih =>
    let e := Fin.consEquiv (n := n) (fun _ => V × V)
    rw [← e.sum_comp (weight M A (n + 1) B x y), Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, weight, Fin.cons_zero, Fin.tail_cons,
      ← mul_sum, ih, slice, front, Matrix.of_apply]

theorem exact_paths (M A : Matrix V V ℝ) (n : ℕ) (B : Finset V) (x y : V) :
    simpleKept M A n B x y =
      ∑ i ∈ range n, ∑ j : Jumps V (i + 2), weight M A (i + 2) B x y j := by
  induction n with
  | zero => simp [simpleKept, clean, front_zero]
  | succ n ih =>
    have step := clean_succ M A (n + 2)
    rw [show n + 2 + 1 = n + 1 + 2 by omega, clean_split M A (n + 1),
      clean_split M A n, add_assoc] at step
    rw [add_left_cancel step, Pi.add_apply, Matrix.add_apply, ih, sum_range_succ, sum_weight]

end TotalColoring.StoppedWalk
