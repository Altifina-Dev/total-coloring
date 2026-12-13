import TotalColoring.Trajectories

/-! The entries deleted from either matrix can be charged to individual
walks. A walk contributes its entire weight exactly when it uses one
of the marked transitions. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [DecidableEq V]

noncomputable def mask (M : Matrix V V ℝ) (bad : V → V → Prop) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun x y => if bad x y then 0 else M x y

def hits (matchBad jumpBad : V → V → Prop) :
    (n : ℕ) → V → V → Jumps V n → Prop
  | 0, x, y, _ => matchBad x y
  | n + 1, x, y, j => matchBad x (j 0).1 ∨ jumpBad (j 0).1 (j 0).2 ∨
      hits matchBad jumpBad n (j 0).2 y (Fin.tail j)

open scoped Classical in
theorem weight_mask (M A : Matrix V V ℝ) (m a : V → V → Prop)
    (n : ℕ) (B : Finset V) (x y : V) (j : Jumps V n) :
    weight (mask M m) (mask A a) n B x y j =
      if hits m a n x y j then 0 else weight M A n B x y j := by
  classical
  induction n generalizing B x with
  | zero =>
    by_cases h : m x y <;> simp [hits, weight, avoid, mask, h]
  | succ n ih =>
    rw [weight, weight, hits, ih]
    by_cases s : m x (j 0).1
    · simp [avoid, mask, s]
    by_cases t : a (j 0).1 (j 0).2
    · simp [mask, t]
    by_cases r : hits m a n (j 0).2 y (Fin.tail j)
    · simp [s, t, r]
    · simp [avoid, mask, s, t, r]

omit [DecidableEq V] in
theorem hits_vertex (v : V) (n : ℕ) (x y : V) (j : Jumps V n) :
    hits (fun u w => v = u ∨ v = w) (fun _ _ => False) n x y j ↔ v ∈ vertices n x y j := by
  induction n generalizing x with
  | zero => simp [hits, vertices]
  | succ n ih => simp [hits, vertices, ih, or_assoc]

omit [DecidableEq V] in
theorem hits_jump (a : V → V → Prop) (n : ℕ) (x y : V) (j : Jumps V n) :
    hits (fun _ _ => False) a n x y j ↔ ∃ i, a (j i).1 (j i).2 := by
  induction n generalizing x with
  | zero => simp [hits]
  | succ n ih => simp [hits, ih, Fin.exists_fin_succ, Fin.tail]

variable [Fintype V] {M A : Matrix V V ℝ} {ρ : V → ℝ}

open scoped Classical in
theorem deleted_eq (M A : Matrix V V ℝ) (ρ : V → ℝ) (m a : V → V → Prop)
    (n : ℕ) (eligible : V → V → Prop) (x : V) :
    deleted M A (mask M m) (mask A a) ρ n eligible x =
      ∑ y, ∑ i ∈ range n, ∑ j : Jumps V (i + 2),
        if eligible x y ∧ hits m a (i + 2) x y j then weight M A (i + 2) ∅ x y j * ρ y
        else 0 := by
  classical
  unfold deleted
  apply sum_congr rfl
  intro y _
  by_cases ok : eligible x y
  · rw [ite_eq_left ok, exact_paths, exact_paths]
    simp only [← sum_sub_distrib, sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [weight_mask]
    by_cases h : hits m a (i + 2) x y j <;> simp [h, ok]
  · simp [ok]

omit [DecidableEq V] in
theorem mask_deletion (law : Law M A ρ) (hm : Kernel M) (ha : Kernel A)
    (m a : V → V → Prop) : Deletion M A (mask M m) (mask A a) ρ := by
  classical
  refine ⟨law, hm, ha, ?_, ?_, ?_, ?_⟩ <;> intro x y <;>
    simp only [mask, Matrix.of_apply] <;> split <;>
    first | exact le_rfl | exact hm.nn x y | exact ha.nn x y

omit [DecidableEq V] in
theorem removed_cap {p d : ℝ} (pos : 0 ≤ p) (cap : ∀ x y, A x y ≤ p)
    (a : V → V → Prop) [DecidableRel a]
    (few : ∀ x, ((univ.filter (a x)).card : ℝ) ≤ d) (x : V) :
    removed A (mask A a) x ≤ d * p := by
  have eq : removed A (mask A a) x = ∑ y ∈ univ.filter (a x), A x y := by
    rw [sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases hy : a x y <;> simp [mask, hy]
  rw [eq]
  calc
    _ ≤ ∑ _y ∈ univ.filter (a x), p := sum_le_sum fun y _ => cap x y
    _ ≤ d * p := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (few x) pos

end TotalColoring.StoppedWalk
