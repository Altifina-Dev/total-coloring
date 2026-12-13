import TotalColoring.Marked

/-! Section 7. A directed description of the weighted path family before
transfers. The list records the physical endpoint even when the selection
process will replace it by a private leaf. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S W : Finset V} {M R K : Matrix V V ℝ} {good : V → Prop}
    {σ t δ b p a N c k L T τ : ℝ} {n : ℕ}

noncomputable def eligible (S : Finset V) (M R K : Matrix V V ℝ)
    (σ t : ℝ) (n : ℕ) (T : ℝ) (x y : V) : Prop :=
  ¬ (y ∈ S ∧ T < flow S M R K σ t n x y)

/-- One finite sum covers all lengths. -/
noncomputable def pathWeight (S : Finset V) (M R K : Matrix V V ℝ)
    (σ t : ℝ) (n : ℕ) (T : ℝ) (x y : V) (i : ℕ) (j : Jumps V (i + 2)) : ℝ :=
  if eligible S M R K σ t n T x y then
    weight M (damped R K σ t) (i + 2) ∅ x y j * rate S R σ t y else 0

theorem path_sum (x y : V) :
    ∑ i ∈ range n, ∑ j : Jumps V (i + 2), pathWeight S M R K σ t n T x y i j =
      accepted S M R K σ t n T x y := by
  by_cases ok : y ∈ S ∧ T < flow S M R K σ t n x y
  · simp [pathWeight, eligible, accepted, ok]
  · simp only [pathWeight, eligible, ok, not_false_eq_true, ite_true, accepted, ite_false,
      simpleFlow, exact_paths, sum_mul]

theorem path_charge (m a : V → V → Prop) (x : V) :
    (∑ y, ∑ i ∈ range n, ∑ j : Jumps V (i + 2),
      if hits m a (i + 2) x y j then pathWeight S M R K σ t n T x y i j else 0) =
    deleted M (damped R K σ t) (mask M m) (mask (damped R K σ t) a)
      (rate S R σ t) n (eligible S M R K σ t n T) x := by
  rw [deleted_eq]
  refine sum_congr rfl fun y _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold pathWeight
  split_ifs <;> tauto

omit [Fintype V] [DecidableEq V] in
theorem mask_empty (A : Matrix V V ℝ) : mask A (fun _ _ => False) = A := by
  ext x y
  simp [mask]

namespace JumpData

variable (h : JumpData S M R K good σ t δ b p)
  (e : Expansion S W M (R + K) p a N c k L)

include h

theorem path_nonneg (x y : V) (i : ℕ) (j : Jumps V (i + 2)) :
    0 ≤ pathWeight S M R K σ t n T x y i j := by
  unfold pathWeight
  split
  · exact mul_nonneg (weight_nn h.matching h.reduced _ _ _ _ _) (h.estimates.stop_nonneg y)
  · exact le_rfl

theorem path_valid (diag : ∀ i, M i i = 0) (x y : V) (i : ℕ) (hi : i ∈ range n)
    (j : Jumps V (i + 2)) (pos : 0 < pathWeight S M R K σ t n T x y i j) :
    i + 2 ≤ n + 1 ∧
    Alternates M (damped R K σ t) x y (vertices (i + 2) x y j) ∧
    (vertices (i + 2) x y j).Nodup := by
  unfold pathWeight at pos
  split at pos
  · have term := pos_of_mul_pos_left pos (h.estimates.stop_nonneg y)
    obtain ⟨alt, simple, _⟩ := valid h.matching h.reduced diag _ _ _ _ _ term
    exact ⟨by have := mem_range.mp hi; omega, alt, simple⟩
  · exact (lt_irrefl _ pos).elim

theorem vertex_use (v : V) :
    (∑ x ∈ S, ∑ y, ∑ i ∈ range n, ∑ j : Jumps V (i + 2),
      if v ∈ vertices (i + 2) x y j then pathWeight S M R K σ t n T x y i j else 0) ≤
      2 * (n : ℝ) + 4 := by
  let m := fun x y => v = x ∨ v = y
  have eq : mask M m = base M {v} := by
    ext x y
    simp [mask, m, base, avoid, eq_comm]
  refine le_trans (b := ∑ x ∈ S, deleted M (damped R K σ t)
    (base M {v}) (damped R K σ t) (rate S R σ t) n (eligible S M R K σ t n T) x)
    ?_ (vertex_load h.estimates.toLaw h.matching h.reduced n _ S v)
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  rw [← eq]
  have full := path_charge (S := S) (M := M) (R := R) (K := K) (σ := σ) (t := t)
    (n := n) (T := T) m (fun _ _ => False) x
  rw [mask_empty] at full
  simpa only [m, hits_vertex] using full

include e

theorem forbidden_use (a' : V → V → Prop) [DecidableRel a'] {d : ℝ} (hd : 0 ≤ d)
    (few : ∀ z, ((univ.filter (a' z)).card : ℝ) ≤ d) (x : V) :
    (∑ y, ∑ i ∈ range n, ∑ j : Jumps V (i + 2),
      if ∃ q, a' (j q).1 (j q).2 then pathWeight S M R K σ t n T x y i j else 0) ≤
      ((n : ℝ) + 1) * d * p := by
  have del := mask_deletion h.estimates.toLaw h.matching h.reduced (fun _ _ => False) a'
  rw [mask_empty] at del
  have cap := removed_cap h.cap_nn (fun z w => (h.reduced_le z w).trans (e.cap z w)) a' few
  have eq := path_charge (S := S) (M := M) (R := R) (K := K) (σ := σ) (t := t)
    (n := n) (T := T) (fun _ _ => False) a' x
  simp only [hits_jump, mask_empty] at eq
  exact eq.trans_le (forbidden_loss del n _ x h.cap_nn hd cap)

end JumpData

end TotalColoring.StoppedWalk
