import TotalColoring.FlowSimpleSlice
import TotalColoring.FlowSpreadAverage
import TotalColoring.Trajectories

/-! Section 7. A transfer starts with a jump and ends with a matching
step. Its first landing and remaining jumps index the entire path
once the two ends are fixed. Every positive term avoids repeated
vertices and visits only covered vertices after the first jump. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} {n : ℕ}

abbrev PairRoute (V : Type*) (n : ℕ) := Σ i : Fin n, V × Jumps V i.val

def pairVertices (x y : V) (r : PairRoute V n) : List V :=
  x :: vertices r.1.val r.2.1 y r.2.2

theorem pairVertices_length (x y : V) (r : PairRoute V n) :
    (pairVertices x y r).length = 2 * (r.1.val + 1) + 1 ∧ r.1.val + 1 ≤ n := by
  rw [pairVertices, List.length_cons, vertices_length]
  omega

variable [DecidableEq V]

noncomputable def pairWeight (A M : Matrix V V ℝ) (n : ℕ) (x y : V) (r : PairRoute V n) : ℝ :=
  1 / (n : ℝ) * (A x r.2.1 * weight M A r.1.val {x} r.2.1 y r.2.2)

variable [Fintype V]

theorem pairWeight_sum (A M : Matrix V V ℝ) (n : ℕ) (x y : V) :
    ∑ r : PairRoute V n, pairWeight A M n x y r =
      1 / (n : ℝ) * ∑ i ∈ range n, (A * slice M A i {x}) x y := by
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type, Matrix.mul_apply, mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [pairWeight, ← mul_sum, sum_weight]

namespace JumpData

variable {S : Finset V} {M R K : Matrix V V ℝ} {good : V → Prop}
    {σ t δ b p : ℝ} (h : JumpData S M R K good σ t δ b p)

include h

theorem pair_nn (n : ℕ) (x y : V) (r : PairRoute V n) :
    0 ≤ pairWeight (R + K) M n x y r :=
  mul_nonneg (by positivity) (mul_nonneg (h.original.nn _ _)
    (weight_nn h.matching h.original _ _ _ _ _))

theorem pair_upper (n : ℕ) (x y : V) :
    ∑ r : PairRoute V n, pairWeight (R + K) M n x y r ≤ pairAverage (R + K) M n x y := by
  rw [pairWeight_sum, pairAverage_apply]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    pair_slice_bound h.matching h.original i {x} x y) (by positivity)

theorem pair_lower (cap : ∀ x y, (R + K) x y ≤ p) (hn : 0 < n) (x : V) :
    1 - n * (2 * δ + b * p + 4 * p * n) ≤
      ∑ y, ∑ r : PairRoute V n, pairWeight (R + K) M n x y r := by
  let c := 2 * δ + b * p + 4 * p * n
  have cn : 0 ≤ c := by
    have dn := h.deficit
    have bn := h.count_nn
    have pn := h.cap_nn
    unfold c
    positivity
  simp only [pairWeight_sum]
  rw [← mul_sum, sum_comm]
  calc
    _ = 1 / (n : ℝ) * ∑ _i ∈ range n, (1 - n * c) := by
      rw [sum_const, nsmul_eq_mul, card_range, ← mul_assoc, one_div_mul_cancel (by positivity),
        one_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro i hi
      have le : i + 1 ≤ n := mem_range.mp hi
      have size : ({x} : Finset V).card + 2 * i ≤ 2 * n := by rw [card_singleton]; omega
      refine le_trans ?_ (h.pair_slice_lower cap {x} size x)
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le : (i : ℝ) + 1 ≤ n) cn) _

omit [DecidableEq V] in
theorem alternating_good (missed : ∀ z, ¬ good z → ∀ w, M z w = 0)
    {x y : V} {s : List V} (alt : Alternates M (R + K) x y s) :
    ∀ v ∈ s, good v := by
  have ends {z w} (pos : 0 < M z w) : good z ∧ good w := by
    refine ⟨by_contra fun ng => pos.ne' (missed z ng w), ?_⟩
    exact by_contra fun ng => pos.ne' ((h.matching.flip z w).trans (missed w ng z))
  induction alt with
  | last m => simpa using ends m
  | step m _ _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (ends m).1
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (ends m).2
    exact ih v hv

theorem pair_valid (diag : ∀ z, M z z = 0) (missed : ∀ z, ¬ good z → ∀ w, M z w = 0)
    (x y : V) (r : PairRoute V n) (pos : 0 < pairWeight (R + K) M n x y r) :
    0 < (R + K) x r.2.1 ∧
      Alternates M (R + K) r.2.1 y (vertices r.1.val r.2.1 y r.2.2) ∧
      (pairVertices x y r).Nodup ∧ ∀ v ∈ vertices r.1.val r.2.1 y r.2.2, good v := by
  unfold pairWeight at pos
  have both := pos_of_mul_pos_right pos (by positivity)
  have first := pos_of_mul_pos_left both (weight_nn h.matching h.original _ _ _ _ _)
  have rest := pos_of_mul_pos_right both (h.original.nn _ _)
  obtain ⟨alt, simple, outside⟩ := valid h.matching h.original diag _ _ _ _ _ rest
  refine ⟨first, alt, List.nodup_cons.mpr ⟨?_, simple⟩, h.alternating_good missed alt⟩
  exact fun hit => outside x hit (mem_singleton_self _)

end JumpData
end TotalColoring.StoppedWalk
