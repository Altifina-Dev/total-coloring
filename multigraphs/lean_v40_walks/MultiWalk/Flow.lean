import TotalColoring.FlowSimple
import TotalColoring.FlowSpread
import TotalColoring.FlowAllocate
import Mathlib.Tactic.FieldSimp

/-!
## Simultaneous path distributions for Lemma 9.4

The jump matrix and matching matrix are supplied by the caller. The two
energy bounds apply to every subset of starts. A bound on the mass lost
to row deficits, missed vertices and repetitions leaves three quarters
of each row. The terminal capacity then follows by the cut argument.
-/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
noncomputable section

def flowLength (γ l : ℝ) (h : ℕ) : ℕ := ⌈100 * (h : ℝ) ^ 2 * l / γ⌉₊

variable {γ l g : ℝ} {d h n : ℕ}

theorem flowLength_pos (gp : 0 < γ) (lp : 0 < l) (hp : 0 < h) :
    0 < flowLength γ l h := by
  have pos : 0 < 100 * (h : ℝ) ^ 2 * l / γ := by positivity
  exact Nat.cast_pos.mp (pos.trans_le (Nat.le_ceil _))

private theorem first_cost (dp : 0 < d) (gp : 0 < γ) (lp : 0 < l) (gn : 0 ≤ g)
    (length : 100 * (h : ℝ) ^ 2 * l / γ ≤ n) (k : ℕ) :
    (h : ℝ) ^ 2 * (200 * g * k / (γ * d)) ≤ n * (2 * g * k / (l * d)) := by
  calc
    _ = 100 * (h : ℝ) ^ 2 * l / γ * (2 * g * k / (l * d)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right length (by positivity)

variable {V : Type} {S : Finset V} {A M R K : Matrix V V ℝ} {good : V → Prop}

/-- The list after the start consists entirely of good vertices. Its first
edge from the start is a jump, and its last edge is a matching step. -/
structure Valid (T : Finset V) (good : V → Prop) (A M : Matrix V V ℝ)
    (x y : V) (r : PairRoute V n) : Prop where
  start : x ∈ T
  positive : 1 ≤ r.1.val + 1
  bound : r.1.val + 1 ≤ n
  length : (pairVertices x y r).length = 2 * (r.1.val + 1) + 1
  first : 0 < A x r.2.1
  rest : Alternates M A r.2.1 y (vertices r.1.val r.2.1 y r.2.2)
  simple : (pairVertices x y r).Nodup
  covered : ∀ v ∈ vertices r.1.val r.2.1 y r.2.2, good v

variable [Fintype V] [DecidableEq V]

def Energy (A : Matrix V V ℝ) (T : Finset V) (h d : ℕ) (g γ l : ℝ) : Prop :=
  ∀ X ⊆ T,
    normSq (A *ᵥ fun x => if x ∈ X then 1 else 0) ≤ 200 * g * X.card / (γ * d) ∧
    normSq ((A ^ h) *ᵥ fun x => if x ∈ X then 1 else 0) ≤ 2 * g * X.card / (l * d)

theorem flow_energy (jump : Kernel A) (matching : Kernel M) {T : Finset V}
    (dp : 0 < d) (gp : 0 < γ) (lp : 0 < l) (gn : 0 ≤ g) (np : 0 < n)
    (length : 100 * (h : ℝ) ^ 2 * l / γ ≤ n) (energy : Energy A T h d g γ l)
    (X : Finset V) (sub : X ⊆ T) :
    ∑ y, (∑ x ∈ X, pairAverage A M n x y) ^ 2 ≤ 4 * (2 * g * X.card / (l * d)) := by
  obtain ⟨first,last⟩ := energy X sub
  have scaled := (mul_le_mul_of_nonneg_left first (sq_nonneg (h : ℝ))).trans
    (first_cost dp gp lp gn length X.card)
  have spread := jump.pair_spread matching _ np (by positivity) last scaled
  simpa only [normSq,mulVec,dotProduct,transpose_apply,mul_ite,mul_one,mul_zero,
    sum_ite_mem,univ_inter] using spread

omit [DecidableEq V] in
theorem flow_cut (B : Matrix V V ℝ) (X Z : Finset V)
    (energy : ∑ y, (∑ x ∈ X, B x y) ^ 2 ≤ 4 * (2 * g * X.card / (l * d)))
    (small : (Z.card : ℝ) * (2048 * g / (l * d)) ≤ X.card) :
    ∑ x ∈ X, ∑ y ∈ Z, B x y ≤ (X.card : ℝ) / 16 := by
  let f y := ∑ x ∈ X, B x y
  have cs : (∑ y ∈ Z, f y) ^ 2 ≤ (Z.card : ℝ) * ∑ y ∈ Z, f y ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq Z (fun _ => (1 : ℝ)) f
  have norm : ∑ y ∈ Z, f y ^ 2 ≤ 4 * (2 * g * X.card / (l * d)) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ Z) fun _ _ _ => sq_nonneg _).trans energy
  rw [sum_comm (f := fun x y => B x y)]
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (Z.card : ℝ) * (4 * (2 * g * X.card / (l * d))) :=
      cs.trans (mul_le_mul_of_nonneg_left norm (Nat.cast_nonneg _))
    _ = (Z.card * (2048 * g / (l * d))) * X.card / 256 := by ring
    _ ≤ (X.card : ℝ) * X.card / 256 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _))
        (by norm_num)
    _ = _ := by ring

variable {σ t δ b p : ℝ} (data : JumpData S M R K good σ t δ b p) (T : Finset V)
    (dp : 0 < d) (gp : 0 < γ) (lp : 0 < l) (gn : 0 ≤ g)

include data dp gp lp gn

theorem flow_of_length (np : 0 < n) (length : 100 * (h : ℝ) ^ 2 * l / γ ≤ n)
    (cap : ∀ x y, (R + K) x y ≤ p) (diag : ∀ z, M z z = 0)
    (missed : ∀ z, ¬ good z → ∀ w, M z w = 0)
    (loss : (n : ℝ) * (2 * δ + b * p + 4 * p * n) ≤ 1 / 4)
    (energy : Energy (R + K) T h d g γ l) :
    ∃ w, TotalColoring.Flow.Allocated T (pairWeight (R + K) M n) w (2048 * g / (l * d)) ∧
      ∀ x y r, 0 < w x y r → Valid T good (R + K) M x y r := by
  have mass (x : V) (_ : x ∈ T) :
      3 / 4 ≤ ∑ y, ∑ r, pairWeight (R + K) M n x y r :=
    le_trans (by linarith only [loss]) (data.pair_lower cap np x)
  have spread (X : Finset V) (sub : X ⊆ T) (Z : Finset V)
      (small : (Z.card : ℝ) * (2048 * g / (l * d)) ≤ X.card) :
      ∑ x ∈ X, ∑ y ∈ Z, ∑ r, pairWeight (R + K) M n x y r ≤ (X.card : ℝ) / 16 := by
    have est := flow_energy data.original data.matching dp gp lp gn np length energy X sub
    exact (sum_le_sum fun x _ => sum_le_sum fun y _ => data.pair_upper n x y).trans
      (flow_cut _ X Z est small)
  obtain ⟨w,ok⟩ := TotalColoring.Flow.distribute (by positivity) (data.pair_nn n) mass spread
  refine ⟨w,ok,?_⟩
  intro x y r pos
  have start : x ∈ T := by_contra fun hx => pos.ne' (ok.off x hx y r)
  have weight : 0 < pairWeight (R + K) M n x y r :=
    pos_of_mul_pos_right (pos.trans_le (ok.bound x y r)) (by norm_num)
  obtain ⟨first,rest,simple,covered⟩ := data.pair_valid diag missed x y r weight
  obtain ⟨len,le⟩ := pairVertices_length x y r
  exact ⟨start,Nat.succ_pos _,le,len,first,rest,simple,covered⟩

/-- Lemma 9.4 with the two printed energy assumptions and the uniform
mixture over positive pair counts up to the prescribed ceiling. -/
theorem flow_lemma (hp : 0 < h)
    (cap : ∀ x y, (R + K) x y ≤ p) (diag : ∀ z, M z z = 0)
    (missed : ∀ z, ¬ good z → ∀ w, M z w = 0)
    (loss : (flowLength γ l h : ℝ) *
      (2 * δ + b * p + 4 * p * flowLength γ l h) ≤ 1 / 4)
    (energy : Energy (R + K) T h d g γ l) :
    ∃ w, TotalColoring.Flow.Allocated T (pairWeight (R + K) M (flowLength γ l h))
      w (2048 * g / (l * d)) ∧
      ∀ x y r, 0 < w x y r → Valid T good (R + K) M x y r :=
  flow_of_length data T dp gp lp gn (flowLength_pos gp lp hp) (Nat.le_ceil _)
    cap diag missed loss energy

end
end MultiTotal.Walk
