import TotalColoring.Avoidance
import TotalColoring.Discard

/-! Section 7, endpoint weights after both deletions. The weights include
all simple trajectories with two through n+1 jumps, except for pairs in S
with excessive original flow. Outside S we record the actual last vertex
before replacing that endpoint by a private leaf. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S W : Finset V} {M R K : Matrix V V ℝ} {good : V → Prop}
    {σ t δ b p a N c k L T τ : ℝ} {n : ℕ}

noncomputable def simpleFlow (S : Finset V) (M R K : Matrix V V ℝ) (σ t : ℝ)
    (n : ℕ) (x y : V) : ℝ :=
  simpleKept M (damped R K σ t) n ∅ x y * rate S R σ t y

noncomputable def accepted (S : Finset V) (M R K : Matrix V V ℝ) (σ t : ℝ)
    (n : ℕ) (T : ℝ) (x y : V) : ℝ :=
  if y ∈ S ∧ T < flow S M R K σ t n x y then 0 else simpleFlow S M R K σ t n x y

namespace JumpData

variable (h : JumpData S M R K good σ t δ b p)
  (e : Expansion S W M (R + K) p a N c k L)

include h

theorem simple_bounds (x y : V) :
    0 ≤ simpleFlow S M R K σ t n x y ∧
    simpleFlow S M R K σ t n x y ≤ flow S M R K σ t n x y := by
  have cmp := simple_below h.matching h.reduced n ∅ x y
  exact ⟨mul_nonneg cmp.1 (h.estimates.stop_nonneg y),
    mul_le_mul_of_nonneg_right cmp.2 (h.estimates.stop_nonneg y)⟩

theorem accepted_bounds (x y : V) :
    0 ≤ accepted S M R K σ t n T x y ∧
    accepted S M R K σ t n T x y ≤ flow S M R K σ t n x y := by
  unfold accepted
  split
  · exact ⟨le_rfl, h.flow_nonneg _ _ _⟩
  · exact h.simple_bounds x y

theorem accepted_sum (x : V) :
    ∑ y, accepted S M R K σ t n T x y ≤ 1 :=
  (sum_le_sum fun y _ => (h.accepted_bounds x y).2).trans (h.flow_sum n x)

theorem accepted_cap (nonneg : 0 ≤ T) (x : V) {y : V} (hy : y ∈ S) :
    accepted S M R K σ t n T x y ≤ T := by
  unfold accepted
  split
  · exact nonneg
  · rename_i hle
    exact (h.simple_bounds x y).2.trans (le_of_not_gt fun hgt => hle ⟨hy, hgt⟩)

theorem accepted_symm {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    accepted S M R K σ t n T x y = accepted S M R K σ t n T y x := by
  have flip := congrArg (fun B : Matrix V V ℝ => B y x)
    (simple_symmetric h.matching h.reduced n ∅)
  simp only [Matrix.transpose_apply] at flip
  simp only [accepted, hx, hy, true_and, h.symmetric_on n hx hy, simpleFlow, rate,
    ite_true, flip]

theorem accepted_core (U : Finset V) (away : Disjoint U S) {m η d : ℝ}
    (size : (U.card : ℝ) ≤ 2 * m)
    (weight : ∑ y ∈ U, ∑ z, R y z ≤ 4 * η * d)
    (scale : 4 * η * d ≤ t * m) :
    ∑ x ∈ S, ∑ y ∈ U, accepted S M R K σ t n T x y ≤ 3 * t * m :=
  (sum_le_sum fun x _ => sum_le_sum fun y _ => (h.accepted_bounds x y).2).trans
    (h.core_inflow n U away size weight scale)

theorem accepted_missed {x : V} (miss : ∀ y, M x y = 0) (y : V) :
    accepted S M R K σ t n T x y = 0 := by
  have bounds := h.accepted_bounds (n := n) (T := T) x y
  have eq : flow S M R K σ t n x y = 0 := by simp [flow, kept, Matrix.mul_apply, miss]
  exact le_antisymm (bounds.2.trans_eq eq) bounds.1

include e

theorem accepted_lower (base : 5 * σ * n * (2 * a) ≤ T)
    (budget : 5 * (σ * p + L * σ * n * k * p) ≤ 4 * L * τ)
    {x : V} (hx : good x) :
    1 - 2 * σ - (1 - σ * t) ^ (n + 2) - (n + 2 : ℝ) * (2 * δ + b * p)
      - 4 * p * ((n : ℝ) + 2) ^ 2 - τ ≤ ∑ y, accepted S M R K σ t n T x y := by
  let U := S.filter fun y => T < flow S M R K σ t n x y
  have cmp (y : V) : simpleFlow S M R K σ t n x y ≤
      accepted S M R K σ t n T x y + (if y ∈ U then flow S M R K σ t n x y else 0) := by
    simp only [accepted, U, mem_filter]
    split
    · simpa only [zero_add] using (h.simple_bounds (n := n) x y).2
    · simp
  have sums := sum_le_sum (s := univ) (fun y _ => cmp y)
  rw [sum_add_distrib, sum_ite_mem, univ_inter] at sums
  have high : ∑ y ∈ U, flow S M R K σ t n x y ≤ τ := h.discard_heavy e n x base budget
  have simple : (∑ y, flow S M R K σ t n x y) - (∑ y, simpleFlow S M R K σ t n x y) ≤
      4 * p * ((n : ℝ) + 2) ^ 2 :=
    h.estimates.toLaw.simple_loss h.matching h.reduced h.cap_nn
      (fun z w => (h.reduced_le z w).trans (e.cap z w)) n x
  linarith only [sums, high, simple, h.flow_lower n hx]

end JumpData

end TotalColoring.StoppedWalk
