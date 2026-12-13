import TotalColoring.Spread

/-! Section 7. The loss of the undamped jump telescopes along the
damped walk. High entries of a kept row on S are discarded symmetrically. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S W : Finset V} {M R K : Matrix V V ℝ} {good : V → Prop}
    {σ t δ b p a N c k L : ℝ}

/-- a is half the entry threshold, L the permissible loss per step.
The cut hypothesis is on the original jump matrix. -/
structure Expansion (S W : Finset V) (M A : Matrix V V ℝ) (p a N c k L : ℝ) : Prop where
  positive : 0 < a
  order : 0 < N
  boundary : 0 < c
  size : 0 ≤ k
  scale : 2 ≤ a * N
  loss : 0 < L
  small : N * (4 * L) < (a * c) ^ 2
  cap : ∀ x y, A x y ≤ p
  support : ∀ x ∈ S, ∀ y ∉ W, M x y = 0
  cuts : ∀ U : Finset V, (U.card : ℝ) ≤ N → k ≤ ((U ∩ W).card : ℝ) → c ≤ cut A U

namespace JumpData

variable (h : JumpData S M R K good σ t δ b p)
  (e : Expansion S W M (R + K) p a N c k L)

include h

omit [DecidableEq V] in
theorem advance_mass {f : V → ℝ} (pos : ∀ i, 0 ≤ f i) :
    ∑ y, advance M (damped R K σ t) f y ≤ ∑ y, f y :=
  (h.matching.mass (h.reduced.positive pos)).trans (h.reduced.mass pos)

omit [DecidableEq V] in
theorem advance_pos {f : V → ℝ} (pos : ∀ i, 0 ≤ f i) (x : V) :
    0 ≤ advance M (damped R K σ t) f x :=
  h.matching.positive (h.reduced.positive pos) x

include e

theorem single {f : V → ℝ} (pos : ∀ i, 0 ≤ f i) (mass : ∑ i, f i ≤ 1)
    {U : Finset V} (sub : U ⊆ S) :
    L * ((∑ y ∈ U, advance M (damped R K σ t) f y) - (U.card * (2 * a) + k * p)) ≤
      normSq f - normSq (advance M (damped R K σ t) f) := by
  have cmp : normSq (advance M (damped R K σ t) f) ≤ normSq ((R + K) *ᵥ f) := h.step_loss pos
  have decr := h.original.contraction f
  rcases le_or_gt (normSq f - normSq ((R + K) *ᵥ f)) L with low | high
  · have small := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low
      (by norm_num : (0 : ℝ) ≤ 4)) e.order.le).trans_lt e.small
    have few := h.original.level W e.positive e.order e.boundary e.scale e.cuts pos mass small
    have cmp' (x : V) : (damped R K σ t *ᵥ f) x ≤ ((R + K) *ᵥ f) x :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (h.reduced_le x y) (pos y)
    have less : (∑ y ∈ U, advance M (damped R K σ t) f y) ≤
        (∑ y ∈ U, (M *ᵥ ((R + K) *ᵥ f)) y) :=
      sum_le_sum fun x _ => sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (cmp' z) (h.match_nn x z)
    have bound := h.matching.spread U W (fun x hx => e.support x (sub hx))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) e.positive.le) h.cap_nn
      (point_cap _ h.cap_nn e.cap pos mass) few.le
    exact (mul_nonpos_of_nonneg_of_nonpos e.loss.le (sub_nonpos.mpr (less.trans bound))).trans
      (sub_nonneg.mpr (cmp.trans decr))
  · have s : ∑ y ∈ U, advance M (damped R K σ t) f y ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun y _ _ => h.advance_pos pos y)).trans
        ((h.advance_mass pos).trans mass)
    have nn := add_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) U.card)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) e.positive.le)) (mul_nonneg e.size h.cap_nn)
    exact (mul_le_of_le_one_right e.loss.le ((sub_le_self _ nn).trans s)).trans
      (high.le.trans (sub_le_sub_left cmp _))

theorem telescope (n : ℕ) {f : V → ℝ} (pos : ∀ i, 0 ≤ f i) (mass : ∑ i, f i ≤ 1)
    {U : Finset V} (sub : U ⊆ S) :
    L * ((∑ y ∈ U, advance M (damped R K σ t) (trail M (damped R K σ t) n f) y) -
      n * (U.card * (2 * a) + k * p)) ≤ normSq f := by
  induction n generalizing f with
  | zero =>
    simp only [trail, advance, mulVec_zero, Pi.zero_apply, sum_const_zero,
      Nat.cast_zero, zero_mul, sub_zero, mul_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  | succ n ih =>
    have step := h.single e pos mass sub
    have tail := ih (h.advance_pos pos) ((h.advance_mass pos).trans mass)
    rw [trail]
    have eq (z w : V → ℝ) : advance M (damped R K σ t) (z + w) =
        advance M (damped R K σ t) z + advance M (damped R K σ t) w := by
      simp only [advance, mulVec_add]
    rw [eq, advance_trail M (damped R K σ t) n]
    simp only [Pi.add_apply, sum_add_distrib, Nat.cast_succ]
    linarith only [step, tail]

end JumpData

end TotalColoring.StoppedWalk
