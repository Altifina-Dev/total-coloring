import TotalColoring.WalkMass

/-! Section 7. The jump matrix is split into actual edges and shortcuts.
The two parts have different damping factors. Only actual edges can
reach missed vertices. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V]

noncomputable def damped (R K : Matrix V V ℝ) (σ t : ℝ) : Matrix V V ℝ :=
  (1 - σ) • R + (1 - σ * t) • K

noncomputable def rate (S : Finset V) (R : Matrix V V ℝ) (σ t : ℝ) (x : V) : ℝ := by
  classical
  exact if x ∈ S then σ else σ * (t + (1 - t) * ∑ y, R x y)

/-- S is the set of physical vertices outside bipartite cores. The missed
neighbors of each vertex lie in a small set supplied by the balance estimate. -/
structure JumpData (S : Finset V) (M R K : Matrix V V ℝ) (good : V → Prop)
    (σ t δ b p : ℝ) : Prop where
  stop_pos : 0 < σ
  stop_le : σ ≤ 1
  factor_nn : 0 ≤ t
  factor_le : t ≤ 1
  deficit : 0 ≤ δ
  count_nn : 0 ≤ b
  cap_nn : 0 ≤ p
  match_nn : ∀ x y, 0 ≤ M x y
  real_nn : ∀ x y, 0 ≤ R x y
  short_nn : ∀ x y, 0 ≤ K x y
  match_sym : Mᵀ = M
  real_sym : Rᵀ = R
  short_sym : Kᵀ = K
  match_le : ∀ x, ∑ y, M x y ≤ 1
  match_ge : ∀ x, good x → 1 - δ ≤ ∑ y, M x y
  upper : ∀ x, (∑ y, R x y) + (∑ y, K x y) ≤ 1
  lower : ∀ x, 1 - δ ≤ (∑ y, R x y) + (∑ y, K x y)
  no_short : ∀ x ∈ S, ∀ y, K x y = 0
  missed : ∀ y, ¬ good y → y ∈ S
  cap : ∀ x y, R x y ≤ p
  few : ∀ x, ∃ T : Finset V, (T.card : ℝ) ≤ b ∧ ∀ y, ¬ good y → y ∉ T → R x y = 0

namespace JumpData

variable {S : Finset V} {M R K : Matrix V V ℝ} {good : V → Prop}
    {σ t δ b p : ℝ} (h : JumpData S M R K good σ t δ b p)

include h

theorem jump_sym : (damped R K σ t)ᵀ = damped R K σ t := by
  rw [damped, transpose_add, transpose_smul, transpose_smul, h.real_sym, h.short_sym]

theorem factor : σ * t ≤ σ := mul_le_of_le_one_right h.stop_pos.le h.factor_le

theorem rates (x : V) : σ * t ≤ rate S R σ t x ∧ rate S R σ t x ≤ σ := by
  classical
  unfold rate
  split
  · exact ⟨h.factor, le_rfl⟩
  have g : 0 ≤ ∑ y, R x y := sum_nonneg fun y _ => h.real_nn x y
  have k : 0 ≤ ∑ y, K x y := sum_nonneg fun y _ => h.short_nn x y
  have f := sub_nonneg.mpr h.factor_le
  constructor
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg f g)) h.stop_pos.le
  · apply mul_le_of_le_one_right h.stop_pos.le
    have d := mul_le_of_le_one_right f (show (∑ y, R x y) ≤ 1 by linarith only [h.upper x, k])
    linarith only [d]

omit h in
private theorem between {u r : ℝ} (lo : 1 - δ ≤ r) (hi : r ≤ 1)
    (a : 0 ≤ u) (b : u ≤ 1) :
    1 - δ ≤ r + u * (1 - r) ∧ r + u * (1 - r) ≤ 1 := by
  have pos := sub_nonneg.mpr hi
  exact ⟨lo.trans (le_add_of_nonneg_right (mul_nonneg a pos)),
    by linarith only [mul_le_of_le_one_left pos b]⟩

theorem row (x : V) :
    1 - δ ≤ rate S R σ t x + ∑ y, damped R K σ t x y ∧
    rate S R σ t x + ∑ y, damped R K σ t x y ≤ 1 := by
  classical
  simp only [rate, damped, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    sum_add_distrib, ← mul_sum]
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx]
    have zero : ∑ y, K x y = 0 := sum_eq_zero fun y _ => h.no_short x hx y
    have r := between (h.lower x) (h.upper x) h.stop_pos.le h.stop_le
    rw [zero] at r ⊢
    constructor <;> linarith only [r.1, r.2]
  · rw [ite_eq_right hx]
    have r := between (h.lower x) (h.upper x) (mul_nonneg h.stop_pos.le h.factor_nn)
      (h.factor.trans h.stop_le)
    constructor <;> linarith only [r.1, r.2]

theorem miss (x : V) [DecidablePred good] :
    (∑ y, if good y then 0 else damped R K σ t x y) ≤ b * p := by
  classical
  obtain ⟨T, size, small⟩ := h.few x
  have vanishes (y : V) (hy : ¬ good y) : damped R K σ t x y = (1 - σ) * R x y := by
    have flip : K x y = K y x := congrArg (fun B : Matrix V V ℝ => B y x) h.short_sym
    simp [damped, flip, h.no_short y (h.missed y hy) x]
  calc
    _ ≤ ∑ y ∈ T, p := by
      have expand : (∑ y, if y ∈ T then p else 0) = ∑ _y ∈ T, p := by
        rw [sum_ite_mem, univ_inter]
      rw [← expand]
      apply sum_le_sum
      intro y _
      by_cases good_y : good y
      · rw [ite_eq_left good_y]
        split
        · exact h.cap_nn
        · exact le_rfl
      rw [ite_eq_right good_y, vanishes y good_y]
      split
      · exact (mul_le_of_le_one_left (h.real_nn x y)
          (sub_le_self 1 h.stop_pos.le)).trans (h.cap x y)
      · rename_i hy
        rw [small y good_y hy, mul_zero]
    _ ≤ b * p := by simpa using mul_le_mul_of_nonneg_right size h.cap_nn

theorem estimates :
    Estimates M (damped R K σ t) (rate S R σ t) good (σ * t) σ δ (b * p) := by
  have s := mul_nonneg h.stop_pos.le h.factor_nn
  have u := h.factor.trans h.stop_le
  refine ⟨⟨h.match_nn, ?_, fun x => s.trans (h.rates x).1, h.match_le, fun x => (h.row x).2⟩,
    fun x => (h.rates x).1, fun x => (h.rates x).2, s, u, h.stop_pos.le, h.deficit,
    mul_nonneg h.count_nn h.cap_nn, h.match_ge, fun x => (h.row x).1, fun x _ => h.miss x⟩
  intro x y
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h.stop_le) (h.real_nn x y))
    (mul_nonneg (sub_nonneg.mpr u) (h.short_nn x y))

end JumpData

end TotalColoring.StoppedWalk
