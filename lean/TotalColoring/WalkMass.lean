import TotalColoring.StoppedWalk
import Mathlib.Tactic.Positivity

/-! The mass estimate in Section 7. A matching row can vanish at a
missed vertex. Its loss is charged to the jump reaching that vertex,
separately from ordinary row deficits. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V] {M A : Matrix V V ℝ} {ρ : V → ℝ}
  {s σ δ ε : ℝ} {good : V → Prop}

/-- At any covered start the matching row loses at most δ. The jump
mass into missed vertices is at most ε per decision. -/
structure Estimates (M A : Matrix V V ℝ) (ρ : V → ℝ) (good : V → Prop)
    (s σ δ ε : ℝ) : Prop extends Law M A ρ where
  stop_lower : ∀ x, s ≤ ρ x
  stop_upper : ∀ x, ρ x ≤ σ
  min_nonneg : 0 ≤ s
  min_le_one : s ≤ 1
  max_nonneg : 0 ≤ σ
  deficit : 0 ≤ δ
  missed : 0 ≤ ε
  matching : ∀ x, good x → 1 - δ ≤ ∑ y, M x y
  jumping : ∀ x, 1 - δ ≤ ρ x + ∑ y, A x y
  bad_mass : ∀ x, ∀ [DecidablePred good], (∑ y, if good y then 0 else A x y) ≤ ε

namespace Estimates

variable (h : Estimates M A ρ good s σ δ ε)

include h

theorem jump_loss {f : V → ℝ} {r : ℝ} (pos : ∀ x, 0 ≤ f x) (hr : 0 ≤ r)
    (covered : ∀ x, good x → 1 - r ≤ f x) (z : V) :
    1 - (δ + ε + (1 - s) * r) ≤ (ρ + A *ᵥ f) z := by
  classical
  have cmp : (∑ y, A z y) - (∑ y, if good y then 0 else A z y) -
      (∑ y, A z y) * r ≤ (A *ᵥ f) z := by
    rw [sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro y _
    have a := h.jump_nonneg z y
    by_cases ok : good y
    · rw [ite_eq_left ok]
      linarith only [mul_le_mul_of_nonneg_left (covered y ok) a]
    · rw [ite_eq_right ok]
      linarith only [mul_nonneg a hr, mul_nonneg a (pos y)]
  have row : (∑ y, A z y) ≤ 1 - s := by linarith only [h.jump_sum z, h.stop_lower z]
  rw [Pi.add_apply]
  linarith only [cmp, h.jumping z, h.bad_mass z, mul_le_mul_of_nonneg_right row hr]

theorem match_loss {f : V → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (lower : ∀ y, 1 - r ≤ f y) {x : V} (hx : good x) :
    1 - (δ + r) ≤ (M *ᵥ f) x := by
  have cmp : (∑ y, M x y) * (1 - r) ≤ (M *ᵥ f) x := by
    rw [sum_mul]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (lower y) (h.match_nonneg x y)
  linarith only [cmp, h.matching x hx, mul_le_mul_of_nonneg_right (h.match_sum x) hr]

theorem lower (n : ℕ) {x : V} (hx : good x) :
    1 - ((1 - s) ^ n + n * (2 * δ + ε)) ≤ (paths M A n *ᵥ ρ) x := by
  induction n generalizing x with
  | zero => simp [paths]
  | succ n ih =>
    have d := h.deficit
    have e := h.missed
    have p : 0 ≤ 1 - s := sub_nonneg.mpr h.min_le_one
    have r : 0 ≤ (1 - s) ^ n + (n : ℝ) * (2 * δ + ε) := by positivity
    have pos (y : V) : 0 ≤ (paths M A n *ᵥ ρ) y :=
      sum_nonneg fun z _ => mul_nonneg (h.toLaw.path_nonneg n y z) (h.stop_nonneg z)
    have step := h.jump_loss pos r (fun _ hy => ih hy)
    rw [next_mass]
    refine le_trans ?_ (h.match_loss (by positivity) step hx)
    rw [pow_succ, Nat.cast_succ]
    have b : 0 ≤ s * (n * (2 * δ + ε)) :=
      mul_nonneg h.min_nonneg (by positivity)
    linarith only [b]

private theorem upper_step {f : V → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ y, f y ≤ r) (y : V) : (M *ᵥ (ρ + A *ᵥ f)) y ≤ σ + r := by
  have j (z : V) : (A *ᵥ f) z ≤ r := by
    calc
      _ ≤ (∑ w, A z w) * r := by
        rw [sum_mul]
        exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hf w) (h.jump_nonneg z w)
      _ ≤ _ := mul_le_of_le_one_left hr (by linarith only [h.stop_nonneg z, h.jump_sum z])
  calc
    _ ≤ (∑ z, M y z) * (σ + r) := by
      rw [sum_mul]
      exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (add_le_add (h.stop_upper z) (j z)) (h.match_nonneg y z)
    _ ≤ _ := mul_le_of_le_one_left (add_nonneg h.max_nonneg hr) (h.match_sum y)

/-- Keep between two and n+1 jumps. The loss is the sum of early stops,
the tail, and the exceptional mass charged at each pair of decisions. -/
theorem kept_lower (n : ℕ) {x : V} (hx : good x) :
    1 - 2 * σ - (1 - s) ^ (n + 2) - (n + 2 : ℝ) * (2 * δ + ε) ≤
      (kept M A n *ᵥ ρ) x := by
  have first (y : V) : (paths M A 1 *ᵥ ρ) y ≤ σ := by
    rw [next_mass]
    simpa using h.upper_step (r := 0) (f := paths M A 0 *ᵥ ρ) le_rfl
      (fun z => by simp [paths]) y
  have early : (paths M A 2 *ᵥ ρ) x ≤ σ + σ := by
    rw [next_mass]
    exact h.upper_step h.max_nonneg first x
  have all := h.lower (n + 2) hx
  rw [split, add_mulVec, Pi.add_apply] at all
  push_cast at all
  linarith only [early, all]

end Estimates

end TotalColoring.StoppedWalk
