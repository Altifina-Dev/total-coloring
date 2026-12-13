import TotalColoring.CleanWalk
import TotalColoring.WalkRisk

/-! Quantitative loss from avoiding repetitions. The visited set grows
by two vertices at each jump. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]
    {M A : Matrix V V ℝ} {ρ : V → ℝ} {p : ℝ}

theorem clean_mass_step (M A : Matrix V V ℝ) (ρ : V → ℝ) (n : ℕ) (B : Finset V) (x : V) :
    (clean M A (n + 1) B *ᵥ ρ) x =
      ∑ z, avoid M B x z * (ρ z + (A *ᵥ (clean M A n (insert x (insert z B)) *ᵥ ρ)) z) := by
  rw [clean, Pi.add_apply, add_mulVec, Pi.add_apply]
  simp only [front, base, Matrix.of_apply, mulVec, dotProduct, sum_mul, mul_add, mul_sum,
    sum_add_distrib, mul_assoc]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem matching_cost (hm : Kernel M) {B : Finset V} {x : V}
    {f g : V → ℝ} {r : ℝ} (pos : 0 ≤ r) (cap : ∀ z, f z ≤ 1) (diff : ∀ z, f z - g z ≤ r) :
    (M *ᵥ f) x - (∑ z, avoid M B x z * g z) ≤ risk M B x + r := by
  change (∑ z, M x z * f z) - _ ≤ _
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ z, (M x z - avoid M B x z + M x z * r) := by
      apply sum_le_sum
      intro z _
      have le := avoid_le hm B x z
      have t := mul_le_of_le_one_right (sub_nonneg.mpr le) (cap z)
      have u := mul_le_mul_of_nonneg_left (diff z) (avoid_nonneg hm B x z)
      linarith only [t, u, mul_le_mul_of_nonneg_right le pos]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_left pos (hm.row x))

namespace Law

variable (h : Law M A ρ) (hm : Kernel M) (ha : Kernel A) (hp : 0 ≤ p) (cap : ∀ x y, A x y ≤ p)

include h hm ha hp cap

theorem clean_loss (n : ℕ) (B : Finset V) (x : V) :
    (paths M A n *ᵥ ρ) x - (clean M A n B *ᵥ ρ) x ≤
      risk M B x + 2 * p * n * (B.card + 2 * (n : ℝ)) := by
  induction n generalizing B x with
  | zero => simpa [paths, clean] using risk_nn hm B x
  | succ n ih =>
    rw [next_mass, clean_mass_step]
    apply matching_cost hm (by positivity)
    · intro z
      have one (w : V) := h.stopped_mass n w
      exact (add_le_add le_rfl (show (A *ᵥ (paths M A n *ᵥ ρ)) z ≤ ∑ w, A z w from
        sum_le_sum fun w _ => mul_le_of_le_one_right (ha.nn z w) (one w))).trans (h.jump_sum z)
    intro z
    let T := insert x (insert z B)
    have size : (T.card : ℝ) ≤ B.card + 2 := by
      have step : T.card ≤ B.card + 2 := (card_insert_le _ _).trans
        (Nat.add_le_add_right (card_insert_le _ _) 1)
      exact_mod_cast step
    rw [Pi.add_apply, add_sub_add_left_eq_sub, ← Pi.sub_apply, ← mulVec_sub]
    refine le_trans (jump_risk hm ha hp cap T z (r := 2 * p * n * (T.card + 2 * (n : ℝ)))
      (by positivity) (fun w => ih T w)) ?_
    rw [Nat.cast_succ]
    linarith only [show 0 ≤ p * n by positivity, mul_le_mul_of_nonneg_left size hp,
      mul_le_mul_of_nonneg_left size (show 0 ≤ p * n by positivity)]

theorem simple_loss (n : ℕ) (x : V) :
    (kept M A n *ᵥ ρ) x - (simpleKept M A n ∅ *ᵥ ρ) x ≤
      4 * p * ((n : ℝ) + 2) ^ 2 := by
  have cmp : (clean M A 2 ∅ *ᵥ ρ) x ≤ (paths M A 2 *ᵥ ρ) x :=
    sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right ((clean_below hm ha 2) ∅ x y).2 (h.stop_nonneg y)
  have total := h.clean_loss hm ha hp cap (n + 2) ∅ x
  rw [split, clean_split, Pi.add_apply, add_mulVec, add_mulVec, Pi.add_apply, Pi.add_apply] at total
  have zero : risk M ∅ x = 0 := by simp [risk, avoid]
  rw [zero, card_empty, Nat.cast_zero, Nat.cast_add, Nat.cast_ofNat] at total
  linarith only [cmp, total]

end Law

end TotalColoring.StoppedWalk
