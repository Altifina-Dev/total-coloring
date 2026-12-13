import TotalColoring.Endpoints

/-! Section 7. A simultaneous bound for deleting matching and jump
transitions. The cost depends on the number of remaining jumps, and
is valid uniformly over the entire history of visited vertices. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V] {M A D E : Matrix V V ℝ} {ρ : V → ℝ}

/-- D and E are the two matrices after deletions. -/
structure Deletion (M A D E : Matrix V V ℝ) (ρ : V → ℝ) : Prop where
  law : Law M A ρ
  hm : Kernel M
  ha : Kernel A
  hd : ∀ x y, 0 ≤ D x y
  he : ∀ x y, 0 ≤ E x y
  dm : ∀ x y, D x y ≤ M x y
  ea : ∀ x y, E x y ≤ A x y

noncomputable def removed (M D : Matrix V V ℝ) (x : V) := ∑ y, (M x y - D x y)

noncomputable def cost (M A D E : Matrix V V ℝ) : ℕ → V → ℝ
  | 0 => removed M D
  | n + 1 => removed M D + M *ᵥ (removed A E + A *ᵥ cost M A D E n)

namespace Deletion

variable (h : Deletion M A D E ρ)

include h

theorem rm (x : V) : 0 ≤ removed M D x := sum_nonneg fun y _ => sub_nonneg.mpr (h.dm x y)

theorem ra (x : V) : 0 ≤ removed A E x := sum_nonneg fun y _ => sub_nonneg.mpr (h.ea x y)

theorem positive (n : ℕ) (x : V) : 0 ≤ cost M A D E n x := by
  induction n generalizing x with
  | zero => exact h.rm x
  | succ n ih =>
    rw [cost, Pi.add_apply]
    exact add_nonneg (h.rm x) (h.hm.positive (fun y =>
      add_nonneg (h.ra y) (h.ha.positive ih y)) x)

theorem cost_sum (n : ℕ) :
    ∑ x, cost M A D E n x ≤
      ((n : ℝ) + 1) * (∑ x, removed M D x) + n * (∑ z, removed A E z) := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    have step := h.hm.mass (show ∀ z, 0 ≤ (removed A E + A *ᵥ cost M A D E n) z from
      fun z => add_nonneg (h.ra z) (h.ha.positive (h.positive n) z))
    simp only [cost, Pi.add_apply, sum_add_distrib, Nat.cast_succ] at step ⊢
    linarith only [step, h.ha.mass (h.positive n), ih]

theorem cost_max {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (match_cap : ∀ x, removed M D x ≤ d) (jump_cap : ∀ x, removed A E x ≤ e)
    (n : ℕ) (x : V) :
    cost M A D E n x ≤ ((n : ℝ) + 1) * d + n * e := by
  induction n generalizing x with
  | zero => simpa [cost] using match_cap x
  | succ n ih =>
    have jump := h.ha.apply_cap (by positivity) ih
    have step := h.hm.apply_cap (by positivity)
      (fun z => add_le_add (jump_cap z) (jump z))
    rw [cost, Pi.add_apply, Nat.cast_succ]
    exact (add_le_add (match_cap x) (step x)).trans_eq (by ring)

omit h in
private theorem reduce {m d f g r : ℝ} (dm : d ≤ m) (nd : 0 ≤ d)
    (fr : f - g ≤ r) (cap : f ≤ 1) (hr : 0 ≤ r) :
    m * f - d * g ≤ m - d + m * r := by
  linarith only [mul_le_of_le_one_right (sub_nonneg.mpr dm) cap,
    mul_le_mul_of_nonneg_left fr nd, mul_le_mul_of_nonneg_right dm hr]

theorem jump {f g : V → ℝ} {n : ℕ} (diff : ∀ w, f w - g w ≤ cost M A D E n w)
    (cap : ∀ w, f w ≤ 1) (z : V) :
    (ρ z + (A *ᵥ f) z) - (ρ z + (E *ᵥ g) z) ≤
      removed A E z + (A *ᵥ cost M A D E n) z := by
  rw [add_sub_add_left_eq_sub]
  simp only [removed, mulVec, dotProduct, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_le_sum fun w _ => reduce (h.ea z w) (h.he z w) (diff w) (cap w) (h.positive n w)

variable [DecidableEq V]

theorem clean_cap (n : ℕ) (B : Finset V) (x : V) : (clean M A n B *ᵥ ρ) x ≤ 1 :=
  le_trans (sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (clean_below h.hm h.ha n B x y).2 (h.law.stop_nonneg y))
    (h.law.stopped_mass n x)

theorem clean_cost (n : ℕ) (B : Finset V) (x : V) :
    (clean M A (n + 1) B *ᵥ ρ) x - (clean D E (n + 1) B *ᵥ ρ) x ≤ cost M A D E n x := by
  induction n generalizing B x with
  | zero =>
    rw [clean_mass_step, clean_mass_step]
    simp only [clean, Pi.zero_apply, zero_mulVec, mulVec_zero, add_zero, cost, removed,
      ← sum_sub_distrib]
    apply sum_le_sum
    intro z _
    unfold avoid
    split
    · simpa only [zero_mul, sub_zero] using sub_nonneg.mpr (h.dm x z)
    · have low : 0 ≤ ∑ j, A z j := sum_nonneg fun j _ => h.ha.nn z j
      rw [← sub_mul]
      exact mul_le_of_le_one_right (sub_nonneg.mpr (h.dm x z))
        ((le_add_of_nonneg_right low).trans (h.law.jump_sum z))
  | succ n ih =>
    rw [clean_mass_step, clean_mass_step, cost, Pi.add_apply]
    change _ ≤ (∑ z, (M x z - D x z)) +
      ∑ z, M x z * (removed A E z + (A *ᵥ cost M A D E n) z)
    rw [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro z _
    let F := insert x (insert z B)
    have cap := h.clean_cap (n + 1) F
    have row : (A *ᵥ (clean M A (n + 1) F *ᵥ ρ)) z ≤ ∑ w, A z w :=
      sum_le_sum fun w _ => mul_le_of_le_one_right (h.ha.nn z w) (cap w)
    have nn := add_nonneg (h.ra z) (h.ha.positive (h.positive n) z)
    unfold avoid
    split
    · simp only [zero_mul, sub_zero]
      exact add_nonneg (sub_nonneg.mpr (h.dm x z)) (mul_nonneg (h.hm.nn x z) nn)
    · exact reduce (h.dm x z) (h.hd x z) (h.jump (ih F) cap z)
        ((add_le_add le_rfl row).trans (h.law.jump_sum z)) nn

end Deletion

end TotalColoring.StoppedWalk
