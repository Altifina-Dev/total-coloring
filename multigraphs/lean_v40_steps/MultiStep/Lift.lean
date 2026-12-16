import MultiWalk.Actual

/-!
## Extending a transition matrix by zero

The active vertices embed in the full padded vertex type. The extension
has no transitions involving an inactive vertex. Products preserve this
property. At time zero the identity acts on the entire type, so the
unrestricted matrix equality for powers requires a positive exponent.
-/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V W : Type} (f : V ↪ W) (Q : Matrix V V ℝ)

def liftKernel : Matrix W W ℝ :=
  Matrix.of fun x y =>
    if hx : x ∈ Set.range f then
      if hy : y ∈ Set.range f then Q hx.choose hy.choose else 0
    else 0

@[simp] theorem liftKernel_apply (x y : V) :
    liftKernel f Q (f x) (f y) = Q x y := by
  have hx : f x ∈ Set.range f := ⟨x, rfl⟩
  have hy : f y ∈ Set.range f := ⟨y, rfl⟩
  rw [liftKernel, Matrix.of_apply, dite_eq_left hx, dite_eq_left hy,
    f.injective hx.choose_spec, f.injective hy.choose_spec]

theorem liftKernel_zero_left {x : W} (hx : x ∉ Set.range f) (y : W) :
    liftKernel f Q x y = 0 := by
  rw [liftKernel, Matrix.of_apply, dite_eq_right hx]

theorem liftKernel_zero_right (x : W) {y : W} (hy : y ∉ Set.range f) :
    liftKernel f Q x y = 0 := by
  rw [liftKernel, Matrix.of_apply]
  by_cases hx : x ∈ Set.range f
  · rw [dite_eq_left hx, dite_eq_right hy]
  · rw [dite_eq_right hx]

theorem liftKernel_transpose : (liftKernel f Q)ᵀ = liftKernel f Qᵀ := by
  ext x y
  simp only [Matrix.transpose_apply, liftKernel, Matrix.of_apply]
  split_ifs <;> rfl

theorem liftKernel_nonneg {Q : Matrix V V ℝ} (nn : ∀ x y, 0 ≤ Q x y) (x y : W) :
    0 ≤ liftKernel f Q x y := by
  rw [liftKernel, Matrix.of_apply]
  split_ifs
  · exact nn _ _
  all_goals exact le_rfl

theorem liftKernel_cap {Q : Matrix V V ℝ} {c : ℝ} (cp : 0 ≤ c)
    (cap : ∀ x y, Q x y ≤ c) (x y : W) : liftKernel f Q x y ≤ c := by
  rw [liftKernel, Matrix.of_apply]
  split_ifs
  · exact cap _ _
  all_goals exact cp

variable [Fintype V] [Fintype W]

private theorem sum_lift (a : W → ℝ) (zero : ∀ x, x ∉ Set.range f → a x = 0) :
    ∑ x, a x = ∑ x, a (f x) := by
  calc
    _ = ∑ x ∈ univ.map f, a x := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro x _ out
      apply zero
      rintro ⟨v, rfl⟩
      exact out (mem_map.mpr ⟨v, mem_univ _, rfl⟩)
    _ = _ := sum_map _ _ _

theorem liftKernel_row (x : V) :
    ∑ y, liftKernel f Q (f x) y = ∑ y, Q x y := by
  rw [sum_lift f _ (fun y hy => liftKernel_zero_right f Q (f x) hy)]
  simp only [liftKernel_apply]

theorem liftKernel_kernel {Q : Matrix V V ℝ} (h : Kernel Q) : Kernel (liftKernel f Q) := by
  refine ⟨liftKernel_nonneg f h.nn, ?_, ?_⟩
  · rw [liftKernel_transpose, h.sym]
  intro x
  by_cases hx : x ∈ Set.range f
  · obtain ⟨v, rfl⟩ := hx
    rw [liftKernel_row]
    exact h.row v
  simp [liftKernel_zero_left f Q hx]

theorem liftKernel_mulVec (a : W → ℝ) (x : V) :
    (liftKernel f Q *ᵥ a) (f x) = (Q *ᵥ (a ∘ f)) x := by
  change (∑ y, liftKernel f Q (f x) y * a y) = ∑ y, Q x y * a (f y)
  rw [sum_lift f _ (fun y hy => by rw [liftKernel_zero_right f Q _ hy, zero_mul])]
  simp only [liftKernel_apply]

theorem liftKernel_mul (R : Matrix V V ℝ) :
    liftKernel f Q * liftKernel f R = liftKernel f (Q * R) := by
  ext x y
  rw [Matrix.mul_apply]
  by_cases hx : x ∈ Set.range f
  · obtain ⟨v, rfl⟩ := hx
    by_cases hy : y ∈ Set.range f
    · obtain ⟨w, rfl⟩ := hy
      rw [sum_lift f _ (fun z hz => by rw [liftKernel_zero_right f Q _ hz, zero_mul])]
      simp only [liftKernel_apply, Matrix.mul_apply]
    simp [liftKernel_zero_right f R _ hy, liftKernel_zero_right f (Q * R) _ hy]
  simp [liftKernel_zero_left f Q hx, liftKernel_zero_left f (Q * R) hx]

theorem liftKernel_cut (S : Finset V) :
    cut (liftKernel f Q) (S.map f) = cut Q S := by
  rw [cut_sum, cut_sum, sum_map]
  refine sum_congr rfl fun x _ => ?_
  have sub : Sᶜ.map f ⊆ (S.map f)ᶜ := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
    exact mem_compl.mpr fun h => (mem_compl.mp hz) ((mem_map' f).mp h)
  calc
    _ = ∑ y ∈ Sᶜ.map f, liftKernel f Q (f x) y := by
      symm
      refine sum_subset sub ?_
      intro y hy away
      apply liftKernel_zero_right
      rintro ⟨z, rfl⟩
      exact away (mem_map.mpr ⟨z, mem_compl.mpr (fun hz =>
        (mem_compl.mp hy) (mem_map.mpr ⟨z, hz, rfl⟩)), rfl⟩)
    _ = _ := by simp only [sum_map, liftKernel_apply]

variable [DecidableEq V] [DecidableEq W]

theorem liftKernel_pow_pos {n : ℕ} (hn : 0 < n) :
    (liftKernel f Q) ^ n = liftKernel f (Q ^ n) := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ k =>
    clear hn
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, liftKernel_mul, ← pow_succ]

theorem liftKernel_pow (n : ℕ) (x y : V) :
    ((liftKernel f Q) ^ n) (f x) (f y) = (Q ^ n) x y := by
  cases n with
  | zero => simp [Matrix.one_apply, f.injective.eq_iff]
  | succ n => rw [liftKernel_pow_pos _ _ (Nat.succ_pos n), liftKernel_apply]

theorem liftKernel_pow_zero_left {n : ℕ} (hn : 0 < n) {x : W} (hx : x ∉ Set.range f) (y : W) :
    ((liftKernel f Q) ^ n) x y = 0 := by
  rw [liftKernel_pow_pos f Q hn, liftKernel_zero_left f _ hx]

theorem liftKernel_pow_zero_right {n : ℕ} (hn : 0 < n) (x : W) {y : W} (hy : y ∉ Set.range f) :
    ((liftKernel f Q) ^ n) x y = 0 := by
  rw [liftKernel_pow_pos f Q hn, liftKernel_zero_right f _ x hy]

end
end MultiTotal.Walk
