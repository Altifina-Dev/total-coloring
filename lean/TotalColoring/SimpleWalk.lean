import TotalColoring.Energy

/-! Section 7. A walk is a sequence of matching steps separated by jumps.
Excluding both vertices of a step from the remaining sequence enforces
simplicity. Reversal follows by commuting the two end extensions. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Family (V : Type*) := Finset V → Matrix V V ℝ

/-- At every step both endpoints must avoid the earlier vertices. -/
noncomputable def avoid (M : Matrix V V ℝ) (B : Finset V) (x y : V) : ℝ :=
  if x ∈ B ∨ y ∈ B then 0 else M x y

noncomputable def base (M : Matrix V V ℝ) : Family V :=
  fun B => Matrix.of (avoid M B)

noncomputable def front (M A : Matrix V V ℝ) (Q : Family V) : Family V :=
  fun B => Matrix.of fun x y => ∑ z, ∑ w, avoid M B x z * A z w *
    Q (insert x (insert z B)) w y

noncomputable def back (M A : Matrix V V ℝ) (Q : Family V) : Family V :=
  fun B => Matrix.of fun x y => ∑ u, ∑ v, Q (insert y (insert u B)) x v *
    A v u * avoid M B u y

omit [Fintype V] in
private theorem avoid_pair (M : Matrix V V ℝ) (B : Finset V) (x z u y : V) :
    avoid M B x z * avoid M (insert x (insert z B)) u y =
    avoid M (insert y (insert u B)) x z * avoid M B u y := by
  simp only [avoid, mem_insert]
  split_ifs <;> simp_all <;> grind

theorem front_base (M A : Matrix V V ℝ) : front M A (base M) = back M A (base M) := by
  funext B
  ext x y
  simp only [front, back, base, Matrix.of_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro z _
  linarith only [congrArg (fun r => r * A z u) (avoid_pair M B x z u y)]

theorem ends_commute (M A : Matrix V V ℝ) (Q : Family V) :
    front M A (back M A Q) = back M A (front M A Q) := by
  funext B
  ext x y
  simp only [front, back, Matrix.of_apply, mul_sum, sum_mul]
  have swap (f : V → V → V → V → ℝ) :
      ∑ z, ∑ w, ∑ u, ∑ v, f z w u v = ∑ u, ∑ v, ∑ z, ∑ w, f z w u v := by
    calc
      _ = ∑ z, ∑ u, ∑ w, ∑ v, f z w u v := sum_congr rfl fun _ _ => sum_comm
      _ = ∑ u, ∑ z, ∑ w, ∑ v, f z w u v := sum_comm
      _ = ∑ u, ∑ z, ∑ v, ∑ w, f z w u v :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_congr rfl fun _ _ => sum_comm
  rw [swap]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
    sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  have eq : insert y (insert u (insert x (insert z B))) =
      insert x (insert z (insert y (insert u B))) := by ext; simp; tauto
  rw [eq]
  have prod := congrArg (fun r => r * A z w * A v u *
    Q (insert x (insert z (insert y (insert u B)))) w v) (avoid_pair M B x z u y)
  linarith only [prod]

noncomputable def slice (M A : Matrix V V ℝ) : ℕ → Family V
  | 0 => base M
  | n + 1 => front M A (slice M A n)

theorem slice_back (M A : Matrix V V ℝ) (n : ℕ) :
    slice M A (n + 1) = back M A (slice M A n) := by
  induction n with
  | zero => exact front_base M A
  | succ n ih =>
    conv_lhs => rw [slice, ih, ends_commute]
    rfl

theorem slice_symm {M A : Matrix V V ℝ} (hm : Kernel M) (ha : Kernel A)
    (n : ℕ) (B : Finset V) (x y : V) :
    slice M A n B x y = slice M A n B y x := by
  induction n generalizing B x y with
  | zero =>
    have swap : (x ∈ B ∨ y ∈ B) ↔ (y ∈ B ∨ x ∈ B) := or_comm
    simp only [slice, base, Matrix.of_apply, avoid, hm.flip x y, swap]
  | succ n ih =>
    conv_lhs => rw [slice]
    conv_rhs => rw [slice_back]
    simp only [front, back, Matrix.of_apply]
    refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    have flip : avoid M B x z = avoid M B z x := by
      have swap : (x ∈ B ∨ z ∈ B) ↔ (z ∈ B ∨ x ∈ B) := or_comm
      simp only [avoid, hm.flip x z, swap]
    rw [flip, ha.flip z w, ih _ w y]
    ring

end TotalColoring.StoppedWalk
