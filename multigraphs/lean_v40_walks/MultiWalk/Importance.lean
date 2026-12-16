import TotalColoring.ReturnWeights
import MultiBalance.Regional

/-! The maximum of the two diffusion tests in Step 1 of Theorem 5.4.
Exceptional starts use the indicator of their assigned class. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] {Q : Matrix V V ℝ}
    {d h : ℕ} {γ l : ℝ} {S : Finset V} {E : V → Option I}

def importance (Q : Matrix V V ℝ) (E : V → Option I) (d h : ℕ) (γ l : ℝ) (x y : V) : ℝ :=
  if E x = E y then
    if E x = none then (d : ℝ) * max (γ * (Q ^ 2) x y / 100) (l * (Q ^ (2*h)) x y)
    else 1
  else 0

theorem importance_sym (q : Kernel Q) (x y : V) :
    importance Q E d h γ l x y = importance Q E d h γ l y x := by
  by_cases eq : E x = E y
  · simp only [importance,eq,ite_true,(q.power 2).flip x y,(q.power (2*h)).flip x y]
  simp [importance,eq,Ne.symm eq]

theorem importance_nn (q : Kernel Q) (gp : 0 < γ) (_lp : 0 < l) (x y : V) :
    0 ≤ importance Q E d h γ l x y := by
  have a := (q.power 2).nn x y
  unfold importance
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (le_max_of_le_left
      (div_nonneg (mul_nonneg gp.le a) (by norm_num)))
  · exact zero_le_one
  exact le_rfl

theorem importance_le (q : Kernel Q) (dp : 0 < d) (gp : 0 < γ) (lp : 0 < l)
    (cap : ∀ i j, Q i j ≤ 100 / (γ * d))
    (ret : ∀ x ∈ S, E x = none → (Q ^ (2*h)) x x ≤ 1 / (l * d))
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    importance Q E d h γ l x y ≤ 1 := by
  unfold importance
  split
  next eq =>
    split
    next plain =>
      have le := q.power_cap cap 1 x y
      have other := q.even_cross x y h (ret x hx plain) (ret y hy (eq.symm.trans plain))
      rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
      refine max_le ?_ ?_
      · calc
          _ ≤ (d : ℝ) * (γ * (100 / (γ * d)) / 100) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left le gp.le) (by norm_num)) (Nat.cast_nonneg _)
          _ = 1 := by field_simp
      · calc
          _ ≤ (d : ℝ) * (l * (1 / (l * d))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left other lp.le) (Nat.cast_nonneg _)
          _ = 1 := by field_simp
    exact le_rfl
  exact zero_le_one

end
end MultiTotal.Walk
