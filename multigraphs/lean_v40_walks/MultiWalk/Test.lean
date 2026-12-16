import MultiWalk.Importance

/-! The row test of Theorem 5.3 only requires one multiplication
by the reserve matrix. Higher powers preserve the same bound. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] {Q : Matrix V V ℝ}
    {d h : ℕ} {γ l : ℝ} {S : Finset V} {E : V → Option I}

theorem ordinary_test (q : Kernel Q) (m : V → ℕ) {c : ℝ} (cn : 0 ≤ c)
    (gp : 0 < γ) (lp : 0 < l) (hp : 0 < h) (budget : (γ / 100 + l) * c ≤ 1)
    (one : ∀ x, ∑ y ∈ S, Q x y * (m y : ℝ) ≤ c)
    (x : V) (plain : E x = none) :
    ∑ y ∈ S, (m y : ℝ) * importance Q E d h γ l x y ≤ d := by
  have two := q.weighted S (fun y => (m y : ℝ)) cn one (by decide : 1 ≤ 2) x
  have long := q.weighted S (fun y => (m y : ℝ)) cn one (by omega : 1 ≤ 2*h) x
  have point (y : V) : (m y : ℝ) * importance Q E d h γ l x y ≤
      (d : ℝ) * (γ/100 * ((Q ^ 2) x y * (m y : ℝ)) +
        l * ((Q ^ (2*h)) x y * (m y : ℝ))) := by
    have e := (q.power 2).nn x y
    have f := (q.power (2*h)).nn x y
    unfold importance
    rw [plain,ite_eq_left rfl]
    split
    · have le : max (γ * (Q ^ 2) x y / 100) (l * (Q ^ (2*h)) x y) ≤
          γ * (Q ^ 2) x y / 100 + l * (Q ^ (2*h)) x y :=
        max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg d))
        (Nat.cast_nonneg (m y))).trans_eq ?_
      ring
    · rw [mul_zero]
      positivity
  refine (sum_le_sum (s := S) (fun y _ => point y)).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
  apply mul_le_of_le_one_right (Nat.cast_nonneg _)
  refine (add_le_add (mul_le_mul_of_nonneg_left two (by positivity : 0 ≤ γ / 100))
    (mul_le_mul_of_nonneg_left long lp.le)).trans ?_
  rwa [← add_mul]

theorem balance_test (q : Kernel Q) (m : V → ℕ)
    (dp : 0 < d) (gp : 0 < γ) (lp : 0 < l) (hp : 0 < h)
    (cap : ∀ i j, Q i j ≤ 100 / (γ * d))
    (ret : ∀ x ∈ S, E x = none → (Q ^ (2*h)) x x ≤ 1 / (l * d))
    {c : ℝ} (cn : 0 ≤ c) (budget : (γ / 100 + l) * c ≤ 1)
    (one : ∀ x, ∑ y ∈ S, Q x y * (m y : ℝ) ≤ c)
    (exceptional : ∀ i, ∑ y ∈ S.filter (fun y => E y = some i), (m y : ℝ) ≤ d) :
    Graph.WeightTest S (importance Q E d h γ l) m d := by
  refine ⟨fun x _ y _ => importance_sym q x y,fun x hx y hy =>
    ⟨importance_nn q gp lp x y,importance_le q dp gp lp cap ret hx hy⟩,?_⟩
  intro x _ _
  cases ex : E x with
  | none => exact ordinary_test q m cn gp lp hp budget one x ex
  | some i =>
    refine le_trans (b := ∑ y ∈ S.filter (fun y => E y = some i), (m y : ℝ)) ?_ (exceptional i)
    rw [sum_filter]
    apply sum_le_sum
    intro y _
    by_cases ey : E y = some i
    · simp [importance,ex,ey]
    simp [importance,ex,ey,Ne.symm ey]

end
end MultiTotal.Walk
