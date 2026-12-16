import MultiMoments.Update

/-!
## Changing the opening rate at one coordinate

After a change of law at a single coordinate we can use the trivial
probability bound there. Every sum with weights in the unit interval
then increases by at most one.
-/

namespace MultiTotal.Moments

open Function Finset MeasureTheory
noncomputable section

variable {Q : Type} [DecidableEq Q]

def raiseAt (p : Q → ℝ) (i j : Q) : ℝ := if j = i then 1 else p j

theorem raised_rate {A : Type} [MeasurableSpace A] (D : Q → Measure A) (i : Q)
    (ν : Measure A) [IsProbabilityMeasure ν] {opened : Q → A → Prop} {p : Q → ℝ}
    (hp : ∀ q, (D q).real {a | opened q a} ≤ p q) (q : Q) :
    (update D i ν q).real {a | opened q a} ≤ raiseAt p i q := by
  by_cases e : q = i
  · subst q
    rw [update_self, raiseAt, ite_eq_left rfl]
    exact measureReal_le_one
  rw [update_of_ne e, raiseAt, ite_eq_right e]
  exact hp q

theorem raised_sum (p : Q → ℝ) (i : Q) (pn : ∀ q, 0 ≤ p q)
    (w : Q → ℝ) (hw : ∀ q, 0 ≤ w q ∧ w q ≤ 1) (L : Finset Q) :
    (∑ q ∈ L, raiseAt p i q * w q) ≤ (∑ q ∈ L, p q * w q) + 1 := by
  calc
    _ ≤ ∑ q ∈ L, (p q * w q + if q = i then 1 else 0) := by
      apply sum_le_sum
      intro q _
      by_cases e : q = i
      · rw [raiseAt, ite_eq_left e, ite_eq_left e, one_mul]
        exact (hw q).2.trans (le_add_of_nonneg_left (mul_nonneg (pn q) (hw q).1))
      simp [raiseAt, e]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_eq' L i (fun _ => (1 : ℝ))]
      refine add_le_add le_rfl ?_
      by_cases hi : i ∈ L <;> simp [hi]

end
end MultiTotal.Moments
