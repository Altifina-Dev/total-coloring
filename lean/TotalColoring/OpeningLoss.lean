import TotalColoring.SelectionLocalOpen

/-! The two random deletion costs of Section 8, Step 2. Condition on
the focal path being open by multiplying the indicators. The tested
set may depend on the path but never contains that path. -/

namespace TotalColoring.Selection.Source
open Finset
open scoped Classical
noncomputable section

variable {P A : Type} [Fintype P] [DecidableEq P] [Fintype A]
    (D : Source P A) (S : Schedule P A)

theorem joint_open (p q : P) (ne : p ≠ q) :
    D.law.prob (fun x => S.opened p (x p) ∧ S.opened q (x q)) =
    D.openRate S p * D.openRate S q := by
  let f (z : P) (a : A) := if S.opened z a then (1 : ℝ) else 0
  have eq := D.product_avg {p, q} f
  simp only [prod_insert (notMem_singleton.mpr ne), prod_singleton] at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · unfold Law.prob Law.avg
    apply sum_congr rfl
    intro x _
    by_cases hp : S.opened p (x p) <;> by_cases hq : S.opened q (x q) <;>
      simp [hp, hq, f]
  · simp [openRate, f, mul_ite]

theorem crowded (p : P) (U : Finset P) (out : p ∉ U) {k : ℕ} (hk : 0 < k)
    (event : (P → A) → Prop)
    (trigger : ∀ x, event x → S.opened p (x p) ∧ k ≤ S.openCount U x) :
    D.law.prob event ≤ D.openRate S p * (∑ q ∈ U, D.openRate S q) / k := by
  rw [le_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k), mul_sum]
  have rewrite (q : P) (hq : q ∈ U) :
      D.openRate S p * D.openRate S q =
        D.law.prob (fun x => S.opened p (x p) ∧ S.opened q (x q)) :=
    (D.joint_open S p q (fun eq => out (eq.symm ▸ hq))).symm
  rw [sum_congr rfl rewrite]
  unfold Law.prob
  rw [sum_mul, sum_comm (s := U)]
  apply sum_le_sum
  intro x hx
  have nn := D.law.nonneg x hx
  by_cases hit : event x
  · obtain ⟨hp, count⟩ := trigger x hit
    simp only [hit, ite_true, hp, true_and, ← sum_filter, sum_const, nsmul_eq_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) nn
  · rw [ite_eq_right hit, zero_mul]
    exact sum_nonneg fun q _ => by split <;> first | exact nn | exact le_rfl

theorem collision (p : P) (U : Finset P) (event : (P → A) → Prop)
    (trigger : ∀ x, event x → S.opened p (x p) ∧
        ∃ q ∈ U, q ≠ p ∧ S.opened q (x q)) :
    D.law.prob event ≤ D.openRate S p * ∑ q ∈ U, D.openRate S q := by
  have nn (q : P) : 0 ≤ D.openRate S q := by
    unfold openRate
    exact sum_nonneg fun a _ => by split <;> first | exact D.nonneg q a | exact le_rfl
  have start := D.crowded S p (U.erase p) (notMem_erase _ _) Nat.zero_lt_one event
  rw [Nat.cast_one, div_one] at start
  refine le_trans (start ?_) (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun q _ _ => nn q)) (nn p))
  intro x hx
  obtain ⟨hp, q, hq, ne, op⟩ := trigger x hx
  exact ⟨hp, card_pos.mpr ⟨q, mem_filter.mpr ⟨mem_erase.mpr ⟨ne, hq⟩, op⟩⟩⟩

end
end TotalColoring.Selection.Source
