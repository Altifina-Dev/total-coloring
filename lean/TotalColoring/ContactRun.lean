import TotalColoring.ContactCombined
import TotalColoring.ContactMaskMass

/-! A single outcome controlling small contacts, waiting sets and
open paths. Medium contacts are deleted before counting waiting
vertices, using the original selections in the contact tests. -/

namespace TotalColoring.Selection.ContactData

open Finset
open scoped Classical
noncomputable section

variable {P V S Z C I J : Type} [Fintype P] [DecidableEq P] [DecidableEq Z]
    [Fintype C] [DecidableEq C] [Fintype S] {R : ℕ} (D : ContactData P V C S)
    (W : VacancyData P Z C R) {B : BitTable P R} (K : P → Run P R → Prop)
    (mask : P → Finset P) {b m : ℝ}

def maskBound (b m : ℝ) := 2 * W.budgetConstant / W.degree * (b + 2 * m / D.t ^ 2)

theorem charge_bound (hB : W.process.recipe.calibrated B) (ht : 0 < D.t) (hm : 0 ≤ m)
    (rows : ∀ v, ∑ s, D.weight s v ≤ 1)
    (mass : ∀ c s, ∑ p, D.charge c s D.θ p * W.weight p ≤ m)
    (self : ∀ p, p ∈ mask p) (base : ∀ p, ∑ q ∈ mask p, W.weight q ≤ b) (p : P) :
    ∑ q ∈ D.jointMask mask p, B.source.pairRate W.schedule q ≤ D.maskBound W b m := by
  have nn (q) := (W.weights q).1
  have pos := W.positive
  have nc := W.budget_nn
  exact (W.pair_charge hB _).trans (mul_le_mul_of_nonneg_left
    ((D.jointMask_charge mask p (self p) W.weight nn).trans
      (add_le_add (base p) (D.mask_mass W.weight nn ht hm rows mass p))) (by positivity))

variable [Fintype I] [Fintype J] (A : I → Finset Z) (U : J → Finset P) (k : J → ℕ)

structure Budget (b m risk : ℝ) : Prop where
  cutoff : 0 < D.t
  tiny : 2 * D.t ≤ 1
  positive : 0 < D.ν
  baseNN : 0 ≤ b
  massNN : 0 ≤ m
  rows : ∀ v, ∑ s, D.weight s v ≤ 1
  mass : ∀ c s, ∑ p, D.charge c s D.θ p * W.weight p ≤ m
  mean : (∑ i, W.sigma i) / W.degree * m ≤ D.ν / 4
  maskMass : ∀ p, ∑ q ∈ mask p, W.weight q ≤ b
  small : ∃ l : ℕ, W.contactPrice (2 * D.t) (2 * W.budgetConstant / W.degree * m) 2 l ≤
    risk * (D.ν / 4) ^ (2 * l)
  score : ∃ l : ℕ,
    W.contactPrice (2 / W.degree) (4 * W.budgetConstant) (D.maskBound W b m) l ≤
      risk * (2 * W.epsilon / 3) ^ (2 * l)

theorem run (hB : W.process.recipe.calibrated B) (rule : W.FinalRule K mask)
    (self : ∀ p, p ∈ mask p) (sym : ∀ p q, q ∈ mask p → p ∈ mask q)
    {d r q : ℕ} (counts : W.Counts (D.jointMask mask) A (Sum.elim U D.tests) d r q)
    (sets : ∀ i, A i ⊆ W.real ∧ ((A i).card : ℝ) ≤ W.degree)
    (keep : ∀ i, ∀ v ∈ A i, 1 - W.epsilon / 3 ≤
      ∑ p ∈ W.graph.incident v, B.source.law.prob (D.joint W K p))
    (budget : D.Budget W mask b m (localRisk (dependencyLimit d r q R)))
    (load : W.OpenBudget U k (localRisk (dependencyLimit d r q R))) :
    ∃ x, W.GoodRun B (D.joint W K) A U k x ∧
      ∀ c s, D.load (D.joint W K) c s D.θ x ≤ D.ν := by
  have final := D.joint_final W K mask rule
  have tail (i : C × S) : B.source.law.prob (D.smallBad W i) ≤
      localRisk (dependencyLimit d r q R) := by
    obtain ⟨l, price⟩ := budget.small
    exact D.small_tail W i.1 i.2 hB budget.cutoff.le budget.tiny
      (D.small_mass W.weight (fun p => (W.weights p).1) budget.mass i.1 i.2)
      budget.positive budget.mean l price
  have moment : W.MomentBudget B (D.joint W K) A (localRisk (dependencyLimit d r q R)) := by
    intro i
    obtain ⟨l, price⟩ := budget.score
    have nonneg : 0 ≤ D.maskBound W b m := by
      have hb := budget.baseNN
      have hm := budget.massNN
      have pos := W.positive
      have nn := W.budget_nn
      unfold maskBound
      positivity
    have eps := W.epsilon_pos
    refine ⟨l, _, by positivity, le_rfl, le_trans ?_ price⟩
    exact W.score_contact_moment _ (A i) _ hB (D.joint_retained W K)
      (sets i).1 (sets i).2 final (D.jointMask_iff mask sym) nonneg
      (D.charge_bound W mask hB budget.cutoff budget.massNN budget.rows budget.mass
        self budget.maskMass) l
  obtain ⟨x, good, small⟩ := W.simultaneous_with _ _ A U k D.tests (D.smallBad W)
    hB (D.joint_retained W K) final (D.small_reads W) counts sets keep moment load tail
  exact ⟨x, good, fun c s => D.joint_light W K c s x (le_of_not_gt (small (c, s)))⟩

end
end TotalColoring.Selection.ContactData
