import TotalColoring.SelectionLocalJoint

/-!
# One run satisfying all the local bounds

Use the vacancy and loss estimates at each tested vertex, the supplied
even moments for the waiting counts and the exponential moment bound
for the open counts. The same run controls both families and leaves
a conflict-free family of retained positive-weight paths.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P V C I J : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
  [DecidableEq C] [Fintype C] {R : ℕ}

namespace VacancyData

variable (D : VacancyData P V C R) (B : BitTable P R) (K : P → Run P R → Prop)
  (mask : P → Finset P) (A : I → Finset V) (U : J → Finset P) (k : J → ℕ)

def MomentBudget (err : ℝ) : Prop :=
  ∀ i, ∃ n : ℕ, ∃ t : ℝ, 0 < t ∧ t ≤ 2 * D.epsilon / 3 ∧
    B.source.law.avg (fun x =>
      |D.score K (A i) x - B.source.law.avg (D.score K (A i))| ^ (2 * n)) ≤
        err * t ^ (2 * n)

def OpenBudget (err : ℝ) : Prop :=
  ∀ j, ∃ h m : ℝ, 0 ≤ h ∧ D.budgetConstant * (∑ p ∈ U j, D.weight p) / D.degree ≤ m ∧
    Real.exp ((Real.exp h - 1) * m - h * k j) ≤ err

structure GoodRun (x : Run P R) : Prop where
  positive : 0 < B.source.law.mass x
  opened : ∀ p, K p x → p ∈ D.active ∧ D.schedule.opened p (x p)
  compatible : ∀ p q, p ≠ q → q ∈ D.process.tests.tested p → ¬ (K p x ∧ K q x)
  waiting : ∀ i, (D.waiting K (A i) x : ℝ) < D.epsilon * D.degree
  loads : ∀ j, D.schedule.openCount (U j) x < k j

variable [Fintype I] [Fintype J]

theorem simultaneous (hB : D.process.recipe.calibrated B) (sub : D.Retained K)
    (rule : ∀ p ∈ D.active, D.schedule.Reads R (mask p) (K p))
    {d r q : ℕ} (counts : D.Counts mask A U d r q)
    (sets : ∀ i, A i ⊆ D.real ∧ ((A i).card : ℝ) ≤ D.degree)
    (keep : ∀ i, ∀ v ∈ A i, 1 - D.epsilon / 3 ≤
      ∑ p ∈ D.graph.incident v, B.source.law.prob (K p))
    (moment : D.MomentBudget B K A (localRisk (dependencyLimit d r q R)))
    (load : D.OpenBudget U k (localRisk (dependencyLimit d r q R))) :
    ∃ x, D.GoodRun B K A U k x := by
  have tail (i : I ⊕ J) : B.source.law.prob (D.failure K A U k i) ≤
      localRisk (dependencyLimit d r q R) := by
    cases i with
    | inl i =>
      obtain ⟨n, t, ht, small, bound⟩ := moment i
      exact D.waiting_tail B K sub (A i) (sets i).1 (sets i).2 (keep i) n ht small bound
    | inr j =>
      obtain ⟨h, m, hh, bound, risk⟩ := load j
      exact (D.open_tail hB (U j) hh bound (k j)).trans risk
  obtain ⟨x, hx, hw, ho⟩ := D.joint_avoidance K mask A U k hB sub rule counts tail
  refine ⟨x, hx, ?_, ?_, hw, ho⟩
  · intro p hp
    have h := D.schedule.selected_open (sub p x hp)
    exact ⟨D.restrict_open B x p (by rw [D.restrict_of_mass hB hx]; exact h), h⟩
  · intro p q hne ht h
    exact D.process.tests.no_conflicts R R x p q hne ht ⟨sub p x h.1, sub q x h.2⟩

end VacancyData

namespace MenuData

variable (D : MenuData P V C) (T : D.Parameters R)
  (K : P → Run P R → Prop) (mask : P → Finset P)
  (A : I → Finset V) (U : J → Finset P) (k : J → ℕ)

/-- Explicit tolerances at tested vertices. The loss is measured
under the calibrated law, counting each deleted selection once. -/
structure VertexLoss (err small core : ℝ) : Prop where
  nonnegative : 0 ≤ core
  scale : 2 * D.tau + ((D.toVacancyData T).badFactor + 1) * D.tau₁ + core ≤ T.epsilon / 6
  fine : err + small ≤ T.epsilon / 50
  miss : ∀ i, ∀ v ∈ A i, (∑ j, T.sigma j) * (D.missedAt v).card / D.degree ≤ err
  loss : ∀ B, (D.toVacancyData T).process.recipe.calibrated B → ∀ i, ∀ v ∈ A i,
    ∑ p ∈ D.graph.incident v, B.source.law.prob
      (fun z => (D.toVacancyData T).schedule.selected R z p ∧ ¬K p z) ≤
        D.tau + 3 * core / 10 + small + T.epsilon / 50

variable [Fintype I] [Fintype J]

theorem exists_good_run (steps : (D.toVacancyData T).SmallSteps)
    (simple : ∀ p, D.full p ≠ 0 → D.a p ≠ D.b p) (htau : 0 ≤ D.tau)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / D.degree = 1 - T.epsilon / 8)
    (sub : (D.toVacancyData T).Retained K)
    (rule : ∀ p ∈ (D.toVacancyData T).active,
      (D.toVacancyData T).schedule.Reads R (mask p) (K p))
    {d r q : ℕ} (counts : (D.toVacancyData T).Counts mask A U d r q)
    (sets : ∀ i, A i ⊆ D.real ∧ ((A i).card : ℝ) ≤ D.degree)
    {err small core : ℝ} (loss : D.VertexLoss T K A err small core)
    (moment : ∀ B, (D.toVacancyData T).process.recipe.calibrated B →
      (D.toVacancyData T).MomentBudget B K A (localRisk (dependencyLimit d r q R)))
    (load : (D.toVacancyData T).OpenBudget U k (localRisk (dependencyLimit d r q R))) :
    ∃ B, (D.toVacancyData T).process.recipe.calibrated B ∧
      ∃ x, (D.toVacancyData T).GoodRun B K A U k x := by
  obtain ⟨B, hB⟩ := (D.toVacancyData T).process.exists_calibrated
  refine ⟨B, hB, (D.toVacancyData T).simultaneous B K mask A U k hB sub rule
    counts sets ?_ (moment B hB) load⟩
  intro i v hv
  exact D.kept_vertex T hB steps simple htau endtime K sub v ((sets i).1 hv)
    loss.nonnegative (loss.miss i v hv) loss.scale loss.fine (loss.loss B hB i v hv)

end MenuData

end

end TotalColoring.Selection
