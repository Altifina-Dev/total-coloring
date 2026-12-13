import TotalColoring.SelectionLocalPositive
import Mathlib.Data.Fintype.Sum

/-!
# Simultaneous avoidance for the path experiment

Only a positive-weight path can be retained in a run of positive
mass. Its deletion rule may inspect zero-weight paths, but their
records are fixed and they transmit no influence. Count the reads
and conflicts on the positive-weight paths throughout.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

def dependencyLimit (d r q R : ℕ) :=
  r * (d + 1) ^ (2 * R) * ((d + 1) ^ (2 * R) * q)

namespace VacancyData

variable {P V C I J : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
  [DecidableEq C] [Fintype C] {R : ℕ} (D : VacancyData P V C R)
  (K : P → Run P R → Prop) (mask : P → Finset P)
  (A : I → Finset V) (U : J → Finset P) (k : J → ℕ)

def activeMask (p : P) := if p ∈ D.active then mask p else ∅

def activeInspection (i : I ⊕ J) :=
  D.inspected (D.activeMask mask) A U i ∩ D.active

theorem active_depends (B : BitTable P R) (sub : D.Retained K)
    (rule : ∀ p ∈ D.active, D.schedule.Reads R (mask p) (K p)) (i : I ⊕ J) :
    Depends ((D.schedule.induced D.active).ball (2 * R) (D.activeInspection mask A U i))
      (fun x => D.failure K A U k i (D.restrictRun B x)) := by
  classical
  let L (p : P) (z : Run P R) := p ∈ D.active ∧ K p z
  have read (p : P) : D.schedule.Reads R (D.activeMask mask p) (L p) := by
    intro x y he
    by_cases hp : p ∈ D.active
    · rw [activeMask, ite_eq_left hp] at he
      exact and_congr Iff.rfl (rule p hp x y he)
    · simp [L, hp]
  have same : (fun x => D.failure K A U k i (D.restrictRun B x)) =
      (fun x => D.failure L A U k i (D.restrictRun B x)) := by
    funext x
    cases i with
    | inr _ => rfl
    | inl a =>
      have he (v : V) : D.covered K v (D.restrictRun B x) ↔
          D.covered L v (D.restrictRun B x) := by
        apply exists_congr
        intro p
        refine and_congr Iff.rfl ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
        exact D.restrict_open B x p (D.schedule.selected_open (sub p _ h))
      have hw : D.waiting K (A a) (D.restrictRun B x) =
          D.waiting L (A a) (D.restrictRun B x) := by
        unfold waiting
        exact congrArg Finset.card (filter_congr fun v _ => not_congr (he v))
      change (D.epsilon * D.degree ≤ (D.waiting K (A a) (D.restrictRun B x) : ℝ)) = _
      rw [hw]
      rfl
  rw [same]
  exact D.schedule.reads_induced D.active (D.restrictRun B) (D.restrict_open B)
    (fun x p hp => by simp [restrictRun, hp])
    (fun x y p hp => by simp [restrictRun, hp])
    R _ _ (D.local_checks L (D.activeMask mask) A U k read i)

variable [Fintype I] [Fintype J]

/-- At most d active conflicts at an active path, at most r direct
reads per requirement, at most q readers per path. -/
structure Counts (d r q : ℕ) : Prop where
  degree : ∀ p ∈ D.active, (D.schedule.adj p ∩ D.active).card ≤ d
  size : ∀ i, (D.activeInspection mask A U i).card ≤ r
  cap : ∀ p ∈ D.active, (readers univ (D.activeInspection mask A U) p).card ≤ q

theorem joint_avoidance {B : BitTable P R} (hB : D.process.recipe.calibrated B)
    (sub : D.Retained K) (rule : ∀ p ∈ D.active, D.schedule.Reads R (mask p) (K p))
    {d r q : ℕ} (counts : D.Counts mask A U d r q)
    (tail : ∀ i, B.source.law.prob (D.failure K A U k i) ≤
      localRisk (dependencyLimit d r q R)) :
    ∃ x : Run P R, 0 < B.source.law.mass x ∧
      (∀ i, (D.waiting K (A i) x : ℝ) < D.epsilon * D.degree) ∧
      ∀ j, D.schedule.openCount (U j) x < k j := by
  classical
  let S := D.schedule.induced D.active
  let T := D.activeInspection mask A U
  have cap (p : P) : (readers univ T p).card ≤ q := by
    by_cases hp : p ∈ D.active
    · exact counts.cap p hp
    · simp [readers, T, activeInspection, hp]
  have degree := S.dependency_bound (D.schedule.induced_degree D.active counts.degree)
    univ T (fun i _ => counts.size i) cap R
  let E (i : I ⊕ J) (x : Run P R) := D.failure K A U k i (D.restrictRun B x)
  obtain ⟨w, hw, hw', hlim⟩ := localRisk_bound (dependencyLimit d r q R)
  have bound (i : I ⊕ J) (_ : i ∈ univ) :
      B.source.law.prob (E i) ≤ w * (1 - w) ^ dependencyLimit d r q R :=
    (D.restrict_prob hB (D.failure K A U k i)).le.trans ((tail i).trans hlim)
  obtain ⟨x, hx, good⟩ := B.source.simultaneous univ (fun i => S.ball (2 * R) (T i))
    E (D.active_depends K mask A U k B sub rule) (dependencyLimit d r q R) hw hw' degree bound
  have ok (i : I ⊕ J) : ¬ D.failure K A U k i x := by
    have h := good i (mem_univ _)
    unfold E at h
    rwa [D.restrict_of_mass hB hx] at h
  exact ⟨x, hx, fun i => lt_of_not_ge (ok (.inl i)), fun j => lt_of_not_ge (ok (.inr j))⟩

end VacancyData

end

end TotalColoring.Selection
