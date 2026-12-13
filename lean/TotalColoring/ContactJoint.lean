import TotalColoring.SelectionLocalOutcome
import TotalColoring.SelectionLocalScore

/-! Simultaneous local avoidance with an additional family of
history tests, using the same two radii and the same record law. -/

namespace TotalColoring.Selection.VacancyData

open Finset
open scoped Classical
noncomputable section

variable {P V C I J H : Type} [Fintype P] [DecidableEq P] [DecidableEq V]
    [DecidableEq C] [Fintype C] {R : ℕ} (W : VacancyData P V C R)
    {B : BitTable P R} (K : P → Run P R → Prop) (mask : P → Finset P)
    (A : I → Finset V) (U : J → Finset P) (k : J → ℕ)
    (Y : H → Finset P) (bad : H → Run P R → Prop)

def additional : I ⊕ J ⊕ H → Run P R → Prop :=
  Sum.elim (fun i => W.failure K A U k (.inl i))
    (Sum.elim (fun j => W.failure K A U k (.inr j)) bad)

theorem additional_depends (B : BitTable P R) (sub : W.Retained K)
    (rule : W.FinalRule K mask) (read : ∀ i, W.schedule.Reads R (Y i) (bad i))
    (i : I ⊕ J ⊕ H) :
    Depends ((W.schedule.induced W.active).ball (2 * R)
      (W.activeInspection mask A (Sum.elim U Y) i))
      (fun x => W.additional K A U k bad i (W.restrictRun B x)) := by
  rcases i with i | j | h
  · exact W.active_depends K mask A U k B sub (fun p _ => W.reads_of_final K mask rule p)
      (.inl i)
  · exact W.active_depends K mask A U k B sub (fun p _ => W.reads_of_final K mask rule p)
      (.inr j)
  · exact W.schedule.reads_induced W.active (W.restrictRun B) (W.restrict_open B)
      (fun x p hp => by simp [restrictRun, hp])
      (fun x y p hp => by simp [restrictRun, hp]) R _ _ (read h)

variable [Fintype I] [Fintype J] [Fintype H]

theorem simultaneous_with (hB : W.process.recipe.calibrated B) (sub : W.Retained K)
    (rule : W.FinalRule K mask) (read : ∀ i, W.schedule.Reads R (Y i) (bad i))
    {d r q : ℕ} (counts : W.Counts mask A (Sum.elim U Y) d r q)
    (sets : ∀ i, A i ⊆ W.real ∧ ((A i).card : ℝ) ≤ W.degree)
    (keep : ∀ i, ∀ v ∈ A i, 1 - W.epsilon / 3 ≤
      ∑ p ∈ W.graph.incident v, B.source.law.prob (K p))
    (moment : W.MomentBudget B K A (localRisk (dependencyLimit d r q R)))
    (load : W.OpenBudget U k (localRisk (dependencyLimit d r q R)))
    (tail : ∀ h, B.source.law.prob (bad h) ≤ localRisk (dependencyLimit d r q R)) :
    ∃ x, W.GoodRun B K A U k x ∧ ∀ h, ¬bad h x := by
  let L := W.schedule.induced W.active
  let T := W.activeInspection mask A (Sum.elim U Y)
  have cap (p : P) : (readers univ T p).card ≤ q := by
    by_cases hp : p ∈ W.active
    · exact counts.cap p hp
    · simp [readers, T, activeInspection, hp]
  have degree := L.dependency_bound (W.schedule.induced_degree W.active counts.degree)
    univ T (fun i _ => counts.size i) cap R
  let E (i : I ⊕ J ⊕ H) (x : Run P R) := W.additional K A U k bad i (W.restrictRun B x)
  obtain ⟨w, hw, hw', hlim⟩ := localRisk_bound (dependencyLimit d r q R)
  have bound (i : I ⊕ J ⊕ H) (_ : i ∈ univ) :
      B.source.law.prob (E i) ≤ w * (1 - w) ^ dependencyLimit d r q R := by
    refine (W.restrict_prob hB _).le.trans (le_trans ?_ hlim)
    rcases i with i | j | h
    · obtain ⟨l, t, ht, small, pay⟩ := moment i
      exact W.waiting_tail B K sub (A i) (sets i).1 (sets i).2 (keep i) l ht small pay
    · obtain ⟨t, m, ht, upper, risk⟩ := load j
      exact (W.open_tail hB (U j) ht upper (k j)).trans risk
    · exact tail h
  obtain ⟨x, hx, good⟩ := B.source.simultaneous univ (fun i => L.ball (2 * R) (T i))
    E (W.additional_depends K mask A U k Y bad B sub rule read)
    (dependencyLimit d r q R) hw hw' degree bound
  have ok (i) : ¬W.additional K A U k bad i x := by
    have h := good i (mem_univ _)
    unfold E at h
    rwa [W.restrict_of_mass hB hx] at h
  refine ⟨x, ⟨hx, ?_, ?_, fun i => lt_of_not_ge (ok (.inl i)),
    fun j => lt_of_not_ge (ok (.inr (.inl j)))⟩, fun h => ok (.inr (.inr h))⟩
  · intro p hp
    have h := W.schedule.selected_open (sub p x hp)
    exact ⟨W.restrict_open B x p (by rw [W.restrict_of_mass hB hx]; exact h), h⟩
  · intro p q hne ht h
    exact W.process.tests.no_conflicts R R x p q hne ht ⟨sub p x h.1, sub q x h.2⟩

end
end TotalColoring.Selection.VacancyData
