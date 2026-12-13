import TotalColoring.Resample
import TotalColoring.SelectionLocalOutcome

/-!
# Resampling one record in the waiting score

Every covered real vertex has a unique retained path. A path's
contribution can therefore change by at most two divided by the degree.
To charge such a change, the path must be open in one copy and some
path inspected by its deletion rule must have a changed selection.
-/

namespace TotalColoring.Selection.VacancyData

open Finset
open scoped Classical
noncomputable section

variable {P V C : Type} [Fintype P] [DecidableEq P] [DecidableEq V]
  [DecidableEq C] [Fintype C] {R : ℕ} (W : VacancyData P V C R)
  (K : P → Run P R → Prop) (A : Finset V) (mask : P → Finset P)

def scoreWeight (q : P) :=
  if ∃ v ∈ A, q ∈ W.graph.incident v then 2 / W.degree else 0

def endWeight (q : P) :=
  (((A.filter fun v => v ∈ W.graph.ends q).card : ℝ) / W.degree)

theorem scoreWeight_bounds (q : P) :
    0 ≤ W.scoreWeight A q ∧ W.scoreWeight A q ≤ 2 / W.degree := by
  have pos := W.positive
  unfold scoreWeight
  split <;> constructor <;> first | exact le_rfl | positivity

theorem endWeight_bounds (q : P) :
    0 ≤ W.endWeight A q ∧ W.endWeight A q ≤ W.scoreWeight A q := by
  have pos := W.positive
  unfold endWeight scoreWeight
  refine ⟨by positivity, ?_⟩
  split
  · apply div_le_div_of_nonneg_right _ pos.le
    have sub : (A.filter fun v => v ∈ W.graph.ends q) ⊆ W.graph.ends q :=
      fun _ h => (mem_filter.mp h).2
    exact_mod_cast (card_le_card sub).trans (W.graph.pair q)
  · rename_i h
    have empty : (A.filter fun v => v ∈ W.graph.ends q) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨ha, he⟩ := mem_filter.mp hv
      exact h ⟨v, ha, mem_filter.mpr ⟨mem_univ _, he⟩⟩
    simp [empty]

private theorem covered_indicator (sub : W.Retained K) (x : Run P R) (v : V)
    (hv : v ∈ W.real) :
    (if W.covered K v x then (1 : ℝ) else 0) =
      ∑ q, if K q x ∧ v ∈ W.graph.ends q then (1 : ℝ) else 0 := by
  by_cases h : W.covered K v x
  · rw [ite_eq_left h]
    obtain ⟨p, hp, hk⟩ := h
    rw [sum_eq_single p]
    · exact (ite_eq_left ⟨hk, (mem_filter.mp hp).2⟩).symm
    · intro q _ hne
      apply ite_eq_right
      rintro ⟨hq, he⟩
      have ht : q ∈ W.process.tests.tested p :=
        (W.graph.mem_tested W.real).mpr ⟨v, (mem_filter.mp hp).2, hv, Or.inl he⟩
      exact W.process.tests.no_conflicts R R x p q hne.symm ht ⟨sub p x hk, sub q x hq⟩
    · simp
  · rw [ite_eq_right h]
    exact (sum_eq_zero fun q _ => ite_eq_right fun hq =>
      h ⟨q, mem_filter.mpr ⟨mem_univ _, hq.2⟩, hq.1⟩).symm

theorem score_paths (sub : W.Retained K) (real : A ⊆ W.real) (x : Run P R) :
    W.score K A x = ∑ q, if K q x then W.endWeight A q else 0 := by
  unfold score
  rw [sum_congr rfl (fun v hv => W.covered_indicator K sub x v (real hv)),
    sum_comm, sum_div_const]
  apply sum_congr rfl
  intro q _
  by_cases hk : K q x
  · simp only [hk, true_and, ite_true, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, endWeight]
  · simp [hk]

/-- The deletion rule consults only final selections in its mask. -/
def FinalRule : Prop :=
  ∀ q x y, (∀ t ∈ mask q, W.schedule.selected R x t ↔ W.schedule.selected R y t) →
    (K q x ↔ K q y)

theorem reads_of_final (rule : W.FinalRule K mask) (q : P) :
    W.schedule.Reads R (mask q) (K q) :=
  fun x y h => rule q x y (fun t ht => (h t ht).2.1 R le_rfl)

theorem changed_path (sub : W.Retained K) (rule : W.FinalRule K mask)
    (p : P) (z : Copies P (PathRecord R)) (q : P)
    (changed : ¬ (K q z.1 ↔ K q (Source.flipOn {p} z).1)) :
    W.schedule.either z q ∧
      ∃ t ∈ mask q, Link W.schedule.adj (W.schedule.either z) (2 * R) t p := by
  have hc : W.schedule.Covers (W.schedule.either z) z.1 (Source.flipOn {p} z).1 := by
    intro t ht
    rcases ht with h | h
    · exact .inl h
    · by_cases he : t = p
      · exact .inr (by simpa [Source.flipOn, he] using h)
      · exact .inl (by simpa [Source.flipOn, he] using h)
  constructor
  · apply hc q
    by_cases h : K q z.1
    · exact .inl (W.schedule.selected_open (sub q _ h))
    · have h' : K q (Source.flipOn {p} z).1 := by tauto
      exact .inr (W.schedule.selected_open (sub q _ h'))
  · by_contra miss
    apply changed
    apply rule
    intro t ht
    apply W.schedule.selected_local R _ _ _ hc t
    intro u hu
    have he : u ≠ p := fun e => miss ⟨t, ht, e ▸ hu⟩
    simp [Source.flipOn, he]

theorem score_change (sub : W.Retained K) (real : A ⊆ W.real)
    (rule : W.FinalRule K mask) (p : P) (z : Copies P (PathRecord R)) :
    |Source.change (W.score K A) p z| ≤ ∑ q,
      if W.schedule.either z q ∧
          ∃ t ∈ mask q, Link W.schedule.adj (W.schedule.either z) (2 * R) t p
        then W.scoreWeight A q else 0 := by
  rw [Source.change, W.score_paths K A sub real, W.score_paths K A sub real,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro q _
  by_cases same : K q z.1 ↔ K q (Source.flipOn {p} z).1
  · simp only [same, sub_self, abs_zero]
    split
    · exact (W.scoreWeight_bounds A q).1
    · exact le_rfl
  · have h := W.changed_path K mask sub rule p z q same
    have bound := W.endWeight_bounds A q
    rw [ite_eq_left h]
    by_cases h₁ : K q z.1
    · have h₂ : ¬K q (Source.flipOn {p} z).1 := by tauto
      simpa only [h₁, h₂, ite_true, ite_false, sub_zero, abs_of_nonneg bound.1] using bound.2
    · have h₂ : K q (Source.flipOn {p} z).1 := by tauto
      simpa only [h₁, h₂, ite_true, ite_false, zero_sub, abs_neg, abs_of_nonneg bound.1] using bound.2

end
end TotalColoring.Selection.VacancyData
