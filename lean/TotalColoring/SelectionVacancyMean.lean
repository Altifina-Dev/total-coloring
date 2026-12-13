import TotalColoring.SelectionRecordCovariance

/-!
# First moments in the calibrated selection process

The coin law bounds each single-round selection probability by its
target. Sum first over rounds and then over paths ending at each
vertex. A selected path with both ends in the tested neighbourhood is
counted twice. These estimates hold before any vacancy lower bound.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P A J : Type*} {R n : ℕ}

def timeSum (σ : Fin R → ℝ) (n : ℕ) := ∑ i ∈ earlier R n, σ i

theorem time_bounds {σ : Fin R → ℝ} (hσ : ∀ i, 0 ≤ σ i) (n : ℕ) :
    0 ≤ timeSum σ n ∧ timeSum σ n ≤ ∑ i, σ i :=
  ⟨sum_nonneg fun i _ => hσ i, sum_le_univ_sum_of_nonneg hσ⟩

namespace Tests

variable [DecidableEq P] (T : Tests P)

/-- Every selected path has an acceptance in one of the earlier rounds. -/
theorem selected_iff (hn : n ≤ R) (p : P) (x : Run P R) :
    (T.schedule R R).selected n x p ↔
      ∃ i ∈ earlier R n, T.accepted R i.val x p := by
  constructor
  · intro h
    induction n with
    | zero => exact False.elim h
    | succ k ih =>
      rcases (T.selected_succ R k x p).mp h with hprev | hnow
      · obtain ⟨j, hj, hj'⟩ := ih (by omega) hprev
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_of_lt (mem_filter.mp hj).2⟩, hj'⟩
      · exact ⟨⟨k, hn⟩, mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_self k⟩, hnow⟩
  · rintro ⟨i, hi, h⟩
    exact T.selected_mono R x p (Nat.succ_le_of_lt (mem_filter.mp hi).2)
      ((T.selected_succ R i.val x p).mpr (Or.inr h))

theorem selected_prob_le (μ : Law (Run P R)) (hn : n ≤ R) (p : P) :
    μ.prob (fun x => (T.schedule R R).selected n x p) ≤
      ∑ i ∈ earlier R n, μ.prob (fun x => T.accepted R i.val x p) :=
  μ.finite_cover _ _ _ (fun x => (T.selected_iff hn p x).mp)

/-- For any path touching a real vertex the acceptances are disjoint. -/
theorem selected_prob_eq (μ : Law (Run P R)) (hn : n ≤ R) (p : P)
    (hself : p ∈ T.tested p) :
    μ.prob (fun x => (T.schedule R R).selected n x p) =
      ∑ i ∈ earlier R n, μ.prob (fun x => T.accepted R i.val x p) := by
  refine le_antisymm (T.selected_prob_le μ hn p) (μ.pack _ _ _ ?_ ?_)
  · intro i hi x ha
    exact (T.selected_iff hn p x).mpr ⟨i, hi, ha⟩
  · intro i _ j _ x hi hj
    exact Fin.ext (T.accepted_once R x p hself hi hj)

end Tests

namespace Schedule

variable (S : Schedule P A)

open scoped Classical in
def chosen (n : ℕ) (U : Finset P) (x : P → A) := U.filter (S.selected n x)

def endCount (n : ℕ) (s : Finset J) (row : J → Finset P) (x : P → A) : ℕ :=
  ∑ j ∈ s, (S.chosen n (row j) x).card

theorem endCount_zero (n : ℕ) (s : Finset J) (row : J → Finset P) (U : Finset P)
    (h : ∀ p, p ∈ U ↔ ∃ j ∈ s, p ∈ row j) :
    (fun x => S.endCount n s row x = 0) = S.vacant n U := by
  classical
  funext x
  apply propext
  unfold endCount
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro hc p hp hs
    obtain ⟨j, hj, hpj⟩ := (h p).mp hp
    have hm : p ∈ S.chosen n (row j) x := mem_filter.mpr ⟨hpj, hs⟩
    rw [card_eq_zero.mp (hc j hj)] at hm
    exact notMem_empty _ hm
  · intro hv j hj
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpj, hs⟩ := mem_filter.mp hp
    exact hv p ((h p).mpr ⟨j, hj, hpj⟩) hs

theorem endCount_ge [DecidableEq P] (n : ℕ) (s : Finset J) (row : J → Finset P)
    (U : Finset P) (h : ∀ p ∈ U, ∃ j ∈ s, p ∈ row j) (x : P → A) :
    (S.chosen n U x).card ≤ S.endCount n s row x := by
  classical
  let F (j : J) := S.chosen n (row j) x
  have sub : S.chosen n U x ⊆ s.biUnion F := by
    intro p hp
    obtain ⟨hp', hs⟩ := mem_filter.mp hp
    obtain ⟨j, hj, hpj⟩ := h p hp'
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hpj, hs⟩⟩
  exact (card_le_card sub).trans card_biUnion_le

theorem endCount_mean (μ : Law (P → A)) (s : Finset J) (row : J → Finset P)
    (f : P → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hrow : ∀ j ∈ s, ∑ p ∈ row j, f p ≤ 1)
    (hsel : ∀ p, μ.prob (fun x => S.selected n x p) ≤ u * f p) :
    μ.mean (S.endCount n s row) ≤ s.card * u := by
  classical
  refine μ.expected_ends _ s row (fun p x => S.selected n x p) f hu ?_ hrow hsel
  intro x _
  unfold endCount chosen
  push_cast
  apply sum_le_sum
  intro j _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

end Schedule

namespace Policy

variable [Fintype P] [DecidableEq P] (D : Policy P R) {B : BitTable P R}

/-- The target cap does not require the trial probabilities to be
unclipped or the endpoint vacancies to be independent. -/
theorem selected_bound (hB : D.recipe.calibrated B) (hn : n ≤ R)
    (hσ : ∀ i, 0 ≤ D.sigma i) (hf : ∀ p, 0 ≤ D.weight p) (hΔ : 0 < D.degree) (p : P) :
    B.source.law.prob (fun x => (D.tests.schedule R R).selected n x p) ≤
      timeSum D.sigma n / D.degree * D.weight p := by
  refine le_trans (D.tests.selected_prob_le B.source.law hn p) ?_
  calc
    _ ≤ ∑ i ∈ earlier R n, D.target p i := by
      apply sum_le_sum
      intro i _
      have ht : 0 ≤ D.target p i := div_nonneg (mul_nonneg (hσ i) (hf p)) hΔ.le
      rw [D.selection_min hB p i ht]
      exact min_le_right _ _
    _ = _ := by
      unfold timeSum target
      simp only [div_eq_mul_inv, ← sum_mul]
      ring

theorem mean_bound (hB : D.recipe.calibrated B) (hn : n ≤ R)
    (hσ : ∀ i, 0 ≤ D.sigma i) (hf : ∀ p, 0 ≤ D.weight p) (hΔ : 0 < D.degree)
    (s : Finset J) (row : J → Finset P) (hrow : ∀ j ∈ s, ∑ p ∈ row j, D.weight p ≤ 1) :
    B.source.law.mean ((D.tests.schedule R R).endCount n s row) ≤
      s.card * (timeSum D.sigma n / D.degree) :=
  Schedule.endCount_mean _ _ _ _ _ (div_nonneg (time_bounds hσ n).1 hΔ.le) hrow
    (D.selected_bound hB hn hσ hf hΔ)

end Policy

end

end TotalColoring.Selection
