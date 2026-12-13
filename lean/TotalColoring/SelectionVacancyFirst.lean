import TotalColoring.SelectionVacancyMean

/-!
# First round inside the law on all records

The raw trial bits at index zero are all available. Their survival and
selection events are therefore exactly those of the one-round model.
This verification transfers the first-round saving without any extra
independence assumption on the process.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] {R : ℕ}

namespace BitTable

variable (B : BitTable P R)

/-- For any one time index, prescribe both successes at each path in U
and trial failure at each path in V. -/
theorem cylinder (i : Fin R) (U V : Finset P) (hd : Disjoint U V) :
    B.source.law.prob (fun x =>
      (∀ p ∈ U, (x p).1 i = true ∧ (x p).2 i = true) ∧ (∀ p ∈ V, ¬ (x p).1 i = true)) =
      (∏ p ∈ U, B.rate p i * B.keep p i) * ∏ p ∈ V, (1 - B.rate p i) := by
  let F (p : P) (a : PathRecord R) : Prop :=
    (p ∈ U → a.1 i = true ∧ a.2 i = true) ∧ (p ∈ V → ¬ a.1 i = true)
  have he : (fun x : Run P R =>
      (∀ p ∈ U, (x p).1 i = true ∧ (x p).2 i = true) ∧ (∀ p ∈ V, ¬ (x p).1 i = true)) =
      (fun x => ∀ p, F p (x p)) := by
    funext x
    exact propext ⟨fun h p => ⟨h.1 p, h.2 p⟩, fun h => ⟨fun p => (h p).1, fun p => (h p).2⟩⟩
  rw [he, records_independent]
  calc
    _ = ∏ p, (if p ∈ U then B.rate p i * B.keep p i else 1) *
        (if p ∈ V then 1 - B.rate p i else 1) := by
      apply prod_congr rfl
      intro p _
      by_cases hu : p ∈ U
      · have hv := disjoint_left.mp hd hu
        have hF : F p = (fun a => pattern {i} ∅ a.1 ∧ pattern {i} ∅ a.2) := by
          funext a
          simp [pattern, F, hu, hv]
        rw [hF, B.record_pattern p {i} ∅ {i} ∅ (by simp) (by simp)]
        simp [hu, hv]
      · by_cases hv : p ∈ V
        · have hF : F p = (fun a => pattern ∅ {i} a.1 ∧ pattern ∅ ∅ a.2) := by
            funext a
            simp [pattern, F, hu, hv]
          rw [hF, B.record_pattern p ∅ {i} ∅ ∅ (by simp) (by simp)]
          simp [hu, hv]
        · have hF : F p = (fun _ => True) := by funext a; simp [F, hu, hv]
          rw [hF, Law.prob_true]
          simp [hu, hv]
    _ = _ := by rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter]

end BitTable

namespace Tests

variable (T : Tests P) (B : BitTable P R) (i : Fin R) (U : Finset P)

/-- Single-round view of the bits at a specified round with no earlier
selections. It agrees with the full process when i is zero. -/
def view : Round (Run P R) P where
  law := B.source.law
  trial p x := (x p).1 i = true
  coin p x := (x p).2 i = true
  conflicts p := (T.tested p).erase p
  noSelf _ := notMem_erase _ _
  watched := U

theorem view_rate (p : P) : (T.view B i U).rate p = B.rate p i :=
  (B.one_record p (fun a => a.1 i = true)).trans (B.record_trial p i)

theorem view_event (p q : P) (hpq : p ≠ q) :
    let L := T.view B i U
    L.law.prob (L.event p q) = (B.rate p i * B.rate q i) * (B.keep p i * B.keep q i) *
      ∏ z ∈ L.blockers p q, (1 - B.rate z i) := by
  let L := T.view B i U
  have hd : Disjoint ({p, q} : Finset P) (L.blockers p q) :=
    disjoint_left.mpr fun _ hp h => (mem_sdiff.mp h).2 hp
  have he : L.event p q = (fun x : Run P R =>
      (∀ z ∈ ({p, q} : Finset P), (x z).1 i = true ∧ (x z).2 i = true) ∧
      (∀ z ∈ L.blockers p q, ¬ (x z).1 i = true)) := by
    funext x
    simp [L, Round.event, view, and_assoc, and_left_comm]
  change B.source.law.prob (L.event p q) = _
  rw [he, B.cylinder i _ _ hd, prod_insert (by simpa using hpq), prod_singleton]
  ring

omit [Fintype P] in
theorem initial_attempt (hi : i.val = 0) (p : P) (x : Run P R) :
    let S := T.schedule R R
    S.attempt (S.selected i.val) i.val x p ↔ (x p).1 i = true := by
  have ha : (T.schedule R R).available i.val p ((T.schedule R R).selected i.val x) := by
    intro q _ h
    rw [hi, Schedule.selected] at h
    exact h
  exact (and_iff_left ha).trans (T.trial_at i p x)

theorem initial_survival (hi : i.val = 0) (p : P) :
    (T.view B i U).survives p = (fun x => T.survived R i.val x p) := by
  funext x
  apply propext
  exact and_congr (T.initial_attempt i hi p x).symm (forall_congr' fun q =>
    forall_congr' fun _ => not_congr (T.initial_attempt i hi q x).symm)

theorem view_picked (hi : i.val = 0) {n : ℕ} (hn : 0 < n) (x : Run P R) :
    (T.view B i U).picked x ⊆ (T.schedule R R).chosen n U x := by
  classical
  intro p hp
  obtain ⟨hu, hs, hc⟩ := mem_filter.mp hp
  rw [T.initial_survival B i U hi p] at hs
  have ha : T.accepted R i.val x p := ⟨hs, (T.coin_at i p x).mpr hc⟩
  exact mem_filter.mpr ⟨hu, T.selected_mono R x p (by omega : i.val + 1 ≤ n)
    ((T.selected_succ R i.val x p).mpr (Or.inr ha))⟩

end Tests

namespace Policy

variable (D : Policy P R) {B : BitTable P R} (hB : D.recipe.calibrated B)
  {i : Fin R} (hi : i.val = 0) (hσ : D.sigma i = 1 / 1000)
  (hΔ : 5 ≤ D.degree) (hf : ∀ p, 0 ≤ D.weight p ∧ D.weight p ≤ 1)

include hi in
theorem initial_vacancy (B : BitTable P R) (U : Finset P) : D.vacancy B U i = 1 := by
  have he : (D.tests.schedule R R).vacant i.val U = (fun _ => True) := by
    funext x
    simp [hi, Schedule.vacant, Schedule.selected]
  rw [vacancy, he, Law.prob_true]

include hB hi hσ hΔ hf in
theorem initial_rate (p : P) : B.rate p i = D.weight p / (500 * D.degree) := by
  have hd : 0 < 500 * D.degree := by linarith
  rw [(hB p i).1]
  change clipRate (trialRate _ _ _ (D.vacancy B (D.left p) i) (D.vacancy B (D.right p) i)) = _
  rw [D.initial_vacancy hi, D.initial_vacancy hi, hσ]
  have h : trialRate D.degree (1 / 1000) (D.weight p) 1 1 = D.weight p / (500 * D.degree) := by
    unfold trialRate
    ring
  rw [h]
  exact clip_eq ⟨div_nonneg (hf p).1 hd.le,
    (div_le_iff₀ hd).mpr (by linarith only [hΔ, (hf p).2])⟩

include hB hi hσ hΔ hf in
theorem initial_thinning (U : Finset P) (p : P) :
    (D.tests.view B i U).thinning p = B.keep p i := by
  have ht : D.target p i = B.rate p i / 2 := by
    rw [target, hσ, D.initial_rate hB hi hσ hΔ hf]
    ring
  unfold Round.thinning
  rw [D.tests.initial_survival B i U hi p, D.tests.view_rate B i U p, (hB p i).2]
  change (if 0 < D.survival B p i then min 1 (B.rate p i / 2 / D.survival B p i) else 1) =
    thinningRate (D.target p i) (D.survival B p i)
  rw [ht, thinningRate]
  split
  · rename_i h
    exact (max_eq_right (le_min zero_le_one
      (div_nonneg (div_nonneg (B.hrate p i).1 (by norm_num)) h.le))).symm
  · rfl

include hB hi hσ hΔ hf in
theorem initial_independent (U : Finset P) :
    (D.tests.view B i U).Independent := by
  intro p q hpq
  have h := D.tests.view_event B i U p q hpq
  dsimp only at h
  simp only [Tests.view_rate, D.initial_thinning hB hi hσ hΔ hf]
  exact h

end Policy

end

end TotalColoring.Selection
