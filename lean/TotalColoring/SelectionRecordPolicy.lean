import TotalColoring.SelectionRecordBuild
import TotalColoring.SelectionRecordBounds
import TotalColoring.SelectionRecordPast

/-!
# Calibrated tables for the path process

The trial rate uses the two separate endpoint vacancy probabilities
before the round. The thinning coin uses the unconditional probability
of surviving the round. Clipping trial rates to the unit interval keeps
the construction total. The lower bounds on earlier vacancies imply
that this clipping is inactive throughout the prefix under study.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P V C : Type*} {R n : ℕ}

def clipRate (a : ℝ) : ℝ := max 0 (min 1 a)

theorem clip_unit (a : ℝ) : 0 ≤ clipRate a ∧ clipRate a ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clip_eq {a : ℝ} (h : 0 ≤ a ∧ a ≤ 1) : clipRate a = a := by
  rw [clipRate, min_eq_right h.2, max_eq_right h.1]

def thinningRate (target survival : ℝ) : ℝ :=
  if 0 < survival then clipRate (target / survival) else 1

theorem thinning_unit (target s : ℝ) : 0 ≤ thinningRate target s ∧ thinningRate target s ≤ 1 := by
  unfold thinningRate
  split
  · exact clip_unit _
  · exact ⟨zero_le_one, le_rfl⟩

theorem thinning_min {target s : ℝ} (ht : 0 ≤ target) :
    s * thinningRate target s = min s target := by
  unfold thinningRate
  split
  · rename_i hs
    have h₀ : 0 ≤ min 1 (target / s) := le_min zero_le_one (div_nonneg ht hs.le)
    rw [clipRate, max_eq_right h₀]
    rcases le_total s target with h | h
    · rw [min_eq_left h, min_eq_left ((le_div_iff₀ hs).mpr (by simpa using h)), mul_one]
    · rw [min_eq_right h, min_eq_right ((div_le_iff₀ hs).mpr (by simpa using h))]
      field_simp
  · rename_i hs
    rw [mul_one, min_eq_left ((le_of_not_gt hs).trans ht)]

/-- A tested family is the union of the two endpoint families.
The family of a private leaf is empty. -/
structure Policy (P : Type*) (R : ℕ) where
  tests : Tests P
  left : P → Finset P
  right : P → Finset P
  split_test : ∀ p q, q ∈ tests.tested p ↔ q ∈ left p ∨ q ∈ right p
  degree : ℝ
  sigma : Fin R → ℝ
  weight : P → ℝ

namespace Policy

variable [Fintype P] [DecidableEq P] (D : Policy P R)

def vacancy (B : BitTable P R) (U : Finset P) (i : Fin R) : ℝ :=
  B.source.law.prob ((D.tests.schedule R R).vacant i.val U)

def survival (B : BitTable P R) (p : P) (i : Fin R) : ℝ :=
  B.source.law.prob (fun x => D.tests.survived R i.val x p)

def target (p : P) (i : Fin R) := D.sigma i * D.weight p / D.degree

def recipe : Recipe P R where
  trial B p i := clipRate (trialRate D.degree (D.sigma i) (D.weight p)
    (D.vacancy B (D.left p) i) (D.vacancy B (D.right p) i))
  coin B p i := thinningRate (D.target p i) (D.survival B p i)
  trial_unit _ _ _ := clip_unit _
  coin_unit _ _ _ := thinning_unit _ _
  trial_dep B C p i h := by
    unfold vacancy
    rw [B.agree_prob C h (D.tests.vacant_past i.val (D.left p)),
      B.agree_prob C h (D.tests.vacant_past i.val (D.right p))]
  coin_dep B C p i h := by
    unfold survival
    rw [B.agree_prob C h (D.tests.survived_past i.val p)]

theorem exists_calibrated : ∃ B, D.recipe.calibrated B := D.recipe.exists_table

theorem attempt_eq (B : BitTable P R) (p : P) (i : Fin R) :
    let S := D.tests.schedule R R
    B.source.law.prob (fun x => S.attempt (S.selected i.val) i.val x p) =
      B.source.law.prob (fun x => S.vacant i.val (D.left p) x ∧ S.vacant i.val (D.right p) x) *
        B.rate p i := by
  have he : D.tests.tested p = D.left p ∪ D.right p := by
    ext q
    exact (D.split_test p q).trans mem_union.symm
  have hu : (D.tests.schedule R R).vacant i.val (D.tests.tested p) =
      (fun x => (D.tests.schedule R R).vacant i.val (D.left p) x ∧
        (D.tests.schedule R R).vacant i.val (D.right p) x) := by
    rw [he]
    funext x
    exact propext (Incidence.vacant_union _ _ _ _ _)
  have h := D.tests.attempt_prob B i p
  dsimp only at h
  rw [hu] at h
  exact h

theorem selection_min {B : BitTable P R} (hB : D.recipe.calibrated B)
    (p : P) (i : Fin R) (ht : 0 ≤ D.target p i) :
    B.source.law.prob (fun x => D.tests.accepted R i.val x p) =
      min (D.survival B p i) (D.target p i) := by
  rw [D.tests.accepted_prob B i p, (hB p i).2]
  exact thinning_min ht

/-- Prefix data can now be supplied by the actual previous vacancy
probabilities. The input from the induction is only their lower bounds. -/
def prefixData {B : BitTable P R} (hB : D.recipe.calibrated B)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (hΔ : lambdaBeta ε γ ≤ D.degree)
    (hσ : ∀ i ∈ earlier R n, 0 ≤ D.sigma i ∧ D.sigma i ≤ 1)
    (hsum : ∑ i ∈ earlier R n, D.sigma i ≤ 2)
    (hf : ∀ p, 0 ≤ D.weight p ∧ D.weight p ≤ 1)
    (hl : ∀ p i, i ∈ earlier R n → ε * γ / 32 ≤ D.vacancy B (D.left p) i)
    (hr : ∀ p i, i ∈ earlier R n → ε * γ / 32 ≤ D.vacancy B (D.right p) i) :
    B.Prefix n D.degree ε γ D.sigma D.weight where
  left p i := D.vacancy B (D.left p) i
  right p i := D.vacancy B (D.right p) i
  inc i hi := (hσ i hi).1
  total := hsum
  nonneg p := (hf p).1
  lower_left := hl
  lower_right := hr
  rates p i hi := by
    rw [(hB p i).1]
    exact clip_eq (trialRate_unit hε hγ hΔ (hσ i hi).1 (hσ i hi).2
      (hf p).1 (hf p).2 (hl p i hi) (hr p i hi))

end Policy

end

end TotalColoring.Selection
