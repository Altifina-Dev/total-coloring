import TotalColoring.ContactForce
import TotalColoring.ContactDeletion

/-! The contact deletion loss for the calibrated product law. The
conditional tail is needed only for a successful trial on the path
being charged. Each endpoint can be charged total contact weight one. -/

namespace TotalColoring.Selection.ContactData

open Finset
open scoped Classical
noncomputable section

variable {P V C S Ω : Type} [Fintype P] [DecidableEq C] [Fintype S]
    (D : ContactData P V C S)

theorem deletion_loss (K : P → Ω → Prop) (μ : Law Ω) (p : P)
    (row : ∀ v ∈ D.ends p, ∑ s, D.weight s v ≤ 1) {r : ℝ} (nn : 0 ≤ r)
    (tail : ∀ v ∈ D.ends p, ∀ s, D.medium s v →
      μ.prob (fun x => D.ν / 2 < D.load K (D.col p) s (D.weight s v) x) ≤ r * D.weight s v) :
    μ.prob (fun x => K p x ∧ ¬ D.keep K p x) ≤ 2 * r := by
  let high (v : V) (x : Ω) :=
    ∃ s, D.medium s v ∧ D.ν / 2 < D.load K (D.col p) s (D.weight s v) x
  have one (v : V) (hv : v ∈ D.ends p) : μ.prob (high v) ≤ r := by
    let bad (s : S) (x : Ω) :=
      D.medium s v ∧ D.ν / 2 < D.load K (D.col p) s (D.weight s v) x
    have cover : μ.prob (high v) ≤ ∑ s, μ.prob (bad s) := by
      apply μ.finite_cover
      rintro x ⟨s, hs⟩
      exact ⟨s, mem_univ _, hs⟩
    refine cover.trans (le_trans (b := ∑ s, r * D.weight s v) ?_ ?_)
    · refine sum_le_sum fun s _ => ?_
      by_cases hm : D.medium s v
      · exact (μ.prob_mono (fun _ hx => hx.2)).trans (tail v hv s hm)
      · have zero : μ.prob (bad s) = 0 := by simp [Law.prob, bad, hm]
        rw [zero]
        exact mul_nonneg nn (D.nonneg s v)
    · rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (row v hv) nn).trans_eq (mul_one r)
  have size : ((D.ends p).card : ℝ) ≤ 2 := by exact_mod_cast D.pair p
  refine (μ.finite_cover _ (D.ends p) high
    (fun x h => D.lost K p x h.1 h.2)).trans ((sum_le_sum one).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right size nn

variable {Z : Type} [DecidableEq P] [DecidableEq Z] [Fintype C] {R : ℕ}
    (W : VacancyData P Z C R) {B : BitTable P R} (K : P → Run P R → Prop)

/-- The single-trial inequality before summing over contacts. -/
def ForcedTail (B : BitTable P R) (p : P) :=
  ∀ i, ∀ v ∈ D.ends p, ∀ s, D.medium s v →
    (B.force p i).source.law.prob
      (fun x => D.ν / 2 < D.load K (D.col p) s (D.weight s v) x) ≤
        W.epsilon * D.weight s v / (100 * W.budgetConstant)

theorem calibrated_loss (hB : W.process.recipe.calibrated B) (sub : W.Retained K)
    (p : P) (row : ∀ v ∈ D.ends p, ∑ s, D.weight s v ≤ 1)
    (tails : D.ForcedTail W K B p) :
    B.source.law.prob (fun x => K p x ∧ ¬ D.keep K p x) ≤
      W.epsilon / (50 * W.degree) * W.weight p := by
  have eps := W.epsilon_pos
  have gam := W.gamma_pos
  have pos : 0 < W.budgetConstant := by unfold VacancyData.budgetConstant lambdaBeta; positivity
  let r := W.epsilon / (100 * W.budgetConstant)
  have nn : 0 ≤ r := by unfold r; positivity
  refine (B.loss_of_forcing p _ (b := 2 * r)
    (fun x hx => W.schedule.selected_open (sub p x hx.1)) ?_).trans ?_
  · intro i
    refine D.deletion_loss K _ p row nn ?_
    intro v hv s hm
    exact (tails i v hv s hm).trans_eq (by unfold r; ring)
  · refine (mul_le_mul_of_nonneg_right (W.trial_bounds hB (n := R) le_rfl p).2
      (by positivity : 0 ≤ 2 * r)).trans_eq ?_
    have hd := W.positive
    unfold r
    field_simp
    ring

theorem calibrated_set (hB : W.process.recipe.calibrated B) (sub : W.Retained K)
    (U : Finset P) (mass : ∑ p ∈ U, W.weight p ≤ W.degree)
    (rows : ∀ p ∈ U, ∀ v ∈ D.ends p, ∑ s, D.weight s v ≤ 1)
    (tails : ∀ p ∈ U, D.ForcedTail W K B p) :
    ∑ p ∈ U, B.source.law.prob (fun x => K p x ∧ ¬ D.keep K p x) ≤ W.epsilon / 50 := by
  refine (sum_le_sum (fun p hp => D.calibrated_loss W K hB sub p
    (rows p hp) (tails p hp))).trans ?_
  have hd := W.positive
  have he := W.epsilon_pos
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left mass (by positivity :
    0 ≤ W.epsilon / (50 * W.degree))).trans_eq ?_
  field_simp

end
end TotalColoring.Selection.ContactData
