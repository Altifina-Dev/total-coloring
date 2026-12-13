import TotalColoring.OddBudget
import TotalColoring.OddSampleMoment
import TotalColoring.DivideLocal

/-! Uniform concentration on a family of O(d)-sized tests. A
coordinate occurs in at most twice the degree many tests, regardless
of the total number of vertices. -/

namespace TotalColoring.EvenHost

open Selection Finset
open scoped Classical
noncomputable section

def Sampling (d : ℕ) (C : ℝ) : Prop :=
  ∀ {I B : Type} [DecidableEq I] [Fintype B] [DecidableEq B] (D : Source B Bool)
    (all : Finset I) (U : I → Finset B) (a : I → B → Bool → ℝ),
    (∀ i ∈ all, ((U i).card : ℝ) ≤ C * d) →
    (∀ b, (all.filter fun i => b ∈ U i).card ≤ 2 * d) →
    (∀ i ∈ all, ∀ b ∈ U i, ∀ t, |a i b t| ≤ 1) →
    (∀ i ∈ all, ∀ b ∈ U i, (∑ t, D.atom b t * a i b t) = 0) →
    ∃ f : B → Bool, ∀ i ∈ all, |∑ b ∈ U i, a i b (f b)| ≤ error d

theorem sampling_threshold (C : ℝ) (hC : 1 ≤ C) :
    ∃ D : ℕ, ∀ d ≥ D, Sampling d C := by
  obtain ⟨N, ready⟩ := odd_budget C hC
  refine ⟨N, ?_⟩
  intro d hd I B _ _ _ D all U a size count small mean
  obtain ⟨r, w, c, nn, le, pos, low, charge, bound⟩ := ready d hd
  let E (i : I) (f : B → Bool) := error d < |∑ b ∈ U i, a i b (f b)|
  have loc (i) : Depends (U i) (E i) := by
    intro f g agree
    have eq : ∑ b ∈ U i, a i b (f b) = ∑ b ∈ U i, a i b (g b) :=
      sum_congr rfl fun b hb => by rw [agree _ hb]
    simp only [E, eq]
  have cost (b) : ∑ _i ∈ all.filter (fun i => b ∈ U i), w ≤ c := by
    rw [sum_const, nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ pos) charge
    exact_mod_cast count b
  have risk (i) (hi : i ∈ all) : D.law.prob (E i) ≤
      w * Real.exp (-(2 * ((U i).card * c))) :=
    (sample_tail D (U i) (a i) (small i hi) (mean i hi) r nn le (error d)).trans
      (bound _ (size i hi))
  obtain ⟨f, good⟩ := Divide.weighted_avoidance D all U E (fun _ => w) c
    (fun _ => ⟨pos, low⟩) loc cost risk
  exact ⟨f, fun i hi => le_of_not_gt (good i hi)⟩

end
end TotalColoring.EvenHost
