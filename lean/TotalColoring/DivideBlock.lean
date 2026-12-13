import TotalColoring.SelectionLocalSource
import TotalColoring.SelectionProbabilityRate

/-! On a fixed block of weights, group the centered summands by
their controlling signs. Two slots of weight at most a contribute
at most a in absolute value to each coefficient. -/

namespace TotalColoring.Divide

open Finset Selection
open scoped Classical
noncomputable section

variable {X B : Type} [Fintype X] [DecidableEq X] [DecidableEq B]
    (v : X → B) (label : X → Bool ≃ Bool) (w : X → ℝ)

def delta (s : Finset X) (f : B → Bool) : ℝ :=
  (∑ x ∈ s, if label x (f (v x)) then w x else 0) - (∑ x ∈ s, w x) / 2

def offset (x : X) (b : Bool) : ℝ := (if label x b then w x else 0) - w x / 2

def coeff (s : Finset X) (a : ℝ) (b : B) :=
  (∑ x ∈ s.filter fun x => v x = b, offset label w x true) / a

omit [Fintype X] [DecidableEq X] [DecidableEq B] in
theorem offset_false (x : X) : offset label w x false = -offset label w x true := by
  have ne := (label x).injective.ne (by decide : false ≠ true)
  unfold offset
  cases h : label x false <;> cases k : label x true <;> simp [h, k] at ne <;> simp <;> ring

omit [Fintype X] [DecidableEq X] in
theorem grouped (s : Finset X) (a : ℝ) (f : B → Bool) :
    delta v label w s f / a =
      ∑ b ∈ s.image v, if f b then coeff v label w s a b else -coeff v label w s a b := by
  have eq (b : B) :
      (if f b then coeff v label w s a b else -coeff v label w s a b) =
        (∑ x ∈ s.filter (fun x => v x = b), offset label w x (f (v x))) / a := by
    unfold coeff
    rw [show (∑ x ∈ s.filter (fun x => v x = b), offset label w x (f (v x))) =
        ∑ x ∈ s.filter (fun x => v x = b), offset label w x (f b) from
      sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]]
    cases e : f b
    · simp [offset_false, sum_neg_distrib, neg_div]
    · simp
  simp_rw [eq]
  rw [← sum_div_const]
  have maps : ∀ x ∈ s, v x ∈ s.image v := fun _ h => mem_image_of_mem v h
  rw [sum_fiberwise_of_maps_to maps]
  simp only [offset, sum_sub_distrib, ← sum_div_const, delta]

omit [DecidableEq X] in
theorem coeff_le (s : Finset X) {a : ℝ} (ha : 0 < a)
    (bound : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ a)
    (two : ∀ b, (univ.filter fun x => v x = b).card ≤ 2) (b : B) :
    |coeff v label w s a b| ≤ 1 := by
  let U := s.filter fun x => v x = b
  have count : (U.card : ℝ) ≤ 2 := by
    exact_mod_cast (card_le_card (filter_subset_filter _ (subset_univ s))).trans (two b)
  rw [coeff, abs_div, abs_of_pos ha, div_le_iff₀ ha, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ U, a / 2 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨nn, up⟩ := bound x (mem_filter.mp hx).1
      unfold offset
      rw [abs_le]
      split <;> constructor <;> linarith
    _ ≤ a := by
      rw [sum_const, nsmul_eq_mul]
      nlinarith

end
end TotalColoring.Divide
