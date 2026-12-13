import TotalColoring.DivideEvent
import TotalColoring.DivideCharge
import TotalColoring.DivideRisk
import TotalColoring.DivideTail
import TotalColoring.DivideSum

/-! Division lemma of Section 3, with g = s^4 and g/2 = r^4.
One assignment works in both halves for every test simultaneously.
The family and its smallest positive weight are unrestricted. -/

namespace TotalColoring.Divide

open Finset Selection
open scoped Classical
noncomputable section

variable {X I B : Type} [Fintype X] [Fintype B] [DecidableEq B]
    (v : X → B) (label : X → Bool ≃ Bool) {s r : ℝ}

theorem block_risk (w : X → ℝ) (hs : 85 ≤ s)
    (two : ∀ b, (univ.filter fun x => v x = b).card ≤ 2) (j : ℕ) :
    (fair B).law.prob (bad v label w s j) ≤
      Real.exp (-(s ^ 2) * (j + 1) / 4) *
        Real.exp (-(2 * (((block w j).image v).card * (1 / (20 * s ^ 2))))) := by
  let a := (1 / 2 : ℝ) ^ j
  let U := (block w j).image v
  have ha : 0 < a := by unfold a; positivity
  have count : (U.card : ℝ) ≤ (block w j).card := Nat.cast_le.mpr card_image_le
  have size (x) (hx : x ∈ block w j) : 0 ≤ w x ∧ w x ≤ a :=
    ⟨le_of_lt (lt_trans (by positivity) (mem_block.mp hx).1), (mem_block.mp hx).2⟩
  have tail := fair_tail U (coeff v label w (block w j) a) j hs count
    (fun b _ => coeff_le v label w _ ha size two b)
  refine le_trans ?_ (tail.trans (fits j hs (by positivity) count))
  exact (fair B).law.prob_mono (fun f h => (bad_eq v label w s j f).mp h)

variable [Fintype I]

theorem divide (w : I → X → ℝ) (hs : 85 ≤ s)
    (two : ∀ b, (univ.filter fun x => v x = b).card ≤ 2)
    (hw : ∀ i x, 0 ≤ w i x ∧ w i x ≤ 1) (total : ∀ i, ∑ x, w i x ≤ s ^ 4 + 85 * s ^ 3)
    (inc : ∀ x j, ((univ.filter fun i => x ∈ block (w i) j).card : ℝ) ≤
      100 * s ^ 4 * (2 : ℝ) ^ (4 * j))
    (hr : 0 ≤ r) (split : 2 * r ^ 4 = s ^ 4) :
    ∃ f : B → Bool, ∀ i b,
      (∑ x, if label x (f (v x)) = b then w i x else 0) ≤ r ^ 4 + 85 * r ^ 3 := by
  obtain ⟨n, empty⟩ := block_cutoff w
  let U (p : I × ℕ) := (block (w p.1) p.2).image v
  let E (p : I × ℕ) := bad v label (w p.1) s p.2
  let q (p : I × ℕ) := Real.exp (-(s ^ 2) * (p.2 + 1) / 4)
  obtain ⟨f, good⟩ := weighted_avoidance (fair B) (univ ×ˢ range n) U E q
    (1 / (20 * s ^ 2)) (fun p => ⟨(Real.exp_pos _).le, weight_half hs p.2⟩)
    (fun p => depends v label _ _ _) (sign_charge w v hs two inc n)
    (fun p _ => block_risk v label (w p.1) hs two p.2)
  refine ⟨f, ?_⟩
  intro i b
  refine halves (w i) (fun x => label x (f (v x))) hs (hw i) (total i) hr split ?_ b
  intro j
  apply le_of_not_gt
  by_cases hj : j < n
  · exact good (i, j) (mem_product.mpr ⟨mem_univ _, mem_range.mpr hj⟩)
  · exact empty_ok v label (w i) hs j f (empty i j (le_of_not_gt hj))

end
end TotalColoring.Divide
