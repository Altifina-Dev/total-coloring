import TotalColoring.Divide
import Mathlib.Topology.Order.IntermediateValue

/-!
# Weighted two-way division

Lemma 2.6 of v40 permits a larger error term than the v66 division lemma
in both the premise and the conclusion. We match the input allowances by
increasing both fourth roots by a common factor. The output comparison
then follows from the smaller fourth root in each half.
-/

namespace MultiTotal

open Finset
open scoped Classical

private theorem scale_exists {s : ℝ} (hs : 0 ≤ s) :
    ∃ k : ℝ, 1 ≤ k ∧ s * k ^ 4 + 85 * k ^ 3 = s + 100 := by
  let f : ℝ → ℝ := fun x => s * x ^ 4 + 85 * x ^ 3
  have cont : Continuous f :=
    (continuous_const.mul (continuous_id.pow 4)).add (continuous_const.mul (continuous_id.pow 3))
  have target : s + 100 ∈ Set.Icc (f 1) (f 2) := by
    constructor <;> unfold f <;> linarith
  obtain ⟨k, hk, eq⟩ :=
    intermediate_value_Icc (show (1 : ℝ) ≤ 2 by norm_num) cont.continuousOn target
  exact ⟨k, hk.1, eq⟩

private theorem scale_budget {s r k : ℝ} (hk : 1 ≤ k)
    (eq : s * k ^ 4 + 85 * k ^ 3 = s + 100) (hr : 0 ≤ r) (le : r ≤ s) :
    (r * k) ^ 4 + 85 * (r * k) ^ 3 ≤ r ^ 4 + 100 * r ^ 3 := by
  have grow : 1 ≤ k ^ 4 := one_le_pow₀ hk
  have bound : r * k ^ 4 + 85 * k ^ 3 ≤ r + 100 := by
    linarith only [eq, mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr grow)]
  linarith only [mul_le_mul_of_nonneg_left bound (show 0 ≤ r ^ 3 by positivity)]

variable {X I B : Type} [Fintype X] [Fintype I] [Fintype B] [DecidableEq B]

/-- Division with g = s⁴ and g/2 = r⁴. A fixed permutation of the two signs
encodes multiplication by the fixed sign of an element. The controlling
sign may occur at two elements, including two with opposite fixed signs. -/
theorem divide (v : X → B) (label : X → Bool ≃ Bool) (w : I → X → ℝ)
    {s r : ℝ} (hs : 100 ≤ s)
    (two : ∀ b, (univ.filter fun x => v x = b).card ≤ 2)
    (hw : ∀ i x, 0 ≤ w i x ∧ w i x ≤ 1) (total : ∀ i, ∑ x, w i x ≤ s ^ 4 + 100 * s ^ 3)
    (inc : ∀ x j, ((univ.filter fun i =>
      (1 / 2 : ℝ) ^ j / 2 < w i x ∧ w i x ≤ (1 / 2 : ℝ) ^ j).card : ℝ) ≤
      100 * s ^ 4 * (2 : ℝ) ^ (4 * j))
    (hr : 0 ≤ r) (split : 2 * r ^ 4 = s ^ 4) :
    ∃ f : B → Bool, ∀ i b,
      (∑ x, if label x (f (v x)) = b then w i x else 0) ≤ r ^ 4 + 100 * r ^ 3 := by
  have ns : 0 ≤ s := by linarith
  have le : r ≤ s :=
    le_of_pow_le_pow_left₀ (n := 4) (by decide) ns (by linarith only [split, pow_nonneg hr 4])
  obtain ⟨k, hk, eq⟩ := scale_exists ns
  have bigger : s ≤ s * k := le_mul_of_one_le_right ns hk
  have allow : (s * k) ^ 4 + 85 * (s * k) ^ 3 = s ^ 4 + 100 * s ^ 3 := by
    linarith only [congrArg (fun y : ℝ => s ^ 3 * y) eq]
  have scaled : 2 * (r * k) ^ 4 = (s * k) ^ 4 := by
    rw [mul_pow, mul_pow, ← mul_assoc, split]
  have incidence (x : X) (j : ℕ) :
      ((univ.filter fun i => x ∈ TotalColoring.Divide.block (w i) j).card : ℝ) ≤
        100 * (s * k) ^ 4 * (2 : ℝ) ^ (4 * j) := by
    simp only [TotalColoring.Divide.mem_block]
    exact (inc x j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ns bigger 4) (by norm_num)) (by positivity))
  obtain ⟨f, good⟩ := TotalColoring.Divide.divide v label w (s := s * k)
    (by linarith only [hs, bigger]) two hw (fun i => (total i).trans_eq allow.symm)
    incidence (mul_nonneg hr (by linarith only [hk])) scaled
  exact ⟨f, fun i b => (good i b).trans (scale_budget hk eq hr le)⟩

end MultiTotal
