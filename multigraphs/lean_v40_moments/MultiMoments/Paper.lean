import MultiMoments.Arbitrary

/-! Lemma 2.10 in the notation of the revision.
Here n is the influence length, m the weighted mass bound, d the
conflict bound, r the second relation bound and u the weight cap. -/

namespace MultiTotal.Moments

open ProbabilityTheory Finset MeasureTheory TotalColoring.Selection Covariance
open scoped Classical
noncomputable section

variable {Q H Y Ω : Type} [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q] {A : Q → Type} [∀ q, MeasurableSpace (A q)]

theorem lemma_2_10 (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ q, Ω → A q) (xm : ∀ q, Measurable (X q)) (ind : iIndepFun X μ)
    (adj : Q → Finset Q) (opened : ∀ q, A q → Prop)
    (rev : ∀ i j, j ∈ adj i → i ∈ adj j)
    (op : ∀ q, MeasurableSet {a | opened q a}) {n : ℕ} {h : (∀ q, A q) → Q → H}
    {y : (∀ q, A q) → Q → Y} {f : (∀ q, A q) → ℝ} {w p : Q → ℝ}
    {rel : Q → Finset Q} {u m r d : ℝ}
    (influence : Local adj opened n h)
    (locality : ∀ x x' q, (∀ t ∈ insert q (rel q), h x t = h x' t) → y x q = y x' q)
    (closed : ∀ x x' q, ¬opened q (x q) → ¬opened q (x' q) → y x q = y x' q)
    (fm : Measurable f)
    (sensitive : WeightedChange y f w) (hu : 0 ≤ u ∧ u ≤ 1) (hw : ∀ q, 0 ≤ w q ∧ w q ≤ u)
    (hp : ∀ q, μ.real {ω | opened q (X q ω)} ≤ p q)
    (roots : ∑ q, p q * w q ≤ m) (hm : 1 ≤ m) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (sym : ∀ q t, t ∈ rel q → q ∈ rel t)
    (outputs : ∀ q, ∑ t ∈ rel q, p t ≤ r)
    (conflicts : ∀ q, ∑ t ∈ adj q, p t ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    (∫ x, |f (fun q => X q x) - (∫ z, f (fun q => X q z) ∂μ)| ^ (2 * k) ∂μ) ≤ phi n m d k * (u * r ^ 2) ^ k := by
  have b := general_moments μ X xm ind adj opened rev op influence locality closed fm
    sensitive hu hw hp roots hm hr hd sym outputs conflicts k hk
  exact le_trans (le_mul_of_one_le_left
    (integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _)) (by norm_num : (1 : ℝ) ≤ 2)) b

theorem lemma_2_10_histories (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ q, Ω → A q) (xm : ∀ q, Measurable (X q)) (ind : iIndepFun X μ)
    (adj : Q → Finset Q) (opened : ∀ q, A q → Prop)
    (rev : ∀ i j, j ∈ adj i → i ∈ adj j)
    (op : ∀ q, MeasurableSet {a | opened q a}) {n : ℕ} {h : (∀ q, A q) → Q → H}
    {f : (∀ q, A q) → ℝ} {w p : Q → ℝ}
    {u m d : ℝ}
    (influence : Local adj opened n h)
    (closed : ∀ x x' q, ¬opened q (x q) → ¬opened q (x' q) → h x q = h x' q)
    (fm : Measurable f)
    (sensitive : WeightedChange h f w) (hu : 0 ≤ u ∧ u ≤ 1) (hw : ∀ q, 0 ≤ w q ∧ w q ≤ u)
    (hp : ∀ q, μ.real {ω | opened q (X q ω)} ≤ p q)
    (roots : ∑ q, p q * w q ≤ m) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (conflicts : ∀ q, ∑ t ∈ adj q, p t ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    (∫ x, |f (fun q => X q x) - (∫ z, f (fun q => X q z) ∂μ)| ^ (2 * k) ∂μ) ≤ phi n m d k * u ^ k := by
  have b := lemma_2_10 μ X xm ind adj opened rev op (rel := fun _ => ∅) (r := 1)
    influence (fun _ _ q e => e q (mem_insert_self _ _)) closed fm sensitive hu hw hp
    roots hm le_rfl hd (by simp) (by simp) conflicts k hk
  simpa only [one_pow, mul_one] using b

theorem lemma_2_10_conditional (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ q, Ω → A q) (xm : ∀ q, Measurable (X q)) (ind : iIndepFun X μ)
    (adj : Q → Finset Q) (opened : ∀ q, A q → Prop)
    (rev : ∀ i j, j ∈ adj i → i ∈ adj j)
    (op : ∀ q, MeasurableSet {a | opened q a}) {n : ℕ} {h : (∀ q, A q) → Q → H}
    {f : (∀ q, A q) → ℝ} {w p : Q → ℝ}
    {u m d : ℝ}
    (influence : Local adj opened n h)
    (closed : ∀ x x' q, ¬opened q (x q) → ¬opened q (x' q) → h x q = h x' q)
    (fm : Measurable f)
    (sensitive : WeightedChange h f w) (hu : 0 ≤ u ∧ u ≤ 1) (hw : ∀ q, 0 ≤ w q ∧ w q ≤ u)
    (hp : ∀ q, μ.real {ω | opened q (X q ω)} ≤ p q)
    (roots : ∑ q, p q * w q ≤ m) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (conflicts : ∀ q, ∑ t ∈ adj q, p t ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (i : Q) (s : Set (A i)) (sm : MeasurableSet s) (pos : μ {ω | X i ω ∈ s} ≠ 0) :
    (∫ x, |f (fun q => X q x) - (∫ z, f (fun q => X q z) ∂μ)| ^ (2 * k)
      ∂ProbabilityTheory.cond μ {ω | X i ω ∈ s}) ≤
      2 ^ (2 * k - 1) * (phi n (m + 1) (d + 1) k + (((n : ℝ) + 1) * d ^ n) ^ (2 * k)) * u ^ k := by
  have b := general_conditional μ X xm ind adj opened rev op influence closed fm sensitive
    hu hw hp roots hm hd conflicts k hk i s sm pos
  have extra := (even_two_mul k).pow_nonneg (((n : ℝ) + 1) * d ^ n)
  rw [← mul_assoc] at b
  exact b.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right extra) (by positivity))
    (pow_nonneg hu.1 _))

end
end MultiTotal.Moments
