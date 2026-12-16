import MultiMoments.Replacement
import MultiMoments.Condition
import Mathlib.Probability.Independence.Basic

/-! Estimates on the original sample space, by the product of the
marginals. The center in the conditional result is unconditional. -/

namespace MultiTotal.Moments

open ProbabilityTheory Finset MeasureTheory TotalColoring.Selection Covariance
open scoped Classical
noncomputable section

variable {Q A H Y Ω : Type} [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q] [MeasurableSpace A]

theorem independent_moments (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Q → Ω → A) (xm : ∀ q, Measurable (X q)) (ind : iIndepFun X μ)
    (adj : Q → Finset Q) (opened : Q → A → Prop)
    (rev : ∀ i j, j ∈ adj i → i ∈ adj j)
    (op : ∀ q, MeasurableSet {a | opened q a}) {n : ℕ} {h : (Q → A) → Q → H}
    {y : (Q → A) → Q → Y} {f : (Q → A) → ℝ} {w p : Q → ℝ}
    {rel : Q → Finset Q} {u m r d : ℝ}
    (influence : Influence adj opened n h)
    (locality : ∀ x x' q, (∀ t ∈ insert q (rel q), h x t = h x' t) → y x q = y x' q)
    (closed : ∀ x x' q, ¬opened q (x q) → ¬opened q (x' q) → y x q = y x' q)
    (fm : Measurable f)
    (sensitive : Sensitive y f w) (hu : 0 ≤ u ∧ u ≤ 1) (hw : ∀ q, 0 ≤ w q ∧ w q ≤ u)
    (hp : ∀ q, μ.real {ω | opened q (X q ω)} ≤ p q)
    (roots : ∑ q, p q * w q ≤ m) (hm : 1 ≤ m) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (sym : ∀ q t, t ∈ rel q → q ∈ rel t)
    (outputs : ∀ q, ∑ t ∈ rel q, p t ≤ r)
    (conflicts : ∀ q, ∑ t ∈ adj q, p t ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    2 * (∫ x, |f (fun q => X q x) - (∫ z, f (fun q => X q z) ∂μ)| ^ (2 * k) ∂μ) ≤ phi n m d k * (u * r ^ 2) ^ k := by
  let D (q) := μ.map (X q)
  have pd (q) : IsProbabilityMeasure (D q) :=
    (Measure.isProbabilityMeasure_map_iff (xm q).aemeasurable).mpr inferInstance
  have bound (q) : (D q).real {a | opened q a} ≤ p q := by
    unfold D
    rw [Measure.real,Measure.map_apply (xm q) (op q)]
    exact hp q
  let T (ω q) := X q ω
  have joint : Measurable T := Measurable.of_eval xm
  have eq : μ.map T = Measure.pi D :=
    ind.map_fun_eq_pi_map (fun q => (xm q).aemeasurable)
  have mean : (∫ z, f z ∂Measure.pi D) = (∫ z, f (T z) ∂μ) := by
    rw [← eq,integral_map joint.aemeasurable fm.aestronglyMeasurable]
  let c := ∫ z, f (T z) ∂μ
  have gm := deviation_measurable fm c (2 * k)
  have b := product_moments D adj opened rev op influence locality closed fm sensitive hu hw
    bound roots hm hr hd sym outputs conflicts k hk
  rw [mean, ← eq, integral_map joint.aemeasurable gm.aestronglyMeasurable] at b
  exact b

theorem independent_conditional (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Q → Ω → A) (xm : ∀ q, Measurable (X q)) (ind : iIndepFun X μ)
    (adj : Q → Finset Q) (opened : Q → A → Prop)
    (rev : ∀ i j, j ∈ adj i → i ∈ adj j)
    (op : ∀ q, MeasurableSet {a | opened q a}) {n : ℕ} {h : (Q → A) → Q → H}
    {f : (Q → A) → ℝ} {w p : Q → ℝ}
    {u m d : ℝ}
    (influence : Influence adj opened n h)
    (closed : ∀ x x' q, ¬opened q (x q) → ¬opened q (x' q) → h x q = h x' q)
    (fm : Measurable f)
    (sensitive : Sensitive h f w) (hu : 0 ≤ u ∧ u ≤ 1) (hw : ∀ q, 0 ≤ w q ∧ w q ≤ u)
    (hp : ∀ q, μ.real {ω | opened q (X q ω)} ≤ p q)
    (roots : ∑ q, p q * w q ≤ m) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (conflicts : ∀ q, ∑ t ∈ adj q, p t ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (i : Q) (s : Set A) (sm : MeasurableSet s) (pos : μ {ω | X i ω ∈ s} ≠ 0) :
    (∫ x, |f (fun q => X q x) - (∫ z, f (fun q => X q z) ∂μ)| ^ (2 * k)
      ∂ProbabilityTheory.cond μ {ω | X i ω ∈ s}) ≤
      2 ^ (2 * k - 1) * (phi n (m + 1) (d + 1) k * u ^ k) := by
  let D (q) := μ.map (X q)
  have pd (q) : IsProbabilityMeasure (D q) :=
    (Measure.isProbabilityMeasure_map_iff (xm q).aemeasurable).mpr inferInstance
  have bound (q) : (D q).real {a | opened q a} ≤ p q := by
    unfold D
    rw [Measure.real,Measure.map_apply (xm q) (op q)]
    exact hp q
  let T (ω q) := X q ω
  have joint : Measurable T := Measurable.of_eval xm
  have eq : μ.map T = Measure.pi D :=
    ind.map_fun_eq_pi_map (fun q => (xm q).aemeasurable)
  have mean : (∫ z, f z ∂Measure.pi D) = (∫ z, f (T z) ∂μ) := by
    rw [← eq,integral_map joint.aemeasurable fm.aestronglyMeasurable]
  let c := ∫ z, f (T z) ∂μ
  have gm := deviation_measurable fm c (2 * k)
  have nz : D i s ≠ 0 := by
    unfold D
    rw [Measure.map_apply (xm i) sm]
    exact pos
  have ps := cond_isProbabilityMeasure nz
  have b := replace_moments D adj opened rev op influence closed fm sensitive hu hw
    bound roots hm hd conflicts k hk i (ProbabilityTheory.cond (D i) s)
  let U := {x : Q → A | x i ∈ s}
  have um : MeasurableSet U := sm.preimage (measurable_pi_apply i)
  have law : (ProbabilityTheory.cond μ (T ⁻¹' U)).map T =
      Measure.pi (Function.update D i (ProbabilityTheory.cond (D i) s)) := by
    rw [map_condition μ T joint U um, eq]
    exact condition D i s sm nz
  rw [mean, ← law, integral_map joint.aemeasurable gm.aestronglyMeasurable] at b
  exact b

end
end MultiTotal.Moments
