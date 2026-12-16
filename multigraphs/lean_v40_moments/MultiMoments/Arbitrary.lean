import MultiMoments.Independent
import MultiProbability.Diagonal

/-! The moment inequalities for independent variables in different
measurable spaces. Both estimates have slack in the constants. -/

namespace MultiTotal.Moments

open ProbabilityTheory Finset MeasureTheory TotalColoring.Selection Covariance
open scoped Classical
noncomputable section

variable {Q H Y Ω : Type} [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q] {A : Q → Type} [∀ q, MeasurableSpace (A q)]

def WeightedChange (y : (∀ q, A q) → Q → Y) (f : (∀ q, A q) → ℝ) (w : Q → ℝ) : Prop :=
  ∀ x x', |f x - f x'| ≤ ∑ q, if y x q ≠ y x' q then w q else 0

theorem general_moments (μ : Measure Ω) [IsProbabilityMeasure μ]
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
    2 * (∫ x, |f (fun q => X q x) - (∫ z, f (fun q => X q z) ∂μ)| ^ (2 * k) ∂μ) ≤ phi n m d k * (u * r ^ 2) ^ k := by
  have inhabited : Nonempty Ω := by
    by_contra hn
    have e : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_forall_notMem fun ω _ => hn ⟨ω⟩
    have one : μ Set.univ = 1 := measure_univ
    rw [e,measure_empty] at one
    exact zero_ne_one one
  let base (i) := X i inhabited.some
  let put (q) : A q → ∀ i, A i := Function.update base q
  have meas (q) : Measurable (put q) := measurable_update base
  let Z (q) := put q ∘ X q
  have coord (ω q) : Z q ω q = X q ω := by simp [Z,put]
  let live (q : Q) (a : ∀ i, A i) := opened q (a q)
  have om (q) : MeasurableSet {a | live q a} := (op q).preimage (measurable_pi_apply q)
  have rate (q) : μ.real {ω | live q (Z q ω)} ≤ p q := by
    simp only [live,coord]
    exact hp q
  have dm : Measurable (diag (A := A)) := Measurable.of_eval fun i =>
    (measurable_pi_apply i).comp (measurable_pi_apply i)
  have recover (ω) : diag (fun q => Z q ω) = (fun q => X q ω) := funext (coord ω)
  have le := independent_moments μ Z (fun q => (meas q).comp (xm q))
    (ind.comp put meas) adj live rev om (y := y ∘ diag) (rel := rel) influence.diag
    (fun x z => locality (diag x) (diag z)) (fun x z => closed (diag x) (diag z))
    (fm.comp dm) (fun x z => sensitive (diag x) (diag z)) hu hw rate roots hm hr hd
    sym outputs conflicts k hk
  simpa only [Function.comp_apply,recover] using le

theorem general_conditional (μ : Measure Ω) [IsProbabilityMeasure μ]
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
      2 ^ (2 * k - 1) * (phi n (m + 1) (d + 1) k * u ^ k) := by
  have inhabited : Nonempty Ω := by
    by_contra hn
    have e : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_forall_notMem fun ω _ => hn ⟨ω⟩
    have one : μ Set.univ = 1 := measure_univ
    rw [e,measure_empty] at one
    exact zero_ne_one one
  let base (i) := X i inhabited.some
  let put (q) : A q → ∀ i, A i := Function.update base q
  have meas (q) : Measurable (put q) := measurable_update base
  let Z (q) := put q ∘ X q
  have coord (ω q) : Z q ω q = X q ω := by simp [Z,put]
  let live (q : Q) (a : ∀ i, A i) := opened q (a q)
  have om (q) : MeasurableSet {a | live q a} := (op q).preimage (measurable_pi_apply q)
  have rate (q) : μ.real {ω | live q (Z q ω)} ≤ p q := by
    simp only [live,coord]
    exact hp q
  have dm : Measurable (diag (A := A)) := Measurable.of_eval fun i =>
    (measurable_pi_apply i).comp (measurable_pi_apply i)
  have recover (ω) : diag (fun q => Z q ω) = (fun q => X q ω) := funext (coord ω)
  let U := {a : ∀ j, A j | a i ∈ s}
  have um : MeasurableSet U := sm.preimage (measurable_pi_apply i)
  have event : {ω | Z i ω ∈ U} = {ω | X i ω ∈ s} := by
    ext ω
    change Z i ω i ∈ s ↔ X i ω ∈ s
    rw [coord]
  have nz : μ {ω | Z i ω ∈ U} ≠ 0 := by rw [event]; exact pos
  have le := independent_conditional μ Z (fun q => (meas q).comp (xm q))
    (ind.comp put meas) adj live rev om influence.diag
    (fun x z => closed (diag x) (diag z)) (fm.comp dm)
    (fun x z => sensitive (diag x) (diag z)) hu hw rate roots hm hd conflicts k hk
    i U um nz
  rw [event] at le
  simpa only [Function.comp_apply,recover] using le

end
end MultiTotal.Moments
