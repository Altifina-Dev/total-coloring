import MultiMoments.Product
import MultiMoments.Rates
import MultiMoments.Center
import MultiMoments.Mixture

/-! If the outputs are the histories, the bound with the original
center holds after any change of the law of a single coordinate.
Apply the stronger unconditional bound to the equal mixture. -/

namespace MultiTotal.Moments

open Finset MeasureTheory TotalColoring.Selection Covariance
open scoped Classical
noncomputable section

variable {Q A H Y : Type} [Fintype Q] [DecidableEq Q] [MeasurableSpace A]

theorem history_moments (D : Q → Measure A) [∀ i, IsProbabilityMeasure (D i)]
    (adj : Q → Finset Q) (opened : Q → A → Prop)
    (rev : ∀ i j, j ∈ adj i → i ∈ adj j)
    (op : ∀ q, MeasurableSet {a | opened q a}) {n : ℕ} {h : (Q → A) → Q → H}
    {f : (Q → A) → ℝ} {w p : Q → ℝ}
    {u m d : ℝ}
    (influence : Influence adj opened n h)
    (closed : ∀ x x' q, ¬opened q (x q) → ¬opened q (x' q) → h x q = h x' q)
    (fm : Measurable f)
    (sensitive : Sensitive h f w) (hu : 0 ≤ u ∧ u ≤ 1) (hw : ∀ q, 0 ≤ w q ∧ w q ≤ u)
    (hp : ∀ q, (D q).real {a | opened q a} ≤ p q)
    (roots : ∑ q, p q * w q ≤ m) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (conflicts : ∀ q, ∑ t ∈ adj q, p t ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    2 * (∫ x, |f x - (∫ z, f z ∂Measure.pi D)| ^ (2 * k) ∂Measure.pi D) ≤ phi n m d k * u ^ k := by
  have b := product_moments D adj opened rev op (rel := fun _ => ∅) (r := 1)
    influence (fun _ _ q e => e q (mem_insert_self _ _)) closed fm sensitive hu hw hp
    roots hm le_rfl hd (by simp) (by simp) conflicts k hk
  simpa only [one_pow, mul_one] using b

theorem replace_moments (D : Q → Measure A) [∀ i, IsProbabilityMeasure (D i)]
    (adj : Q → Finset Q) (opened : Q → A → Prop)
    (rev : ∀ i j, j ∈ adj i → i ∈ adj j)
    (op : ∀ q, MeasurableSet {a | opened q a}) {n : ℕ} {h : (Q → A) → Q → H}
    {f : (Q → A) → ℝ} {w p : Q → ℝ}
    {u m d : ℝ}
    (influence : Influence adj opened n h)
    (closed : ∀ x x' q, ¬opened q (x q) → ¬opened q (x' q) → h x q = h x' q)
    (fm : Measurable f)
    (sensitive : Sensitive h f w) (hu : 0 ≤ u ∧ u ≤ 1) (hw : ∀ q, 0 ≤ w q ∧ w q ≤ u)
    (hp : ∀ q, (D q).real {a | opened q a} ≤ p q)
    (roots : ∑ q, p q * w q ≤ m) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (conflicts : ∀ q, ∑ t ∈ adj q, p t ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (i : Q) (ν : Measure A) [IsProbabilityMeasure ν] :
    (∫ x, |f x - (∫ z, f z ∂Measure.pi D)| ^ (2 * k) ∂Measure.pi (Function.update D i ν)) ≤
      2 ^ (2 * k - 1) * (phi n (m + 1) (d + 1) k * u ^ k) := by
  let ν' := half (D i) ν
  let E := Function.update D i ν'
  have pe : ∀ q, IsProbabilityMeasure (E q) := prob_update D i ν'
  have pr := prob_update D i ν
  have pn (q) : 0 ≤ p q := measureReal_nonneg.trans (hp q)
  have mass : ∑ q, raiseAt p i q * w q ≤ m + 1 :=
    (raised_sum p i pn w (fun q => ⟨(hw q).1, (hw q).2.trans hu.2⟩) univ).trans
      (add_le_add_left roots 1)
  have row (q) : ∑ t ∈ adj q, raiseAt p i t ≤ d + 1 := by
    have le := raised_sum p i pn (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) (adj q)
    simp only [mul_one] at le
    exact le.trans (add_le_add_left (conflicts q) 1)
  have le := history_moments E adj opened rev op influence closed fm sensitive hu hw
    (raised_rate D i ν' hp) mass (by linarith) (by linarith : 1 ≤ d + 1) row k hk
  obtain ⟨M,fb⟩ := statistic_bounded sensitive (fun q => (hw q).1)
  let c := ∫ x, f x ∂Measure.pi E
  have move := shift (Measure.pi D) (Measure.pi (Function.update D i ν)) f fm fb c hk
  have add := split_half D i ν (deviation_measurable fm c (2 * k)) (deviation_bound fb c (2 * k))
  exact move.trans (mul_le_mul_of_nonneg_left (add.le.trans le) (by positivity))

end
end MultiTotal.Moments
