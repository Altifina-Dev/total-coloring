import MultiMoments.Reduce
import MultiMoments.Atomic

/-! The even moment estimate holds on arbitrary coordinate laws.
The quadrature preserves the mean exactly. -/

namespace MultiTotal.Moments

open Finset MeasureTheory TotalColoring.Selection Covariance
open scoped Classical
noncomputable section

variable {Q A H Y : Type} [Fintype Q] [DecidableEq Q] [MeasurableSpace A]

omit [DecidableEq Q] [MeasurableSpace A] in
theorem statistic_bounded {y : (Q → A) → Q → Y} {f : (Q → A) → ℝ} {w : Q → ℝ}
    (sensitive : Sensitive y f w) (wn : ∀ q, 0 ≤ w q) : ∃ M : ℝ, ∀ x, |f x| ≤ M := by
  by_cases h : Nonempty (Q → A)
  · let z := h.some
    refine ⟨(∑ q, w q) + |f z|, fun x => ?_⟩
    have le : |f x - f z| ≤ ∑ q, w q := by
      refine (sensitive x z).trans (sum_le_sum ?_)
      intro q _
      split
      · exact le_rfl
      · exact wn q
    exact (abs_sub_abs_le_abs_sub (f x) (f z) |>.trans le) |> sub_le_iff_le_add.mp
  exact ⟨0,fun x => (h ⟨x⟩).elim⟩

theorem deviation_bound {X : Type} {f : X → ℝ} {M : ℝ} (fb : ∀ x, |f x| ≤ M)
    (c : ℝ) (l : ℕ) (x : X) : |(|f x - c| ^ l)| ≤ (M + |c|) ^ l := by
  rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (fb x) le_rfl)) _

theorem product_moments (D : Q → Measure A) [∀ i, IsProbabilityMeasure (D i)]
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
    (hp : ∀ q, (D q).real {a | opened q a} ≤ p q)
    (roots : ∑ q, p q * w q ≤ m) (hm : 1 ≤ m) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (sym : ∀ q t, t ∈ rel q → q ∈ rel t)
    (outputs : ∀ q, ∑ t ∈ rel q, p t ≤ r)
    (conflicts : ∀ q, ∑ t ∈ adj q, p t ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    2 * (∫ x, |f x - (∫ z, f z ∂Measure.pi D)| ^ (2 * k) ∂Measure.pi D) ≤ phi n m d k * (u * r ^ 2) ^ k := by
  obtain ⟨M,fb⟩ := statistic_bounded sensitive (fun q => (hw q).1)
  let c := ∫ z, f z ∂Measure.pi D
  let g (x) := |f x - c| ^ (2 * k)
  have gm : Measurable g := deviation_measurable fm c (2 * k)
  obtain ⟨E,_,atoms,rates,equal,le⟩ := reduce_laws D (fun q => {a | opened q a}) op
    fm gm fb (deviation_bound fb c (2 * k)) univ
  have ep (q) : (E q).real {a | opened q a} ≤ p q := (rates q).le.trans (hp q)
  have est := atomic_moments E (fun q => atoms q (mem_univ _))
    adj opened rev op influence locality closed fm sensitive hu hw ep roots hm hr hd
    sym outputs conflicts k hk
  rw [equal] at est
  exact (mul_le_mul_of_nonneg_left le (by norm_num : (0 : ℝ) ≤ 2)).trans est

end
end MultiTotal.Moments
