import MultiMoments.Finite
import MultiMoments.Weighted
import MultiMoments.Bridge

/-! Reading the estimate on four labels per coordinate. Different
labels may encode the same value of the original coordinate. -/

namespace MultiTotal.Moments

open Finset MeasureTheory TotalColoring.Selection Covariance
open scoped Classical
noncomputable section

variable {Q A H Y : Type} [Fintype Q] [DecidableEq Q] [MeasurableSpace A]

theorem deviation_measurable {X : Type} [MeasurableSpace X] {f : X → ℝ}
    (fm : Measurable f) (c : ℝ) (l : ℕ) : Measurable (fun x => |f x - c| ^ l) := by
  have hc : Continuous (fun t : ℝ => |t - c| ^ l) :=
    (continuous_id.sub continuous_const).abs.pow l
  exact hc.measurable.comp fm

theorem atomic_moments (D : Q → Measure A) (atD : ∀ i, Atomic (D i))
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
  unfold Atomic at atD
  choose a b bn bt eq using atD
  let L : Source Q Four := {atom := b, nonneg := bn, total := bt}
  let S := environment adj rev (fun q v => opened q (a q v))
  let T (x : Q → Four) (q : Q) := a q (x q)
  have rate (q) : L.openRate S q ≤ p q := by
    refine le_trans ?_ (hp q)
    rw [eq, weighted_real _ _ (bn q) _ (op q)]
    unfold Source.openRate
    apply sum_le_sum
    intro v _
    by_cases hq : opened q (a q v)
    · simp [S,environment,hq,L]
    · simp [S,environment,hq]
  have loc : Influence S.adj S.opened n (h ∘ T) := by
    intro i x z same j diff
    exact influence i (T x) (T z) (fun q hq => congrArg (a q) (same q hq)) j diff
  have est := finite_moments L S (y := y ∘ T) (f := f ∘ T) (w := w) (rel := rel)
    loc (fun x z => locality (T x) (T z)) (fun x z => closed (T x) (T z))
    (fun x z => sensitive (T x) (T z)) hu hw rate roots hm hr hd sym outputs conflicts k hk
  have law : D = fun q => weighted (a q) (L.atom q) := funext eq
  rw [law,bridge L a f fm]
  let c := L.law.avg (fun x => f (fun q => a q (x q)))
  rw [bridge L a (fun x => |f x - c| ^ (2 * k)) (deviation_measurable fm c (2 * k))]
  exact est

end
end MultiTotal.Moments
