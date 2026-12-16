import MultiProbability.Independent
import MultiProbability.Diagonal

/-! Lemma 2.9 of the revised paper. The coordinate spaces are arbitrary
and may differ. The inequality holds with coefficient one. -/

namespace MultiTotal.Covariance

open Finset MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section

variable {Q H Ω : Type} [Fintype Q] [DecidableEq Q] [MeasurableSpace Ω]
    {A : Q → Type} [∀ q, MeasurableSpace (A q)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ q, Ω → A q) (xm : ∀ q, Measurable (X q)) (ind : iIndepFun X μ)
    (adj : Q → Finset Q) (opened : ∀ q, A q → Prop) (p : Q → ℝ)
    (n : ℕ) (h : (∀ q, A q) → Q → H) (U V : Finset Q) (f g : (∀ q, A q) → ℝ)
    (symm : ∀ i j, j ∈ adj i → i ∈ adj j)
    (op : ∀ q, MeasurableSet {a | opened q a})
    (hp : ∀ q, μ.real {ω | opened q (X q ω)} ≤ p q)
    (inf : Local adj opened n h)
    (fm : Measurable f) (gm : Measurable g)
    (fr : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (gr : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf : Depends h U f) (hg : Depends h V g)

include xm ind symm op hp inf fm gm fr gr hf hg

theorem path_covariance_arbitrary :
    |(∫ ω, f (fun q => X q ω) * g (fun q => X q ω) ∂μ) -
      (∫ ω, f (fun q => X q ω) ∂μ) * (∫ ω, g (fun q => X q ω) ∂μ)| ≤
        pathSum adj U V (2*n) p := by
  have inhabited : Nonempty Ω := by
    by_contra hn
    have e : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_forall_notMem fun ω _ => hn ⟨ω⟩
    have one : μ Set.univ = 1 := measure_univ
    rw [e,measure_empty] at one
    exact zero_ne_one one
  let base (i) := X i inhabited.some
  let put (q) : A q → ∀ i, A i := Function.update base q
  have meas (q) : Measurable (put q) := measurable_update base
  let Y (q) := put q ∘ X q
  have coord (ω q) : Y q ω q = X q ω := by simp [Y,put]
  let live (q : Q) (a : ∀ i, A i) := opened q (a q)
  have om (q) : MeasurableSet {a | live q a} := (op q).preimage (measurable_pi_apply q)
  have rate (q) : μ.real {ω | live q (Y q ω)} ≤ p q := by
    simp only [live,coord]
    exact hp q
  have dm : Measurable (diag (A := A)) := Measurable.of_eval fun i =>
    (measurable_pi_apply i).comp (measurable_pi_apply i)
  have le := path_covariance_independent μ Y (fun q => (meas q).comp (xm q))
    (ind.comp put meas) adj live p n (h ∘ diag) U V (f ∘ diag) (g ∘ diag)
    symm om rate inf.diag (fm.comp dm) (gm.comp dm) (fun _ => fr _) (fun _ => gr _)
    hf.diag hg.diag
  have recover (ω) : diag (fun q => Y q ω) = (fun q => X q ω) := funext (coord ω)
  simpa only [Function.comp_apply,recover] using le

theorem lemma_2_9 :
    |(∫ ω, f (fun q => X q ω) * g (fun q => X q ω) ∂μ) -
      (∫ ω, f (fun q => X q ω) ∂μ) * (∫ ω, g (fun q => X q ω) ∂μ)| ≤
        ((n:ℝ)+1) * pathSum adj U V (2*n) p := by
  have b := path_covariance_arbitrary μ X xm ind adj opened p n h U V f g
    symm op hp inf fm gm fr gr hf hg
  exact b.trans (le_mul_of_one_le_left ((abs_nonneg _).trans b)
    (le_add_of_nonneg_left (Nat.cast_nonneg _)))

end
end MultiTotal.Covariance
