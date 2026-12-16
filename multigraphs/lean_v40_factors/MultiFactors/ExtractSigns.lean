import MultiFactors.Extract
import MultiFactors.Tests

/-! Read the signed test after removing the auxiliary names. Each
auxiliary pair either joins the two tested sides or avoids both, so
the same estimate holds on the retained stars of the original graph. -/

namespace MultiTotal.Division

open Finset Distribution Rounding TotalColoring.Split
open scoped Classical

variable {V E I C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (P : C → Layer G I) (q : ∀ c, (P c).Law)
    [Fintype (Pooled G P q)]

theorem pool_opposite (base : ∀ c, (P c).Base) (i : I) (L R : Finset V)
    (eq : ∀ c, (P c).L i = L) (er : ∀ c, (P c).R i = R) (ne : R.Nonempty)
    (r : Σ c, AugEdge (q c).a) :
    ((pool G P q).a (.inr r) ∈ L ∧ (pool G P q).b (.inr r) ∈ R) ∨
    ((pool G P q).a (.inr r) ∈ R ∧ (pool G P q).b (.inr r) ∈ L) ∨
    ((pool G P q).a (.inr r) ∉ L ∪ R ∧ (pool G P q).b (.inr r) ∉ L ∪ R) :=
  Rounding.pool_opposite G P q base L R (fun c => ⟨i,eq c,er c⟩) ne (.inr r)
    (by simp [auxiliaryNames])

variable [DecidableEq (Pooled G P q)]

theorem pool_original_star (x : V) :
    (pool G P q).star (univ \ auxiliaryNames G P q) x =
      (G.star univ x).map Function.Embedding.inl := by
  ext e
  cases e <;> simp [auxiliaryNames,Graph.Inc,pool]

variable [Fintype C] (M : C → Finset (Pooled G P q)) (w : C → Pooled G P q → ℝ)

theorem retained_side (S : Finset V) :
    (∑ x ∈ S, usage M ((pool G P q).star (univ \ auxiliaryNames G P q) x)) =
      ∑ c, ∑ x ∈ S, ((G.star (retained G P q M c) x).card:ℝ) := by
  simp_rw [pool_original_star,retained_usage G P q M]
  unfold usage
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun x _ => ?_
  have eq : retained G P q M c ∩ G.star univ x = G.star (retained G P q M c) x := by
    ext e
    simp
  rw [eq]

theorem expected_side (agree : ∀ c e, w c (.inl e) = (P c).weight e) (S : Finset V) :
    (∑ x ∈ S, target w ((pool G P q).star (univ \ auxiliaryNames G P q) x)) =
      ∑ c, ∑ x ∈ S, (P c).load x := by
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [pool_original_star,pool_target G P q _ w agree]
  exact sum_congr rfl fun c _ => (P c).star_weight x

theorem retained_signed {X : Finset V} {T : Finset (Finset V)}
    {W U : Finset (Finset (Pooled G P q))} {d N : ℕ}
    (base : ∀ c, (P c).Base) (i : I) (L R : Finset V)
    (eq : ∀ c, (P c).L i = L) (er : ∀ c, (P c).R i = R) (ne : R.Nonempty)
    (agree : ∀ c e, w c (.inl e) = (P c).weight e)
    (ok : Rounded (pool G P q) (available G P q) w (fun c => (q c).m) X T W U d N M)
    (hl : L ∈ T) (hr : R ∈ T) :
    |((∑ c, ∑ x ∈ L, ((G.star (retained G P q M c) x).card:ℝ)) -
      (∑ c, ∑ x ∈ R, ((G.star (retained G P q M c) x).card:ℝ))) -
      ((∑ c, ∑ x ∈ L, (P c).load x) - (∑ c, ∑ x ∈ R, (P c).load x))| ≤ 34*err d := by
  rcases isEmpty_or_nonempty C with empty | live
  · simp only [sum_of_isEmpty,sub_zero,abs_zero]
    unfold err
    positivity
  obtain ⟨c⟩ := live
  have sep : Disjoint L R := by
    rw [← eq c,← er c]
    exact (base c).dis i
  have bound := ok.signed L hl R hr (auxiliaryNames G P q) sep
    (Rounding.pool_opposite G P q base L R (fun j => ⟨i,eq j,er j⟩) ne)
  rw [signedUsage,signedTarget,retained_side,retained_side,
    expected_side G P q w agree,expected_side G P q w agree] at bound
  exact bound

end MultiTotal.Division
