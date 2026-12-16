import MultiDivision.OrdinaryPaint
import MultiOdd.Shape

/-! Any replacement with a center gives both bounds at an original
ordinary part. In a one-vertex replacement the cut itself is too small
for an exposed part. -/

namespace MultiTotal.Odd

open Finset
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype E] [Fintype C] {G : Graph V E} {S : Finset V}
    {p : ℕ} {θ : ℝ} (A : G.Painting (Fin p))
    (m : ℕ) (h : C → ℕ) (e : Fin p ↪ C)

theorem Installed.ordinary_columns {R : Type} [Fintype R] {w : V} {f : R ↪ V}
    {g : R → ℕ} {b z τ : ℕ} (a : Installed G p θ S w f g b z τ)
    (names : ∀ i, h (e i) = ((G.boundary S).filter fun t => A.color t = i).card)
    (cap : ∀ i, h (e i) ≤ m)
    (quota : ((Fintype.card C - 2*m : ℕ) : ℝ) ≤ θ*p/2) :
    (Ordinary.columns m h).card ≤ 2*m ∧ θ*p/2 ≤ ((Ordinary.columns m h).card : ℝ) := by
  have room : (∑ x ∈ univ.map f, (Fintype.card (Fin p) - G.deg x)) ≤ τ := by
    rw [Fintype.card_fin,sum_map,← a.total]
    refine sum_le_sum fun i _ => ?_
    have eq := a.reps i
    rw [slack,sub_eq_iff_eq_add] at eq
    have d : p = g i + G.deg (f i) := by exact_mod_cast eq
    omega
  have slack : MultiTotal.Group.Slack (Fintype.card (Fin p)) b θ (G.deg w) τ := by
    rw [Fintype.card_fin,a.degree]
    exact a.budget
  rw [a.group] at names
  simpa only [Fintype.card_fin] using
    A.ordinary_replaced m h e (univ.map f) w a.distinct slack room names cap
      (by rw [Fintype.card_fin]; exact quota)

theorem Shape.ordinary_columns (a : Shape G p θ S)
    (names : ∀ i, h (e i) = ((G.boundary S).filter fun t => A.color t = i).card)
    (cap : ∀ i, h (e i) ≤ m)
    (enough : Fintype.card C - 2*m ≤ (G.boundary S).card)
    (quota : ((Fintype.card C - 2*m : ℕ) : ℝ) ≤ θ*p/2) :
    (Ordinary.columns m h).card ≤ 2*m ∧
      ((p:ℝ)/50 ≤ (G.boundary S).card → θ*p/2 ≤ ((Ordinary.columns m h).card : ℝ)) := by
  cases a with
  | point x eq low =>
    subst S
    have inner : G.inside {x} = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun t ht => ?_
      obtain ⟨_,u,v⟩ := mem_filter.mp ht
      exact G.ne t ((mem_singleton.mp u).trans (mem_singleton.mp v).symm)
    have cut := G.sum_inside {x}
    rw [sum_singleton,inner,card_empty,mul_zero,zero_add] at cut
    rw [← cut] at enough ⊢
    refine ⟨A.ordinary_single m h e x names enough ?_,fun big => (low.not_ge big).elim⟩
    rw [Fintype.card_fin]
    have bound : 2*(G.deg x:ℝ) ≤ p := by
      linarith only [low,Nat.cast_nonneg (α := ℝ) p]
    exact_mod_cast bound
  | ordinary inst =>
    obtain ⟨upper,lower⟩ := inst.ordinary_columns A m h e names cap quota
    exact ⟨upper,fun _ => lower⟩
  | paired inst =>
    obtain ⟨upper,lower⟩ := inst.ordinary_columns A m h e names cap quota
    exact ⟨upper,fun _ => lower⟩

end
end MultiTotal.Odd
