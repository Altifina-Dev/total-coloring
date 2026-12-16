import MultiGroup.Budget
import MultiGroup.Finish
import MultiGroup.Center
import MultiGroup.Boundary

/-! A group is specified by its internal named edges, with the
center included. The boundary names are kept in the original graph
until all groups have been chosen. -/

namespace MultiTotal.Group

open Finset
open scoped Classical
noncomputable section

variable {E C L : Type} [Fintype C] [Fintype L]
    {θ : ℝ} {p b bA bB : ℕ} {s : ℤ}

structure Filled (p z τ : ℕ) (w arcs slack : C → ℕ)
    (H : Graph (Option C) E) [Fintype E] : Prop where
  center : H.deg none = z
  spokes : ∀ x, (H.bundle none (some x)).card = arcs x
  degree : ∀ x, w x + H.deg (some x) + slack x = p
  positive : ∀ x, 1 ≤ slack x
  total : ∑ x, slack x = τ

def Ordinary (p b : ℕ) (θ : ℝ) (w : C → ℕ) : Prop :=
  ∃ (z τ : ℕ) (arcs slack : C → ℕ) (E : Type) (_ : Fintype E) (H : Graph (Option C) E),
    Slack p b θ z τ ∧ Bins z arcs ∧ Bins τ slack ∧ Filled p z τ w arcs slack H ∧
    ∀ x y, x ≠ y → layer p (Fintype.card C) ≤ (H.bundle (some x) (some y)).card

theorem ordinary (w : Fin (count b p 0) → ℕ) (sum : ∑ x, w x = b)
    (load : ∀ x, (w x : ℝ) ≤ p/100) (even : Even p) (size : 100 * count b p 0 ≤ p)
    (pos : 0 < θ) (small : θ ≤ 1/100) :
    Ordinary p b θ w := by
  obtain ⟨z,τ,a,f,n,r,budget,h,par⟩ := ordinary_budget w sum load even size pos small
  obtain ⟨D,inst,J,deg,bundles⟩ := finish_ordinary (layer p (count b p 0)) n r h.many
    par h.range (by simpa only [Fintype.card_fin] using h.residual)
  refine ⟨z,τ,a,f,_,inferInstance,center J a,budget,h.arcBins,h.slackBins,?_,?_⟩
  · refine ⟨(center_degree J a).trans h.arcBins.total,center_arcs J a,?_,
      h.positive,h.slackBins.total⟩
    intro x
    rw [center_degree_some,deg]
    have := h.required x
    omega
  · intro x y ne
    rw [center_bundle,Fintype.card_fin]
    exact bundles x y ne

def Paired (p bA bB : ℕ) (s : ℤ) (θ : ℝ) (w : C → ℕ) (u : L → ℕ) : Prop :=
  ∃ (z τ zA zB τA τB : ℕ) (a f : C → ℕ) (a' f' : L → ℕ)
    (E : Type) (_ : Fintype E) (H : Graph (Option (C ⊕ L)) E),
    Slack p (bA + bB) θ z τ ∧ Sides p z τ (signedLate p bA bB s) zA zB τA τB ∧
    Bins zA a ∧ Bins τA f ∧ Bins zB a' ∧ Bins τB f' ∧
    Filled p z τ (Sum.elim w u) (Sum.elim a a') (Sum.elim f f') H ∧
    (∀ e x y, H.a e = some x → H.b e = some y → x.isLeft ∧ y.isRight) ∧
    ∀ x y, layer p (count (bA+bB) p s.natAbs) ≤
      (H.bundle (some (.inl x)) (some (.inr y))).card

theorem paired (w : Fin (leftCount (bA+bB) p s) → ℕ)
    (u : Fin (rightCount (bA+bB) p s) → ℕ)
    (sumA : ∑ x, w x = bA) (sumB : ∑ y, u y = bB)
    (loadA : ∀ x, (w x : ℝ) ≤ p/100) (loadB : ∀ y, (u y : ℝ) ≤ p/100)
    (even : Even p) (size : 100 * count (bA+bB) p s.natAbs ≤ p)
    (signed : 100 * |signedLate p bA bB s| ≤ p) (pos : 0 < θ) (small : θ ≤ 1/100) :
    Paired p bA bB s θ w u := by
  obtain ⟨z,τ,zA,zB,τA,τB,a,f,n,r,a',f',n',r',budget,side,h,g,agree⟩ :=
    paired_budget w u sumA sumB loadA loadB even size signed pos small
  obtain ⟨D,inst,J,cross,deg,deg',bundles⟩ :=
    finish_pair (layer p (count (bA+bB) p s.natAbs)) n r n' r' agree
      (by simpa only [Fintype.card_fin] using h.residual)
      (by simpa only [Fintype.card_fin] using g.residual)
  refine ⟨z,τ,zA,zB,τA,τB,a,f,a',f',_,inferInstance,center J (Sum.elim a a'),budget,side,
    h.arcBins,h.slackBins,g.arcBins,g.slackBins,?_,?_,?_⟩
  · refine ⟨?_,center_arcs J _,?_,?_,?_⟩
    · rw [center_degree,Fintype.sum_sum_type]
      exact (congrArg₂ Nat.add h.arcBins.total g.arcBins.total).trans side.degree
    · rintro (x|x)
      · rw [center_degree_some,deg,Sum.elim_inl,Sum.elim_inl,Sum.elim_inl]
        have := h.required x
        omega
      · rw [center_degree_some,deg',Sum.elim_inr,Sum.elim_inr,Sum.elim_inr]
        have := g.required x
        omega
    · rintro (x|x)
      · exact h.positive x
      · exact g.positive x
    · rw [Fintype.sum_sum_type]
      exact (congrArg₂ Nat.add h.slackBins.total g.slackBins.total).trans side.sum
  · rintro (e|e) x y hx hy
    · rw [(center_old J _ e).1] at hx
      rw [(center_old J _ e).2] at hy
      rw [← Option.some.inj hx,← Option.some.inj hy]
      exact cross e
    · change none = some x at hx
      contradiction
  · intro x y
    rw [center_bundle]
    exact bundles x y

end
end MultiTotal.Group
