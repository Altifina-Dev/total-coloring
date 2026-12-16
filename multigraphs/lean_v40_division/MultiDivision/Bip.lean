import MultiDivision.Totals
import MultiGroup.Slack

/-! The signed error of a replaced bipartite core. A spoke has one
sign according to the side of its representative. Missing a
representative can change the absolute error by at most one. -/

namespace MultiTotal

open Finset
open scoped Classical
noncomputable section

namespace Bits

variable {L : Type} [Fintype L] {p w z τ : ℕ} {θ : ℝ}

def signedMass (f : L → ℤ) : ℝ := ((∑ i, |f i| : ℤ) : ℝ)

structure ReplacementBounds (f : L → ℤ) (p z τ : ℕ) (θ : ℝ) : Prop where
  single : ∀ i, |f i| ≤ 3
  below : (z : ℤ) - τ ≤ ∑ i, |f i|
  above : (∑ i, |f i|) ≤ (z : ℤ) + τ
  lower : θ*p ≤ signedMass f
  upper : signedMass f ≤ p

theorem replaced_signed (f spoke : L → ℤ) (a b : L → ℕ)
    (id : ∀ i, f i = (b i : ℤ) - a i - spoke i)
    (one : ∀ i, |spoke i| ≤ 1) (two : ∀ i, a i + b i ≤ 2)
    (degree : (∑ i, |spoke i|) = (z : ℤ)) (missed : (∑ i, (a i + b i)) = τ)
    (slack : Group.Slack p w θ z τ) : ReplacementBounds f p z τ θ := by
  have above (i : L) : |f i| ≤ |spoke i| + ((a i + b i : ℕ) : ℤ) := by
    have := id i
    obtain ⟨neg,pos⟩ := abs_le.mp (le_refl |spoke i|)
    apply abs_le.mpr
    omega
  have below (i : L) : |spoke i| ≤ |f i| + ((a i + b i : ℕ) : ℤ) := by
    have := id i
    obtain ⟨neg,pos⟩ := abs_le.mp (le_refl |f i|)
    apply abs_le.mpr
    omega
  have hi := sum_le_sum (s := univ) (fun i _ => above i)
  have lo := sum_le_sum (s := univ) (fun i _ => below i)
  rw [sum_add_distrib,degree,← Nat.cast_sum,missed] at hi lo
  have low := sub_le_iff_le_add.mpr lo
  refine ⟨?_,low,hi,?_,?_⟩
  · intro i
    have := one i
    have := two i
    specialize above i
    omega
  · apply slack.gap.trans
    unfold signedMass
    exact_mod_cast low
  · have := slack.half
    have := slack.less
    have bound : (∑ i, |f i|) ≤ (p:ℤ) := by omega
    unfold signedMass
    exact_mod_cast bound

end Bits

namespace Graph.PairedParts.Balanced

variable {V E L : Type} [Fintype E] [Fintype L] {G : Graph V E}
    {M : G.Painting L} {F : PairedParts V} {A B : Finset V}
    {w z τ : ℕ} {θ : ℝ}

/-- The aggregate slack of the representatives gives both the total
number of misses and the two-miss bound for every color. -/
theorem replaced (h : F.Balanced M) (sep : Disjoint A B) (hs : A ∪ B ∈ F.parts)
    (f spoke : L → ℤ)
    (id : ∀ i, (M.coverage A i : ℤ) - M.coverage B i =
      (A.card : ℤ) - B.card + f i + spoke i)
    (one : ∀ i, |spoke i| ≤ 1) (degree : (∑ i, |spoke i|) = (z : ℤ))
    (missed : (∑ x ∈ A ∪ B, (Fintype.card L - G.deg x)) = τ)
    (slack : Group.Slack (Fintype.card L) w θ z τ) :
    Bits.ReplacementBounds f (Fintype.card L) z τ θ := by
  let a (i : L) := (A.filter fun x => ¬ M.hit i x).card
  let b (i : L) := (B.filter fun x => ¬ M.hit i x).card
  have count (i : L) : ((A ∪ B).filter fun x => ¬ M.hit i x).card = a i + b i := by
    rw [filter_union,card_union_of_disjoint
      (sep.mono (filter_subset _ _) (filter_subset _ _))]
  have small : τ < Fintype.card L := by
    have := slack.less
    have := slack.half
    omega
  have two := (h.representatives hs (missed.trans_lt small)).2
  refine Bits.replaced_signed f spoke a b ?_ one ?_ degree ?_ slack
  · intro i
    have left : M.coverage A i + a i = A.card :=
      card_filter_add_card_filter_not (s := A) (M.hit i)
    have right : M.coverage B i + b i = B.card :=
      card_filter_add_card_filter_not (s := B) (M.hit i)
    have := id i
    omega
  · intro i
    rw [← count]
    exact two i
  · simp_rw [← count]
    exact (M.coverage_misses (A ∪ B)).trans missed

theorem spoke_total (M : G.Painting L) (center : V) (spoke : L → ℤ)
    (use : ∀ i, |spoke i| = if M.hit i center then 1 else 0) :
    (∀ i, |spoke i| ≤ 1) ∧ (∑ i, |spoke i|) = (G.deg center : ℤ) := by
  constructor
  · intro i
    rw [use]
    split <;> norm_num
  · rw [← M.hit_card center,card_filter,Nat.cast_sum]
    exact sum_congr rfl fun i _ => by simp only [use,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

end Graph.PairedParts.Balanced
end
end MultiTotal
