import MultiOdd.Help
import MultiOdd.Visit
import MultiOdd.Outside

/-! Case split for the odd-set inequality. For sets meeting
several groups only two of the contributions are needed. -/

namespace MultiTotal.Odd

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E) (p : ℕ)

theorem one_group {U S : Finset V} {θ : ℝ} (deg : ∀ x, G.deg x + 1 ≤ p)
    (thin : Thin G (U \ S)) (big : 3 ≤ U.card) (small : θ ≤ 1/200)
    (met : Visit G p θ U S)
    (room : (p:ℝ)/50 ≤ (G.boundary S).card → ∀ x ∈ U \ S, free G p θ S x) :
    (p:ℝ) ≤ phi G p U := by
  by_cases pay : (p:ℝ) ≤ charge G p U S
  · have count := charge_count G p deg (S := S) (U := U)
    exact pay.trans ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans count)
  rcases met.shortfall (lt_of_not_ge pay) with ⟨x,hx,few⟩|⟨base,enough,all⟩
  · exact isolated G p deg thin big met.basic hx few
  · by_cases sub : U ⊆ S
    · exact full_alone G p deg base small enough (all sub)
    obtain ⟨x,hx,nx⟩ := not_subset.mp sub
    have out := mem_sdiff.mpr ⟨hx,nx⟩
    exact full_outside G p deg thin base out (room enough x out)

variable {I : Type} [Fintype V] (S : I → Finset V)

def untouched : Finset V := univ.filter (fun x => ∀ i, x ∉ S i)

structure Estimate (θ : ℝ) : Prop where
  degree : ∀ x, G.deg x + 1 ≤ p
  thin : Thin G (untouched S)
  small : θ ≤ 1/200
  apart : Pairwise fun i j => Disjoint (S i) (S j)
  reserve : ∃ R d₀ loss β, Outside G p (untouched S) R d₀ loss β
  groups : ∀ i U, (U ∩ S i).Nonempty → Visit G p θ U (S i)
  room : ∀ i, (p:ℝ)/50 ≤ (G.boundary (S i)).card →
    ∀ x ∈ untouched S, free G p θ (S i) x

variable {G p S} {θ : ℝ}

theorem Estimate.lower (h : Estimate G p S θ) (U : Finset V) (big : 3 ≤ U.card) :
    (p:ℝ) ≤ phi G p U := by
  by_cases any : ∃ i, (U ∩ S i).Nonempty
  · obtain ⟨i,hi⟩ := any
    have left := h.groups i U hi
    by_cases two : ∃ j, i ≠ j ∧ (U ∩ S j).Nonempty
    · obtain ⟨j,ne,hj⟩ := two
      have right := h.groups j U hj
      have both := charge_pair G p h.degree (U := U) (h.apart ne)
      linarith only [left.basic,right.basic,both,Nat.cast_nonneg (α := ℝ) p]
    have sub : U \ S i ⊆ untouched S := by
      intro x hx
      obtain ⟨hu,no⟩ := mem_sdiff.mp hx
      refine mem_filter.mpr ⟨mem_univ _,fun j hj => ?_⟩
      exact two ⟨j,fun eq => no (eq.symm ▸ hj),x,mem_inter.mpr ⟨hu,hj⟩⟩
    exact one_group G p h.degree (h.thin.mono sub) big h.small left
      (fun enough x hx => h.room i enough x (sub hx))
  · obtain ⟨R,d₀,loss,β,outside⟩ := h.reserve
    refine outside.test h.thin h.degree (by omega) ?_
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => any ⟨i,x,mem_inter.mpr ⟨hx,hi⟩⟩⟩

theorem Estimate.sparse (h : Estimate G p S θ) : G.Sparse p :=
  fun U _ big => (test G p (U := U) (by omega)).mp (h.lower U big)

theorem Estimate.delta (h : Estimate G p S θ) (pos : 1 ≤ p) : G.delta + 1 ≤ p := by
  have up : G.delta ≤ p-1 := by
    unfold Graph.delta
    apply Finset.sup_le
    intro x _
    have := h.degree x
    omega
  omega

end
end MultiTotal.Odd
