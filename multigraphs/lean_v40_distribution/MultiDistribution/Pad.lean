import MultiDistribution.Regular

/-! A cut of cost below one that already pays for a whole group
cannot contain a padding vertex. The singleton case has no internal
virtual edge, and the density bound controls every larger case. -/

namespace MultiTotal.Distribution

open Finset
open private MultiTotal.Distribution.boundary_sum from MultiDistribution.Regular

variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]

theorem no_padding (G : Graph V E) (F virtual : Finset E) (pad : Finset V)
    (w δ : ℝ) (m : V → ℝ) {n : ℕ}
    (sub : virtual ⊆ F) (ends : ∀ e ∈ virtual, G.a e ∈ pad ∧ G.b e ∈ pad)
    (degree : ∀ x ∈ pad, 1 - δ/2 ≤ w * (G.star virtual x).card)
    (sparse : ∀ T ⊆ pad, T.card ≤ n →
      2 * w * (G.inside T ∩ virtual).card ≤ 0.1 * T.card)
    (wn : 0 ≤ w) (ds : δ ≤ 0.1) {S : Finset V}
    (mass : 2*δ ≤ ∑ x ∈ S, m x) (nn : 0 ≤ ∑ x ∈ S, m x)
    (cheap : w * (G.boundary S ∩ F).card + (∑ x ∈ S, m x) < 1)
    (few : (S ∩ pad).card ≤ n) : Disjoint S pad := by
  let T := S ∩ pad
  have within : T ⊆ pad := inter_subset_right
  have cut : G.boundary T ∩ virtual ⊆ G.boundary S ∩ F := by
    intro e he
    obtain ⟨outside,old⟩ := mem_inter.mp he
    obtain ⟨a,b⟩ := ends e old
    refine mem_inter.mpr ⟨?_,sub old⟩
    simpa only [T,Graph.boundary,mem_filter,mem_inter,a,b,and_true] using outside
  have total : (T.card : ℝ) * (1 - δ/2) ≤
      2 * w * (G.inside T ∩ virtual).card + w * (G.boundary S ∩ F).card := by
    have low := sum_le_sum (s := T) (fun x hx => degree x (within hx))
    rw [sum_const,nsmul_eq_mul,← mul_sum,← Nat.cast_sum,
      MultiTotal.Distribution.boundary_sum G virtual T,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at low
    have more := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
      (card_le_card cut)) wn
    linarith only [low,more]
  refine disjoint_left.mpr fun x hx hp => ?_
  have nonempty : T.Nonempty := ⟨x,mem_inter.mpr ⟨hx,hp⟩⟩
  by_cases one : T.card = 1
  · have empty : G.inside T = ∅ := by
      obtain ⟨y,hy⟩ := card_eq_one.mp one
      rw [hy]
      ext e
      simp only [Graph.inside,mem_filter,mem_singleton,notMem_empty,iff_false]
      exact fun h => G.ne e (h.2.1.trans h.2.2.symm)
    rw [one,Nat.cast_one,empty,empty_inter,card_empty,Nat.cast_zero] at total
    linarith only [mass,nn,total,cheap]
  · have two : (2:ℝ) ≤ T.card := by
      have pos := card_pos.mpr nonempty
      exact_mod_cast (show 2 ≤ T.card by omega)
    linarith only [two,total,sparse T within few,cheap,nn,
      mul_le_mul_of_nonneg_left ds (Nat.cast_nonneg (α := ℝ) T.card)]

end MultiTotal.Distribution
