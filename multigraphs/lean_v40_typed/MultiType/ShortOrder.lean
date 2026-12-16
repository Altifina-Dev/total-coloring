import MultiTotalNext.FirstShort

/-! A short ordinary part with many absent pairs has more than
half the palette size in vertices, up to an explicit linear margin.
We count ordered pairs and use multiplicity two at each adjacency. -/

namespace MultiTotal.Slots

open Finset TotalColoring.Extraction
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj]

theorem short_order (S : Finset V) {D n : ℕ} {ρ : ℝ} (mu : G.mu ≤ 2)
    (low : ∀ x ∈ S, (1-1/(n:ℝ))*D ≤ G.edgeTo S x)
    (gaps : 2*ρ*D^2 < ((G.gaps S S).card:ℝ))
    (small : S.card < D+2) (big : 100 ≤ D) (np : 1/(n:ℝ) ≤ ρ/400) :
    (1/2+1.5*ρ)*D ≤ (S.card:ℝ) := by
  let R (x : V) := S.filter fun y => x ≠ y ∧ ¬G.underlying.Adj x y
  have count : (∑ x ∈ S, (R x).card) = (G.gaps S S).card := by
    simp only [R,Graph.gaps,card_filter,sum_product]
  have point (x) (hx : x ∈ S) :
      (1-1/(n:ℝ))*D + 2*(R x).card ≤ 2*(S.card:ℝ) := by
    have sub : R x ⊆ S.filter (fun y => ¬G.underlying.Adj x y) :=
      fun _ hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.2⟩
    have gap : degreeTo G.underlying S x + (R x).card ≤ (S.card:ℝ) := by
      unfold degreeTo
      exact_mod_cast (Nat.add_le_add_left (card_le_card sub) _).trans_eq
        (card_filter_add_card_filter_not (s := S) (G.underlying.Adj x))
    have cap := (low x hx).trans (G.edgeTo_le_multiple mu S x)
    rw [Nat.cast_ofNat] at cap
    linarith only [cap,gap]
  have total := sum_le_sum (s := S) point
  rw [sum_add_distrib,sum_const,sum_const,← mul_sum,← Nat.cast_sum,count,
    nsmul_eq_mul,nsmul_eq_mul] at total
  have rn : 0 ≤ ρ := by linarith only [np,show (0:ℝ) ≤ 1/n by positivity]
  have dn := Nat.cast_nonneg (α := ℝ) D
  have order : (S.card:ℝ) ≤ 1.02*D := by
    have max : (S.card:ℝ) < D+2 := by exact_mod_cast small
    linarith only [max,show (100:ℝ) ≤ D by exact_mod_cast big]
  have pos : 0 < (S.card:ℝ) := by
    by_contra! no
    have empty : S = ∅ := card_eq_zero.mp (by exact_mod_cast (le_antisymm no (Nat.cast_nonneg _)))
    simp [empty,Graph.gaps] at gaps
    exact (by positivity : 0 ≤ 2*ρ*(D:ℝ)^2).not_gt gaps
  apply le_of_mul_le_mul_right _ pos
  linarith only [total,gaps,mul_le_mul_of_nonneg_right np (mul_nonneg dn pos.le),
    mul_le_mul_of_nonneg_left order (mul_nonneg rn dn),
    mul_nonneg rn (sq_nonneg (D:ℝ))]

end MultiTotal.Slots
