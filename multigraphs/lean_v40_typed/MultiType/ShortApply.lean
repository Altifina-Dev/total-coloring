import MultiType.Short
import MultiType.ShortOrder
import MultiType.ShortPairs

/-! The numerical margins for an ordinary core below the palette size.
Use the prescribed number of nonedges and the bounds on banned
colors to obtain an assignment with at most two vertices per color. -/

namespace MultiTotal.Slots

open Finset
open scoped Classical

variable {V E C : Type} {d n N : ℕ} {a ρ : ℝ}

theorem short_floor {m : ℕ} (low : (1/2+1.5*ρ)*d ≤ (m:ℝ)) (small : m < d+2)
    (rp : 0 < ρ) (rl : ρ ≤ 1/100) (large : 100 ≤ (d:ℝ)*ρ)
    (an : 0 ≤ a) (tiny : 2000*((N:ℝ)+3)*a ≤ ρ) :
    let t := ⌊ρ*d/5⌋₊
    4*(t:ℝ)*m ≤ 2*ρ*d^2 ∧ 200*((N:ℝ)+2)*a*d ≤ t ∧
      d+2 ≤ 2*(m-t) ∧ 4*a*d + (d:ℝ)/100 ≤ ((m-t:ℕ):ℝ) ∧
      (1/2+ρ/10)*d ≤ ((m-t:ℕ):ℝ) ∧ ((m-t:ℕ):ℝ) ≤ (1-ρ/10)*d := by
  intro t
  have dn := Nat.cast_nonneg (α := ℝ) d
  have high : (m:ℝ) < d+2 := by exact_mod_cast small
  have top : (t:ℝ) ≤ ρ*d/5 := Nat.floor_le (by positivity)
  have bottom : ρ*d/5 < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have le : t ≤ m := (Nat.cast_le (α := ℝ)).mp (by linarith only [low,top,dn,large])
  have lower : (1/2+ρ/10)*d ≤ ((m-t:ℕ):ℝ) := by
    rw [Nat.cast_sub le]
    linarith only [low,top,large]
  have upper : ((m-t:ℕ):ℝ) ≤ (1-ρ/10)*d := by
    rw [Nat.cast_sub le]
    linarith only [high,bottom,large]
  have price := mul_le_mul_of_nonneg_right tiny dn
  have nonneg := mul_nonneg an dn
  have dd : (m:ℝ) ≤ 2*d := by
    linarith only [high,large,mul_le_mul_of_nonneg_left rl dn]
  refine ⟨?_,?_,?_,?_,lower,upper⟩
  · have cost := mul_le_mul top dd (Nat.cast_nonneg m) (by positivity)
    linarith only [cost,mul_nonneg rp.le (sq_nonneg (d:ℝ))]
  · linarith only [price,nonneg,bottom,large]
  · exact_mod_cast (show (d:ℝ)+2 ≤ 2*((m-t:ℕ):ℝ) by linarith only [lower,large])
  · linarith only [lower,price,large,dn,nonneg,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) nonneg]

theorem short_apply [Fintype V] [Fintype E] [Fintype C] [DecidableEq C]
    (G : Graph V E) [DecidableRel G.underlying.Adj]
    (S : Finset V) (bad : V → Finset C) (h : C → ℕ) (F : Finset C)
    (card : Fintype.card C = d+2) (mu : G.mu ≤ 2)
    (low : ∀ x ∈ S, (1-1/(n:ℝ))*d ≤ G.edgeTo S x)
    (gaps : 2*ρ*d^2 < ((G.gaps S S).card:ℝ)) (small : S.card < d+2)
    (np : 1/(n:ℝ) ≤ ρ/400) (rp : 0 < ρ) (rl : ρ ≤ 1/100)
    (large : 100 ≤ (d:ℝ)*ρ) (an : 0 ≤ a) (tiny : 2000*((N:ℝ)+3)*a ≤ ρ)
    (few : (F.card:ℝ) ≤ 200*((N:ℝ)+2)*a*d)
    (col : ∀ c ∉ F, ((S.filter fun x => c ∈ bad x).card:ℝ) ≤ d/100)
    (row : ∀ x ∈ S, ((bad x).card:ℝ) ≤ 2*a*d) :
    ∃ f : V → C, (∀ x ∈ S, f x ∉ bad x) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.underlying.Adj x y → f x ≠ f y) ∧
      (∀ c, (S.filter fun x => f x = c).card ≤ 2) ∧
      (Ordinary.columns S.card (fun c => h c + (S.filter fun x => f x = c).card)).card ≤
        S.card := by
  have big : 100 ≤ d := by
    exact_mod_cast (show (100:ℝ) ≤ d by
      linarith only [large,mul_le_mul_of_nonneg_left rl (Nat.cast_nonneg (α := ℝ) d)])
  have lower := short_order G S mu low gaps small big np
  let t := ⌊ρ*d/5⌋₊
  obtain ⟨cost,price,enough,room,_,_⟩ := short_floor lower small rp rl large an tiny
  have many : 4*t*S.card < (G.gaps S S).card := by exact_mod_cast cost.trans_lt gaps
  obtain ⟨M,eq,inside⟩ := ordinary_pairs G S many
  refine short G.underlying S bad h M F (d := d) (b := 4*a*d) inside
    (by rwa [card]) (by rw [card,eq]; exact enough) ?_ col ?_ (by rw [eq]; exact room)
  · rw [eq]
    exact Nat.cast_le.mp (few.trans price)
  · intro x hx
    linarith only [row x hx]

end MultiTotal.Slots
