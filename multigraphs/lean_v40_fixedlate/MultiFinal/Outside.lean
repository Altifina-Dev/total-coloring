import MultiFinal.Multiplicity

/-! No parity assumption is needed on the vertices outside the replacement groups. -/

namespace MultiTotal.FinalStep

open Finset MultiTotal.Odd
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E) (p : ℕ)
variable {Y W O U S : Finset V} {μ : ℕ}

theorem grouped (deg : ∀ x, G.deg x + 1 ≤ p) (pos : 1 ≤ μ)
    (many : p < μ * Y.card) (two : 2 ≤ Y.card)
    {x : V} (hx : x ∈ Y) (tiny : (G.deg x : ℝ) ≤ 1/(10*(μ:ℝ))*p/100) :
    (p:ℝ) ≤ phi G p Y := by
  have pm : (0:ℝ) < μ := by exact_mod_cast pos
  have cmp : (p:ℝ) < μ * (Y.card:ℝ) := by exact_mod_cast many
  have lt : 1/(10*(μ:ℝ))*p/100 < (Y.card:ℝ)/2 := by
    field_simp
    linarith only [cmp,Nat.cast_nonneg (α := ℝ) p]
  have low := slack_sum G p deg (Y.erase x)
  rw [card_erase_of_mem hx,Nat.cast_sub (by omega : 1 ≤ Y.card),Nat.cast_one] at low
  have size : (2:ℝ) ≤ Y.card := by exact_mod_cast two
  unfold phi
  rw [← add_sum_erase _ _ hx,slack]
  linarith only [lt,tiny,low,size,Nat.cast_nonneg (α := ℝ) (G.boundary Y).card]

theorem outside_bound (deg : ∀ x, G.deg x + 1 ≤ p) (pos : 1 ≤ μ)
    (thin : Bounded G μ O)
    (tiny : ∀ x ∈ O, x ∉ W → (G.deg x : ℝ) ≤ 1/(10*(μ:ℝ))*p/100)
    (middle : ∀ Y ⊆ W, Y.card < p → p < μ * Y.card → (p:ℝ) ≤ phi G p Y)
    (Y : Finset V) (sub : Y ⊆ O) (live : 1 ≤ Y.card) : (p:ℝ) ≤ phi G p Y := by
  by_cases largeY : p ≤ Y.card
  · exact large G p deg largeY
  by_cases few : μ * Y.card ≤ p
  · exact short G p (thin.mono sub) live few
  by_cases two : 2 ≤ Y.card
  · by_cases reg : Y ⊆ W
    · exact middle Y reg (lt_of_not_ge largeY) (lt_of_not_ge few)
    obtain ⟨x,hx,out⟩ := not_subset.mp reg
    exact grouped G p deg pos (lt_of_not_ge few) two hx (tiny x (sub hx) out)
  · apply (test G p live).mpr
    have le := (thin.mono sub).inside
    rw [show Y.card - 1 = 0 by omega,mul_zero] at le ⊢
    exact le

theorem isolated (big : 3 ≤ U.card)
    (outside : ∀ Y ⊆ U \ S, 1 ≤ Y.card → (p:ℝ) ≤ phi G p Y)
    {x : V} (hx : U ∩ S = {x}) (few : ((G.star (G.inside U) x).card:ℝ) ≤ p/50) :
    (p:ℝ) ≤ phi G p U := by
  have live : x ∈ U := (mem_inter.mp (show x ∈ U ∩ S from hx.symm ▸ mem_singleton_self x)).1
  have eq : U \ S = U.erase x := by
    ext v
    have test : v ∈ U ∧ v ∈ S ↔ v = x := by rw [← mem_inter,hx,mem_singleton]
    rw [mem_sdiff,mem_erase]
    tauto
  rw [eq] at outside
  have low := outside _ (Subset.refl _) (by rw [card_erase_of_mem live]; omega)
  rw [phi_eq] at low
  rw [phi_eq,← card_erase_add_one live,inside_erase_card G U x,Nat.cast_add,
    Nat.cast_one,Nat.cast_add]
  linarith only [low,few,Nat.cast_nonneg (α := ℝ) p]

end
end MultiTotal.FinalStep
