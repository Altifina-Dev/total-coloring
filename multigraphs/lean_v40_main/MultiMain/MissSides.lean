import MultiMain.MissSidesScale

/-!
## Totals on a side of an ordinary padding graph

Retain the two initial charges separately. The same test estimate then
applies to a small neighborhood and to a side of size at most 1001 Nd.
-/

namespace MultiTotal.Stage

open Finset TotalColoring.Round
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {d n N r : ℕ} {γ : ℝ} {G : Graph V E} {F : SimpleGraph V} {T : Finset (Finset V)}
    {L Z : I → Finset V} {a : I → ℝ} {U : Fin r → SimpleGraph V} {b w q l : V → ℕ}

theorem FirstOutput.test_budget (o : FirstOutput G F T L Z a U b w d N n γ)
    (s : SideScale d N γ) (np : 2 ≤ N) (gp : 0 < γ) (rd : r ≤ d)
    (steps : n ≤ 2 * ticks d + 1) (hq : ∀ x, w x ≤ q x + l x)
    (S : Finset V) (hs : S ∈ T) :
    (∑ x ∈ S, (requests U x : ℝ)) ≤ (2 + 12 / γ) / N * S.card + (d : ℝ) / N +
      (∑ x ∈ S, (q x : ℝ)) + ∑ x ∈ S, (l x : ℝ) := by
  have raw := o.miss_sum (q := fun x => q x + l x) hq S hs
  rw [mul_div_right_comm] at raw
  simp only [Nat.cast_add, sum_add_distrib] at raw
  have cost := mul_le_mul_of_nonneg_right (s.cost np gp rd steps)
    (Nat.cast_nonneg (α := ℝ) S.card)
  linarith only [raw, cost, s.error steps]

theorem SideScale.side_bound (s : SideScale d N γ) (np : 2 ≤ N) (gp : 0 < γ)
    (gu : γ ≤ 1) {m : ℕ} (size : m ≤ 1001 * (N*d)) :
    (2 + 12 / γ) / N * m + (d : ℝ) / N + 7 * ((N : ℝ) + 2) * d +
      2003 * (N : ℝ) * TotalColoring.EvenHost.scale d ≤ (7 * (N : ℝ) + 20000 / γ) * d := by
  have one : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have Np := zero_lt_one.trans_le one
  have main : (2 + 12 / γ) / N * m ≤ 1001 * (2 + 12 / γ) * d := by
    have le : (m : ℝ) ≤ 1001 * ((N : ℝ)*d) := by exact_mod_cast size
    refine (mul_le_mul_of_nonneg_left le (by positivity)).trans_eq ?_
    field_simp
  have unit := div_le_self (Nat.cast_nonneg (α := ℝ) d) one
  have ample : (d : ℝ) ≤ d / γ := (le_div_iff₀ gp).mpr
    (mul_le_of_le_one_right (Nat.cast_nonneg _) gu)
  simp only [div_eq_mul_inv] at main unit ample ⊢
  linarith only [main, unit, ample, s.sample, Nat.cast_nonneg (α := ℝ) d]

theorem FirstOutput.side_sum (o : FirstOutput G F T L Z a U b w d N n γ)
    (s : SideScale d N γ) (np : 2 ≤ N) (gp : 0 < γ) (gu : γ ≤ 1) (rd : r ≤ d)
    (steps : n ≤ 2 * ticks d + 1) (hq : ∀ x, w x ≤ q x + l x)
    (S : Finset V) (hs : S ∈ T) (size : S.card ≤ 1001 * (N*d))
    (cap : (∑ x ∈ S, (q x : ℝ)) ≤ 7 * ((N : ℝ) + 2) * d)
    (loss : (∑ x ∈ S, (l x : ℝ)) ≤ 2003 * (N : ℝ) * TotalColoring.EvenHost.scale d) :
    (∑ x ∈ S, (requests U x : ℝ)) ≤ (7 * (N : ℝ) + 20000 / γ) * d :=
  (o.test_budget s np gp rd steps hq S hs).trans
    ((add_le_add (add_le_add le_rfl cap) loss).trans (s.side_bound np gp gu size))

end
end MultiTotal.Stage
