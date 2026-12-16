import MultiMain.MissSides

/-!
## Misses in a neighborhood

The two classes of vertices outside the short targets each have a
linear budget. A separate application of the degree reserve absorbs
the error divided by θγ at the short targets.
-/

namespace MultiTotal.Stage

open Finset TotalColoring.Round TotalColoring.Split
open scoped Classical
noncomputable section

variable {d n N r : ℕ} {θ θ₁ γ η : ℝ}

structure NeighborScale (d N : ℕ) (θ γ : ℝ) : Prop extends SideScale d N γ where
  fee : 10 * err d / (θ * γ) ≤ (d : ℝ) / N

theorem neighbor_scale (N : ℕ) (θ γ : ℝ) (np : 2 ≤ N)
    (tp : 0 < θ) (gp : 0 < γ) (gu : γ ≤ 1) :
    ∃ D : ℕ, ∀ d ≥ D, NeighborScale d N θ γ := by
  have Np : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have pos : 0 < θ * γ / N := by positivity
  obtain ⟨D, large⟩ := side_scale N γ np gp gu
  obtain ⟨D', high⟩ := room 1 (θ * γ / N) zero_lt_one pos
  refine ⟨max D D', fun d hd => ?_⟩
  obtain ⟨le, big⟩ := max_le_iff.mp hd
  refine ⟨large d le, ?_⟩
  have h := high d big
  have cap := h.changes.trans h.spare
  unfold changes at cap
  have extra : 0 ≤ 200 * Real.log d ^ 2 / (1 * (θ * γ / N)) := by positivity
  have en : 0 ≤ err d := by unfold err; positivity
  have full : err d ≤ ((2 * ticks d + 1 : ℕ) : ℝ) * err d :=
    le_mul_of_one_le_left en (by exact_mod_cast (show 1 ≤ 2 * ticks d + 1 by omega))
  rw [div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div] at cap ⊢
  rw [mul_comm (d : ℝ) (θ * γ)]
  linarith only [cap, extra, en, full]

theorem NeighborScale.budget (s : NeighborScale d N θ γ)
    (tiny : 4 * θ + 13 * θ₁ < 1 / (N : ℝ)) (small : 24 * η / (θ * γ) ≤ 1 / (N : ℝ)) :
    (4 * θ + 13 * θ₁) * d + (24 * η * d + 10 * err d) / (θ * γ) ≤ 3 * ((d : ℝ) / N) := by
  have first := mul_le_mul_of_nonneg_right tiny.le (Nat.cast_nonneg (α := ℝ) d)
  have second := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) d)
  rw [add_div, mul_div_right_comm]
  rw [div_mul_eq_mul_div, one_mul] at first
  rw [div_mul_eq_mul_div 1, one_mul] at second
  linarith only [first, second, s.fee]

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Graph V E} {F : SimpleGraph V} {T : Finset (Finset V)}
    {L Z : I → Finset V} {a : I → ℝ} {U : Fin r → SimpleGraph V} {b w q l : V → ℕ}

theorem FirstOutput.neighbor_sum (o : FirstOutput G F T L Z a U b w d N n γ)
    (s : NeighborScale d N θ γ) (np : 2 ≤ N) (gp : 0 < γ) (rd : r ≤ d)
    (steps : n ≤ 2 * ticks d + 1) (hq : ∀ x, w x ≤ q x + l x)
    (S : Finset V) (hs : S ∈ T) (size : S.card ≤ d)
    (cap : (∑ x ∈ S, (q x : ℝ)) ≤ (4 * θ + 13 * θ₁) * d + (24 * η * d + 10 * err d) / (θ * γ))
    (loss : (∑ x ∈ S, (l x : ℝ)) ≤ 2 * TotalColoring.EvenHost.scale d)
    (tiny : 4 * θ + 13 * θ₁ < 1 / (N : ℝ)) (small : 24 * η / (θ * γ) ≤ 1 / (N : ℝ)) :
    (∑ x ∈ S, (requests U x : ℝ)) ≤ (20 + 30 / γ) * d / N := by
  have Np : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have lost : 2 * TotalColoring.EvenHost.scale d ≤ (d : ℝ) / N := by
    rw [le_div_iff₀ Np]
    have nn : 0 ≤ (N : ℝ) * TotalColoring.EvenHost.scale d := by
      unfold TotalColoring.EvenHost.scale
      positivity
    linarith only [s.sample, nn]
  have first := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr size)
    (show 0 ≤ (2 + 12 / γ) / N by positivity)
  have raw := o.test_budget s.toSideScale np gp rd steps hq S hs
  have total := cap.trans (s.budget tiny small)
  have last := loss.trans lost
  simp only [div_eq_mul_inv] at first raw total last ⊢
  linarith only [first, raw, total, last, show 0 ≤ (d : ℝ) * (N : ℝ)⁻¹ by positivity,
    show 0 ≤ γ⁻¹ * d * (N : ℝ)⁻¹ by positivity]

end
end MultiTotal.Stage
