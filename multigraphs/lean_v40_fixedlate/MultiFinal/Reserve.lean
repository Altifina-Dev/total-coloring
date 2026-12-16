import MultiOdd.Outside
import MultiSurvive.Loss

/-!
# The regular vertices in the proof of Lemma 14.8

On sets of intermediate size the reserve pays for the cut. In the
sum of reserve degrees subtract twice the internal edge count. All
remaining incidences are distinct crossing edges, and each counts
towards the potential.
-/

namespace MultiTotal.FinalStep

open Finset Filter MultiTotal.Odd
open scoped Classical

variable {V E : Type} [Fintype E] (G : Graph V E) (p : ℕ)
    (W : Finset V) (R : Finset E) {μ D : ℕ} {d₀ β γ : ℝ}

theorem reserve_lower {a b : ℝ}
    (compensation : ∀ x ∈ W, a ≤ slack G p x + (G.star R x).card)
    (gap : ∀ Y ⊆ W, Y.card < p → 2*((G.inside Y ∩ R).card : ℝ) ≤ b*Y.card)
    (Y : Finset V) (sub : Y ⊆ W) (few : Y.card < p) :
    (a-b)*Y.card ≤ phi G p Y := by
  have deg := sum_le_sum (s := Y) fun x hx => compensation x (sub hx)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← Nat.cast_sum,sum_reserve,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at deg
  have cut : ((G.boundary Y ∩ R).card : ℝ) ≤ (G.boundary Y).card :=
    Nat.cast_le.mpr (card_le_card inter_subset_left)
  unfold phi
  linarith only [deg,cut,gap Y sub few]

theorem reserve_test {a b : ℝ}
    (compensation : ∀ x ∈ W, a ≤ slack G p x + (G.star R x).card)
    (gap : ∀ Y ⊆ W, Y.card < p → 2*((G.inside Y ∩ R).card : ℝ) ≤ b*Y.card)
    (scale : (μ : ℝ) ≤ a-b)
    (Y : Finset V) (sub : Y ⊆ W) (few : Y.card < p) (many : p < μ*Y.card) :
    (p : ℝ) ≤ phi G p Y := by
  have paid : (p : ℝ) ≤ μ*(Y.card : ℝ) := by exact_mod_cast many.le
  exact paid.trans ((mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg _)).trans
    (reserve_lower G p W R compensation gap Y sub few))

theorem reserve_middle
    (compensation : ∀ x ∈ W, d₀ - 7*(D : ℝ)^((7:ℝ)/8) ≤ slack G p x + (G.star R x).card)
    (gap : ∀ Y ⊆ W, Y.card < p →
      2*((G.inside Y ∩ R).card : ℝ) ≤ (d₀ - β*d₀/8 + 2)*Y.card)
    (scale : (μ : ℝ) ≤ β*d₀/8 - 2 - 7*(D : ℝ)^((7:ℝ)/8))
    (Y : Finset V) (sub : Y ⊆ W) (few : Y.card < p) (many : p < μ*Y.card) :
    (p : ℝ) ≤ phi G p Y :=
  reserve_test G p W R compensation gap (by linarith only [scale]) Y sub few many

/-- The rounding in Proposition 14.3 and the full power loss in
Lemma 14.8 hold with one threshold, uniform in the reserve degree. -/
theorem reserve_threshold (μ : ℕ) (bp : 0 < β) (gp : 0 < γ) :
    ∀ᶠ D : ℕ in atTop,
      (∀ d₀ : ℝ, |d₀ - (γ/4)*D| ≤ 1 → γ*D/5 ≤ d₀) ∧
      (μ : ℝ) ≤ β*γ*D/50 ∧
      ∀ d₀ : ℝ, γ*D/5 ≤ d₀ → β*γ*D/50 ≤ β*d₀/8 - 2 - 7*(D : ℝ)^((7:ℝ)/8) := by
  obtain ⟨A,big⟩ := exists_nat_ge (20/γ)
  obtain ⟨B,high⟩ := exists_nat_ge (50*(μ:ℝ)/(β*γ))
  filter_upwards [Stage.survival_scale (show 0 < β/12 by positivity) gp,
    eventually_ge_atTop A,eventually_ge_atTop B] with D power ha hb
  have large := (div_le_iff₀ gp).mp (big.trans (Nat.cast_le.mpr ha))
  have enough := (div_le_iff₀ (mul_pos bp gp)).mp (high.trans (Nat.cast_le.mpr hb))
  refine ⟨fun d₀ near => ?_,?_,fun d₀ low => ?_⟩
  · linarith only [large,(abs_le.mp near).1]
  · linarith only [enough]
  · linarith only [power.1,power.2,mul_le_mul_of_nonneg_left low bp.le]

theorem reserve_scale (μ : ℕ) (bp : 0 < β) (gp : 0 < γ) :
    ∀ᶠ D : ℕ in atTop, ∀ d₀ : ℝ, γ*D/5 ≤ d₀ →
      (μ : ℝ) ≤ β*d₀/8 - 2 - 7*(D : ℝ)^((7:ℝ)/8) := by
  filter_upwards [reserve_threshold μ bp gp] with D h
  exact fun d₀ low => h.2.1.trans (h.2.2 d₀ low)

end MultiTotal.FinalStep
