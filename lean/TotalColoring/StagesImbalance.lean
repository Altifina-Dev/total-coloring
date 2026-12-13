import TotalColoring.StagesOriginal
import TotalColoring.StagesImbalanceScale

/-! Section 5. Take the difference of the two centered side sums.
The total cost on the union of the sides bounds its contribution to
this difference, even when all of it falls on just one side. -/

namespace TotalColoring.Stages

open Finset Split Round Restore

theorem Original.side_difference {V K : Type} [Fintype V] [DecidableEq V]
    {G R : SimpleGraph V} [DecidableRel G.Adj] {T A : Finset (Finset V)}
    {Y Z U : K → Finset V} {X : V → Finset V} {r N n d : ℕ} {γ L : ℝ}
    {J : Fin r → SimpleGraph V} {a w : V → ℕ}
    (o : Original G R T A Y Z U X J a w d N n γ L) (k : K)
    (sep : Disjoint (Y k) (Z k)) (left : Y k ∈ A) (right : Z k ∈ A)
    (both : Y k ∪ Z k ∈ T) :
    |(∑ x ∈ Y k, (requests J x : ℝ)) - (∑ x ∈ Z k, (requests J x : ℝ))| ≤
      2 * (r * |(Y k).card / (N : ℝ) - (Z k).card / (N : ℝ)|) +
      r * (2 * ((arcs (U k) X).card / (N : ℝ)) / (γ * d / 3)) +
      n * (34 * err d + toll (U k) d (γ*d/3)) + 2003 * L * eighth d := by
  have y := o.near _ left
  have z := o.near _ right
  have stage := o.block k
  have odds := o.sample _ both
  let δ := (Y k).card / (N : ℝ) - (Z k).card / (N : ℝ)
  have low := mul_le_mul_of_nonneg_left (neg_le_abs δ) (Nat.cast_nonneg (α := ℝ) r)
  have high := mul_le_mul_of_nonneg_left (le_abs_self δ) (Nat.cast_nonneg (α := ℝ) r)
  have nn (S : Finset V) (f : V → ℕ) : 0 ≤ ∑ x ∈ S, (f x : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [sum_union sep, slope] at stage
  rw [sum_union sep] at odds
  simp only [abs_le, sum_sub_distrib] at y z ⊢
  unfold δ at low high
  constructor
  · linarith only [y.1, z.2, stage, odds, low, nn (Y k) a, nn (Y k) w]
  · linarith only [y.2, z.1, stage, odds, high, nn (Z k) a, nn (Z k) w]

theorem imbalance (L γ s : ℝ) (lp : 1 ≤ L) (gp : 0 < γ) (gl : γ ≤ 1) (sp : 0 < s) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V K : Type} [Fintype V] [DecidableEq V]
      {G R : SimpleGraph V} [DecidableRel G.Adj] {T A : Finset (Finset V)}
      {Y Z U : K → Finset V} {X : V → Finset V} {r N n : ℕ}
      {J : Fin r → SimpleGraph V} {a w : V → ℕ},
      Original G R T A Y Z U X J a w d N n γ L →
      (n : ℝ) ≤ 3 * (Real.log d) ^ 6 → r ≤ d → d ≤ N →
      L * d / 2 ≤ (N : ℝ) → (N : ℝ) ≤ L * d → ∀ k : K,
      Disjoint (Y k) (Z k) → Y k ∈ A → Z k ∈ A → Y k ∪ Z k ∈ T →
      (U k).card ≤ 1001 * N → |((Y k).card : ℝ) - (Z k).card| ≤ L / s * d + 2 →
      ((arcs (U k) X).card : ℝ) ≤ L / s * (d : ℝ)^2 + d →
      |(∑ x ∈ Y k, (requests J x : ℝ)) - (∑ x ∈ Z k, (requests J x : ℝ))| ≤
        16 * d / (γ * s) + (d : ℝ) ^ ((9 : ℝ) / 10) := by
  obtain ⟨D, ready⟩ := imbalance_scale L γ lp gp
  refine ⟨D, ?_⟩
  intro d hd V K _ _ G R _ T A Y Z U X r N n J a w o stages rd dn lo hi k
    sep left right both size diff cap
  obtain ⟨dp, small⟩ := ready d hd
  have main := imbalance_main gp gl sp dp (Nat.cast_nonneg r) (Nat.cast_le.mpr rd)
    (Nat.cast_le.mpr dn) lo diff cap
  have sz : ((U k).card : ℝ) ≤ 1001 * N := by exact_mod_cast size
  have rest := small n stages (U k) (sz.trans (mul_le_mul_of_nonneg_left hi (by norm_num)))
  refine (o.side_difference k sep left right both).trans ?_
  linarith only [main, rest]

end TotalColoring.Stages
