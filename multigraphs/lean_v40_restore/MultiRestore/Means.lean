import MultiRestore.Data

/-! Regular vertices use multiplicity tests. At representatives
the small current degree alone is enough for the single-vertex
estimate. All larger tests use a common bound for the mean. -/

namespace MultiTotal.Restore

open Finset Stage TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V]
variable [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {R : Finset V} {T : Finset (Request V E)} {A D : Finset E}
    {d N q μ g p : ℕ} {γ : ℝ} {m : V → ℕ}

variable (s : Scale d N q μ g p γ) (f : Family G D R T d N μ g p)
    (a : Demand G R T m d N q)
    {S : V → Finset E} (inc : ∀ x, ∀ e ∈ S x, G.Inc x e)

include s f a inc

theorem regular_mean (Y : Finset V) (ys : Y ⊆ R) (hit : recv D Y ∈ T) :
    expected S m (3*(g:ℝ)/4) (enter G D Y) ≤ rate d N q μ γ * Y.card := by
  have bound : ((recv D Y).volume G:ℝ) ≤ d*(Y.card:ℝ) := by
    have le : (recv D Y).volume G ≤ d*Y.card := by
      change (∑ y ∈ Y, (G.star D y).card) ≤ _
      refine (sum_le_sum (fun y _ => f.deg y)).trans ?_
      rw [sum_const,smul_eq_mul,mul_comm]
    exact_mod_cast le
  have en : 0 ≤ err d := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact (tests_mean G R T s.dp f.deg inc a.off (by positivity) (by positivity) s.pos a.miss
    (recv D Y) hit (Subset.refl _) bound (incoming_mult G D Y R ys f.mult)).trans
      (regular_rate q μ s.dp s.np s.gp s.low _)

theorem aggregate_mean (J : Request V E) (hj : J ∈ T) {β : ℝ} (bn : 0 ≤ β) (bs : β ≤ 1)
    (vol : (J.volume G : ℝ) ≤ β*(d:ℝ)^2+d) :
    expected S m (3*(g:ℝ)/4) (J.event G) ≤ groupRate d N q γ β := by
  have en : 0 ≤ err d := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact (tests_mean G R T s.dp f.deg inc a.off (by positivity) (by positivity) s.pos a.miss
    J hj (f.names J hj) vol (fun x _ => J.weight_le G (f.names J hj) f.deg x)).trans
    (group_rate s.dp s.np s.gp s.qd s.low bn bs)

theorem point_mean (x : V) :
    expected S m (3*(g:ℝ)/4) (enter G D {x}) ≤ err d := by
  by_cases hx : x ∈ R
  · have one : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from s.dp)
    have h := regular_mean s f a inc {x} (singleton_subset_iff.mpr hx) (f.single x)
    rw [card_singleton,Nat.cast_one,mul_one] at h
    exact h.trans (s.small.trans (Real.one_le_rpow one (by norm_num)))
  · have h := enter_mean D {x} inc (m := m) s.pos
    rw [sum_singleton] at h
    refine h.trans ((div_le_iff₀ s.pos).mpr ?_)
    apply (sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right (a.point y)
      (Nat.cast_nonneg (α := ℝ) (toward G D y x).card))).trans
    rw [← mul_sum,← Nat.cast_sum,toward_volume]
    rw [mul_comm 18, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [f.reps x hx,Nat.cast_nonneg (α := ℝ) g])
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem common_cap (J : Request V E) (hj : J ∈ T) :
    expected S m (3*(g:ℝ)/4) (J.event G) ≤ ceiling N γ*d := by
  have gp := s.gp
  rcases f.kind J hj with ⟨Y,ys,rfl,size⟩ | vol
  · apply (regular_mean s f a inc Y ys hj).trans
    have low : 2002*(N:ℝ) ≤ ceiling N γ := by
      unfold ceiling
      linarith only [show 0 ≤ 159/γ by positivity]
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) s.small).trans
      ((by exact_mod_cast size : (Y.card:ℝ) ≤ 2002*(N:ℝ)*d).trans
        (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg _)))
  · have cost := aggregate_mean s f a inc J hj (β := 1) zero_le_one le_rfl (by rwa [one_mul])
    refine (cost.trans (group_cap s.dp s.np s.gp s.qd le_rfl)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold ceiling
    linarith only [Nat.cast_nonneg (α := ℝ) N]

end
end MultiTotal.Restore
