import MultiShortcut.Data
import MultiWalk.Test

/-! The neighborhood estimate is used only on the support of
the actual reserve, with one contribution per edge name. -/

namespace MultiTotal.Shortcut

open Finset Matrix TotalColoring.StoppedWalk Walk
open scoped Classical
noncomputable section

theorem row_scale {μ γ u l d N : ℝ} (mp : 1 ≤ μ) (gp : 0 < γ) (gl : γ ≤ 1)
    (lp : 0 < l) (dp : 0 < d) (big : 1000*μ*(1+l)/γ^2 ≤ N) (base : γ*d/5 ≤ u) :
    (γ/μ/100+l)*(μ/u*((100+100/γ)*d/N)) ≤ 1 := by
  have pos : 0 < μ := by linarith only [mp]
  have np := lt_of_lt_of_le (by positivity : 0 < 1000*μ*(1+l)/γ^2) big
  have up : 0 < u := lt_of_lt_of_le (by positivity) base
  have a : γ/μ/100 ≤ 1 := by rw [div_le_iff₀ (by norm_num),div_le_iff₀ pos]; linarith only [gl,mp]
  have b : 100+100/γ ≤ 200/γ := by
    rw [← le_sub_iff_add_le,← sub_div,le_div_iff₀ gp]
    linarith only [gl]
  refine (mul_le_mul (add_le_add a (le_refl l))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right b dp.le) np.le) (div_nonneg pos.le up.le))
    (by positivity) (by positivity)).trans ?_
  have q := mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos gp 2)).mp big) dp.le
  have r := mul_le_mul_of_nonneg_left base (show 0 ≤ N*γ by positivity)
  field_simp
  linarith only [q,r]

namespace Data

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {A B : I → Finset V} {S : Finset V}
    {γ u L N l : ℝ} {μ d h : ℕ} (p : Data G R A B S d γ u L μ)

local notation "Q" => reserve A B (actual G R u)
local notation "g" => (γ/(μ:ℝ))

include p

theorem one_step (m : V → ℕ) {c : ℝ} (x : V)
    (near : ∃ T : Finset V, T ⊆ S ∧ (∀ y ∈ S, actual G R u x y ≠ 0 → y ∈ T) ∧
      (∑ y ∈ T, (m y:ℝ)) ≤ c) :
    (∑ y ∈ S, (Q) x y * (m y:ℝ)) ≤ μ/u*c := by
  obtain ⟨T,sub,cover,test⟩ := near
  have same (y : V) (hy : y ∈ S) : (Q) x y = actual G R u x y := by
    rw [p.rows.1.flip,reserve_live A B S _ p.zones hy,p.base_kernel.flip]
  calc
    _ = ∑ y ∈ T, (Q) x y * (m y:ℝ) := by
      symm
      refine sum_subset sub ?_
      intro y hy miss
      have off : actual G R u x y = 0 := by_contra fun ne => miss (cover y hy ne)
      rw [same y hy,off,zero_mul]
    _ ≤ ∑ y ∈ T, (μ:ℝ)/u * (m y:ℝ) := by
      refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [same y (sub hy)]
      exact actual_cap_of G R p.up.le p.mult x y
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left test (div_nonneg (Nat.cast_nonneg _) p.up.le)

theorem weight_test (m : V → ℕ) (E₀ : V → Option I)
    (lp : 0 < l) (hp : 0 < h) (big : 1000*μ*(1+l)/γ^2 ≤ N)
    (ret : ∀ x ∈ S, E₀ x = none → ((Q) ^ (2*h)) x x ≤ 1/(l*d))
    (near : ∀ x, ∃ T : Finset V, T ⊆ S ∧ (∀ y ∈ S, actual G R u x y ≠ 0 → y ∈ T) ∧
      (∑ y ∈ T, (m y:ℝ)) ≤ (100+100/γ)*d/N)
    (exceptional : ∀ i, ∑ y ∈ S.filter (fun y => E₀ y = some i), (m y:ℝ) ≤ d) :
    Graph.WeightTest S (importance (Q) E₀ d h g l) m d := by
  have mp : (1:ℝ) ≤ μ := by exact_mod_cast p.mp
  have gp := p.gp
  have up := p.up
  have pos := Nat.cast_pos (α := ℝ) |>.mpr p.mp
  have np := lt_of_lt_of_le (by positivity : 0 < 1000*μ*(1+l)/γ^2) big
  have budget := row_scale mp p.gp p.gl lp p.dp big p.base
  refine balance_test p.rows.1 m (Nat.cast_pos.mp p.dp) (div_pos gp pos) lp hp
    ?_ ret (by positivity) budget (fun x => p.one_step m x (near x)) exceptional
  intro x y
  have dp := p.dp
  exact (p.cap x y).trans_eq (by field_simp)

end Data
end
end MultiTotal.Shortcut
