import MultiResidual.Growth
import MultiOdd.Away
import MultiGrouped.Core
import MultiTotalNext.FirstLinks

/-! Count incidences entering one core from an exterior vertex.
For a core above the labeling threshold we add at most two class
errors. Below the threshold the entire original count suffices. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Filter Division
open scoped Classical
noncomputable section

theorem exterior_scale (p : ℕ) {θ₁ z : ℝ} (tp : 0 < θ₁) (zp : 0 < z) :
    ∀ᶠ d : ℕ in atTop, 2*(a₁ p z+5) + 2 + 2*(d:ℝ)^((7:ℝ)/8) ≤ θ₁*(20*z)*d/40 := by
  have pos : 0 < θ₁*(20*z)/80 := by positivity
  filter_upwards [Residual.linear_budget (2*(a₁ p z+5)+2) pos,
    Transition.fixed_cost (a := 7/8) (b := 1) (C := 2)
      (by norm_num) (by norm_num) pos] with d fixed power
  rw [Real.rpow_one] at power
  linarith only [fixed,power]

theorem exterior_number {a b c w p k d γ θ₁ loss : ℝ}
    (an : 0 ≤ a) (dp : 0 < d) (kn : 0 ≤ k) (gp : 0 < γ) (tp : 0 < θ₁) (tl : θ₁ ≤ 1)
    (near : γ*d/4 - 1 ≤ k) (size : p ≤ 2*γ*d)
    (scale : 2*a + 2 + loss ≤ θ₁*γ*d/40)
    (few : w ≤ (1-θ₁/2)*d) (core : c ≤ k/d*w + 2*a ∨ c < θ₁*γ*d/100)
    (total : k-1 ≤ c + b + loss) :
    θ₁*p/20 ≤ b := by
  have diff : θ₁*γ*d/8 - 1 - 2*a ≤ k-c := by
    rcases core with heavy | light
    · have maxin := mul_le_mul_of_nonneg_left few (div_nonneg kn dp.le)
      rw [mul_left_comm,div_mul_cancel₀ _ dp.ne'] at maxin
      linarith only [heavy,maxin,mul_le_mul_of_nonneg_left near tp.le,tl]
    · have nonneg := mul_nonneg gp.le dp.le
      linarith only [near,light,an,nonneg,mul_le_mul_of_nonneg_right tl nonneg]
  linarith only [diff,total,scale,mul_le_mul_of_nonneg_left size tp.le]

variable {V E I W F : Type}

private theorem edgeTo_add [Fintype E] [DecidableEq V] (G : Graph V E)
    {S T : Finset V} (dis : Disjoint S T) (x : V) :
    G.edgeTo (S ∪ T) x = G.edgeTo S x + G.edgeTo T x := sum_union dis

private theorem mem_away [Fintype F] {M : Graph W F} {S : Finset W} {x : W} {e : F}
    (out : x ∉ S) (inc : M.Inc x e) (other : M.other x e ∉ S) :
    e ∈ Odd.away M S x := by
  rw [Odd.away,M.mem_star,and_iff_left inc,mem_filter,and_iff_right (mem_univ _)]
  unfold Graph.other at other
  split at other <;> grind [Graph.Inc]

theorem exterior_core [Fintype E] [DecidableEq V] (P : Parts I V)
    (G : Graph V E) (i : I) (x : V)
    (c : Finset V → ℝ) {a q t : ℝ} (an : 0 ≤ a)
    (add : ∀ A B, c (A ∪ B) ≤ c A + c B)
    (raw : ∀ j, c (P.part j) ≤ G.edgeTo (P.part j) x)
    (split : ∀ j, t ≤ G.edgeTo (P.part j ∪ P.part (P.opposite j)) x →
      |c (P.part j) - q*G.edgeTo (P.part j) x| ≤ a) :
    c (P.part i ∪ P.part (P.opposite i)) ≤
      q*G.edgeTo (P.part i ∪ P.part (P.opposite i)) x + 2*a ∨
    c (P.part i ∪ P.part (P.opposite i)) < t := by
  by_cases heavy : t ≤ G.edgeTo (P.part i ∪ P.part (P.opposite i)) x
  · left
    have a₀ := (abs_le.mp (split i heavy)).2
    by_cases same : P.opposite i = i
    · rw [same,union_idempotent]
      linarith only [a₀,an]
    have peer : t ≤ G.edgeTo (P.part (P.opposite i) ∪ P.part (P.opposite (P.opposite i))) x := by
      rw [P.inv,union_comm]
      exact heavy
    rw [edgeTo_add G (P.disjoint _ _ (Ne.symm same))]
    refine (add _ _).trans ?_
    linarith only [a₀,(abs_le.mp (split (P.opposite i) peer)).2]
  · right
    refine lt_of_le_of_lt ?_ (lt_of_not_ge heavy)
    by_cases same : P.opposite i = i
    · rw [same,union_idempotent]
      exact raw i
    rw [edgeTo_add G (P.disjoint _ _ (Ne.symm same))]
    exact (add _ _).trans (add_le_add (raw i) (raw (P.opposite i)))

variable [DecidableEq V] [DecidableEq W] [DecidableEq F] (M : Graph W F)
    (R : Finset F) (v : V ↪ W) (x : V)

omit [DecidableEq F] in
def entering (S : Finset V) : ℝ :=
  (((M.star R (v x)).filter fun e => M.other (v x) e ∈ S.map v).card:ℝ)

theorem entering_union (A B : Finset V) :
    entering M R v x (A ∪ B) ≤ entering M R v x A + entering M R v x B := by
  unfold entering
  rw [← Nat.cast_add,Nat.cast_le]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro e he
  rw [mem_filter,map_union,mem_union] at he
  exact mem_union.mpr (he.2.imp (fun h => mem_filter.mpr ⟨he.1,h⟩)
    (fun h => mem_filter.mpr ⟨he.1,h⟩))

omit [DecidableEq V] in
theorem away_cover [Fintype F] (D : Finset F) (S : Finset V) (out : x ∉ S) :
    ((M.star (R ∩ D) (v x)).card:ℝ) ≤ entering M R v x S +
      ((Odd.away M (S.map v) (v x) ∩ D).card:ℝ) := by
  unfold entering
  rw [← Nat.cast_add,Nat.cast_le]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro e he
  obtain ⟨mem,inc⟩ := M.mem_star.mp he
  obtain ⟨res,left⟩ := mem_inter.mp mem
  by_cases hit : M.other (v x) e ∈ S.map v
  · exact mem_union_left _ (mem_filter.mpr ⟨M.mem_star.mpr ⟨res,inc⟩,hit⟩)
  have off : v x ∉ S.map v := by rw [Finset.mem_map']; exact out
  exact mem_union_right _ (mem_inter.mpr ⟨mem_away off inc hit,left⟩)

end
end MultiTotal.Contacts
