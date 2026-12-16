import MultiTotalNext.PruneMove
import MultiTotalNext.ProtectSupply

/-! Move the required reserved names and test the total receipts at the
undersized parts. The initial reserve count at each high vertex is
measured before the protected names are removed. Write z = θ γ₁. -/

namespace MultiTotal.Protect

open Finset Replacements
open scoped Classical
noncomputable section

theorem select_replacements (p : ℕ) (C : ℝ) (cp : 1 ≤ C) (z : ℝ)
    (zp : 0 < z) (zs : z ≤ 1) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, 6 + 4*(Real.log d)^2 ≤ z*d/8 →
      ∀ {V E J : Type} [Fintype V] [Fintype E] [DecidableEq J]
        (G : Graph V E) (W R F : Finset E) (H L : Finset V) (f : V → ℕ),
      Disjoint W R → Disjoint H L →
      (∀ x, (G.star F x).card ≤ f x) →
      (∀ x, (f x:ℝ) ≤ 2*(Real.log d)^2) →
      (∀ x, z*d/4 - 6 ≤ ((available G R ∅ H L x).card:ℝ)) →
      ∀ (tests : Finset J) (touch : J → Finset ↥H) (w : J → V → ℝ)
        (sing : J → Prop) (m : J → ℝ),
      (∀ j ∈ tests, (touch j).card ≤ d^p) →
      (∀ i, (tests.filter fun j => i ∈ touch j).card ≤ d^p) →
      (∀ j ∈ tests, reads G (available G R F H L) (w j) (touch j)) →
      (∀ j ∈ tests, ∀ x, 0 ≤ w j x ∧ w j x ≤ 1) →
      (∀ j ∈ tests, (∑ i ∈ touch j, (f i.val:ℝ)/(z*d/8) *
        ∑ y, w j y * (G.star (available G R F H L i) y).card) ≤ m j) →
      (∀ j ∈ tests, m j ≤ if sing j then 32/z*(Real.log d)^2 else C*d) →
      ∃ A : ↥H → Finset E, Replacements G W R F H L A ∧
        ∀ j ∈ tests, ∑ y, w j y * receipts G H L A y ≤ m j + exchangeError (32/z) d (sing j) := by
  obtain ⟨D,go⟩ := replace p C cp (32/z) ((le_div_iff₀ zp).mpr (by linarith))
  refine ⟨max D 1,?_⟩
  intro d hd room V E J _ _ _ G W R F H L f dis hl hit fx split tests touch w sing m
    count affected read wt avg cap
  obtain ⟨large,dp⟩ := max_le_iff.mp hd
  have pos : 0 < (d:ℝ) := by exact_mod_cast dp
  let q (i : ↥H) := lost G W F i.val
  have le (i : ↥H) : (q i:ℝ) ≤ f i.val := by
    refine Nat.cast_le.mpr ((card_le_card ?_).trans (hit _))
    intro e he
    obtain ⟨a,b⟩ := G.mem_star.mp he
    exact G.mem_star.mpr ⟨(mem_inter.mp a).2,b⟩
  have small (i : ↥H) : q i ≤ d := by
    apply (Nat.cast_le (α := ℝ)).mp
    linarith only [le i,fx i.val,room,mul_le_mul_of_nonneg_right zs pos.le,pos]
  have coeff (j : J) (hj : j ∈ tests) (e : E) :
      0 ≤ ends G (w j) e ∧ ends G (w j) e ≤ 2 := by
    obtain ⟨a,b⟩ := wt j hj (G.a e)
    obtain ⟨a',b'⟩ := wt j hj (G.b e)
    unfold ends
    constructor <;> linarith
  have mean (j : J) (hj : j ∈ tests) :
      (∑ i ∈ touch j, (q i:ℝ)/(z*d/8) *
        ∑ e ∈ available G R F H L i, ends G (w j) e) ≤ m j := by
    refine le_trans (sum_le_sum ?_) (avg j hj)
    intro i _
    rw [endpoints]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le i) (by positivity))
      (sum_nonneg fun y _ => mul_nonneg (wt j hj y).1 (Nat.cast_nonneg _))
  obtain ⟨A,choices,ok⟩ := go d large (available G R F H L) q (z*d/8) (by positivity)
    (fun x => supply x (hit _) (fx _) room (split x)) small tests touch (fun j _ => ends G (w j))
    sing m count (fun i => by
      convert affected i using 1
      apply congrArg Finset.card
      ext j
      simp) (fun j hj _ _ => coeff j hj) mean cap
  refine ⟨A,⟨dis,hl,choices⟩,fun j hj => ?_⟩
  have sub := reads_sub _ _ _ _ (read j hj) (T := A) (fun i => (choices i).1)
  have bound := ok j hj
  rw [tally _ _ _ _ sub] at bound
  refine le_trans (sum_le_sum ?_) bound
  intro y _
  apply mul_le_mul_of_nonneg_left _ (wt j hj y).1
  apply Nat.cast_le.mpr
  unfold receipts
  split
  · exact star_charge _
  · exact Nat.zero_le _

end
end MultiTotal.Protect
