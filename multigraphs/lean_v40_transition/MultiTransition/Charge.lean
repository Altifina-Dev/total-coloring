import MultiRestore.Outcome

/-! Charge directed erasures and the artificial names that follow
them. No representative makes a choice or needs an artificial name.
The high vertices can both make and receive choices. -/

namespace MultiTotal.Transition

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

open Restore

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {A D : Finset E} {Q : V → Finset E} {R Y : Finset V} {T : Finset (Request V E)}
    {m r : V → ℕ} {d N q μ : ℕ} {γ β : ℝ} (a : Chosen G A D R T m Q d N q μ γ)

include a

theorem group_charge (test : recv D Y ∈ T) (off : ∀ x ∈ Y, m x = 0)
    (skip : ∀ x ∈ Y, r x = 0) (bn : 0 ≤ β) (bs : β ≤ 1)
    (vol : ((recv D Y).volume G:ℝ) ≤ β*(d:ℝ)^2+d) :
    (∑ x ∈ Y, (((G.star (univ.biUnion Q) x).card:ℝ) + r x)) ≤
      groupRate d N q γ β + err d := by
  have est := erased_total a.erase Y
  rw [sum_eq_zero (fun x hx => by rw [off x hx,Nat.cast_zero] : ∀ x ∈ Y, (m x:ℝ) = 0),
    add_zero] at est
  rw [sum_add_distrib,sum_eq_zero
    (fun x hx => by rw [skip x hx,Nat.cast_zero] : ∀ x ∈ Y, (r x:ℝ) = 0),add_zero]
  exact est.trans (a.aggregate _ test β bn bs vol)

theorem high_charge (test : recv D Y ∈ T) (sub : Y ⊆ R)
    (low : ∀ x, r x ≤ (Stage.incoming G Q x \ Q x).card)
    (miss : |(∑ x ∈ Y, (m x:ℝ)) - q*((Y.card:ℝ)/((N*d:ℕ):ℝ))| ≤ 17*err d) :
    (∑ x ∈ Y, (((G.star (univ.biUnion Q) x).card:ℝ) + r x)) ≤
      2*(rate d N q μ γ*Y.card + err d) + (q*(Y.card:ℝ)/((N*d:ℕ):ℝ) + 17*err d) := by
  have pay : (∑ x ∈ Y, (r x:ℝ)) ≤ rate d N q μ γ*Y.card + err d :=
    (sum_le_sum (fun x _ => Nat.cast_le.mpr ((low x).trans
      (card_le_card sdiff_subset)))).trans (a.incoming_bound Y sub test)
  have old := (erased_total a.erase Y).trans (add_le_add (a.regular Y sub test) le_rfl)
  rw [← mul_div_assoc] at miss
  rw [sum_add_distrib]
  linarith only [old,pay,(abs_le.mp miss).2]

end
end MultiTotal.Transition
