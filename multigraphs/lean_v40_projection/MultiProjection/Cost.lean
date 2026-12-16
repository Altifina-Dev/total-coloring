import MultiSwitch.Balance
import MultiRestore.Rates

/-! Charges for the removal of artificial edges over a sequence
of stages. The terms linear in the width use the actual number
of matchings, including those of the final partial stage. -/

namespace MultiTotal.Projection

open TotalColoring.Split
noncomputable section

def regularCost (d N μ t s y : ℕ) (δ : ℝ) :=
  s*(18*err d) + 3*((t:ℝ)/N + s*((μ:ℝ)+1)*(17*err d))/(δ*d)*y

def sideCost (d t s : ℕ) (δ β : ℝ) :=
  s*(34*err d) + t*β/δ + s*(350*err d/δ)

variable {d N μ t q s y : ℕ} {δ β : ℝ}

theorem regular_last (dn : 0 ≤ δ) : 17*err d ≤ regularCost d N μ t 1 y δ := by
  unfold regularCost
  rw [Nat.cast_one,one_mul]
  refine le_trans ?_ (le_add_of_nonneg_right (by unfold err; positivity))
  exact mul_le_mul_of_nonneg_right (by norm_num) (by unfold err; positivity)

theorem side_last (dn : 0 ≤ δ) (bn : 0 ≤ β) : 34*err d ≤ sideCost d t 1 δ β := by
  unfold sideCost
  rw [Nat.cast_one,one_mul,one_mul]
  exact (le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by unfold err; positivity))

theorem regular_add (sub : q ≤ t) :
    17*err d + regularCost d N μ (t-q) s y δ +
      (Restore.rate d N q μ δ*y + err d) = regularCost d N μ t (s+1) y δ := by
  unfold regularCost Restore.rate
  rw [Nat.cast_sub sub,Nat.cast_add,Nat.cast_one]
  ring

theorem side_add (sub : q ≤ t) :
    34*err d + sideCost d (t-q) s δ β +
      Switch.unmatched d q δ β = sideCost d t (s+1) δ β := by
  unfold sideCost Switch.unmatched
  rw [Nat.cast_sub sub,Nat.cast_add,Nat.cast_one]
  ring

theorem mass_add (sub : q ≤ t) {a c u v : ℝ}
    (first : |u-q*c| ≤ 34*a) (rest : |v-(↑(t-q:ℕ))*c| ≤ s*(34*a)) : |u+v-t*c| ≤ ((s+1:ℕ):ℝ)*(34*a) := by
  rw [Nat.cast_sub sub] at rest
  rw [show u+v-(t:ℝ)*c = (u-q*c)+(v-((t:ℝ)-q)*c) by ring]
  exact (abs_add_le _ _).trans ((add_le_add first rest).trans_eq (by push_cast; ring))

end
end MultiTotal.Projection
