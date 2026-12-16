import MultiFactors.Pool
import MultiFactors.Track

/-! The proportional trim error for a cell cut does not accumulate
over the factors of the same stage. -/

namespace MultiTotal.Transition

open Finset Division Division.Frame TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {k q g j N : ℕ} {b e z : ℝ} {A B : Finset E}

theorem cut_cap (tr : T.Track A g j b e) (gp : 0 < g) (bn : 0 ≤ b) (small : j*b+e ≤ 1)
    (I : Finset J) (few : I.card ≤ j) :
    P.wall A I ≤ 2*g*(1+P.wall T.A I/T.D) := by
  have en : e ≤ 1 := by linarith only [small,show 0 ≤ j*b by positivity]
  have tn : 0 ≤ P.wall T.A I/T.D := by unfold Plan.wall; positivity
  have h := (abs_le.mp (tr.cuts I few)).2
  rw [mul_right_comm]
  apply (div_le_iff₀ (Nat.cast_pos.mpr gp)).mp
  linarith only [h,small,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few) bn,
    mul_le_mul_of_nonneg_right en tn]

def trimCost (p j : ℕ) (z : ℝ) := a₁ p z * (j + (j:ℝ)^2)

theorem cut_mean (tr : T.Track A g j b e) (trim : P.Good A B g (q*k) T.n z)
    (kp : 0 < k) (gp : 0 < g) (qn : q ≤ T.n) (np : 0 < T.n)
    (zp : 0 < z) (bn : 0 ≤ b) (small : j*b+e ≤ 1)
    (I : Finset J) (few : I.card ≤ j) :
    |(1-1/(T.n:ℝ))/k * P.wall B I - (q:ℝ)/g * P.wall A I| ≤
      (trimCost p j z + 2)*(1+P.wall T.A I/T.D) := by
  have pos := (Plan.cost_pos p zp).le
  have tn : 0 ≤ P.wall T.A I/T.D := by unfold Plan.wall; positivity
  have cap := cut_cap tr gp bn small I few
  have loss : (q:ℝ)*|P.wall A I|/(T.n*g) ≤ 2*(1+P.wall T.A I/T.D) := by
    rw [abs_of_nonneg (by unfold Plan.wall; positivity : 0 ≤ P.wall A I),
      div_le_iff₀ (by positivity)]
    refine (mul_le_mul (Nat.cast_le.mpr qn) cap (by unfold Plan.wall; positivity)
      (Nat.cast_nonneg _)).trans_eq (by ring)
  have pay : |P.wall B I - ((q*k:ℕ):ℝ)/g * P.wall A I| ≤ trimCost p j z := by
    have h := P.wall_error A B I 1 (((q*k:ℕ):ℝ)/g) (a₁ p z)
      (fun s => by rw [one_mul]; exact trim.cells s)
    rw [one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by gcongr) pos)
  have nonneg : 0 ≤ trimCost p j z := by unfold trimCost; positivity
  refine (pool_error kp gp np nonneg rfl pay).trans ?_
  rw [add_mul]
  exact add_le_add ((div_le_self nonneg (by exact_mod_cast (show 1 ≤ k from kp))).trans
    (le_mul_of_one_le_right nonneg (le_add_of_nonneg_right tn))) loss

end
end MultiTotal.Transition
