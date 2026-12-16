import MultiIteration.Scales
import MultiRestriction.Costs

/-! A common degree threshold for the preliminary, iterative and
restriction estimates, including space for the last partial stage. -/

namespace MultiTotal.Inputs

open Filter Division Division.Frame

structure Scale (p u μ N j d : ℕ) (g a η θ z β : ℝ) : Prop where
  prep : Prepare.CanSample N μ d
  stage : ∃ l, StageScale p 2 μ N j d l g (3*a) η θ z β
  iteration : ∃ l, Iteration.Scales p u μ N j d l g (3*a) η θ z β
  costs : ∀ t s : ℕ, t ≤ d → s ≤ 2*stageCount d+1 → Restriction.Costs d N μ t s (20*z) η a
  slack : 2 ≤ 20*z*d
  room : ∀ d' k t : ℕ, d ≤ d'+1 → k ≤ d' → |(k:ℝ)-5*z*d| ≤ 1 →
    (t:ℝ) ≤ (1-20*z)*d+2 → 10*z*d+(t:ℝ) ≤ ((d'-k:ℕ):ℝ)

theorem threshold (p u : ℕ) {μ N j : ℕ} {g a η θ z β γ : ℝ}
    (s : Parameters μ N j g (3*a) η θ z β γ) (tp : 0 < θ) (small : z ≤ 1/20)
    (room : Entry.allowanceLimit μ η θ < 2*(3*a)/3)
    (drift : Transition.drift μ N η (20*z) ≤ (3*a)/6) (many : 8 ≤ N)
    (area : 8 ≤ (N:ℝ)*(20*z)) (ep : 0 < η) (ap : 0 < a) (gap : 4*η ≤ a) :
    ∃ D : ℕ, ∀ d ≥ D, Scale p u μ N j d g a η θ z β := by
  have pos : 0 < 20*z := mul_pos (by norm_num) s.zp
  have one : 20*z ≤ 1 := by linarith only [small]
  obtain ⟨A,entry⟩ := Entry.entry_scale p s tp small room
  obtain ⟨B,iter⟩ := Iteration.threshold p u s tp small room (by positivity) drift many area
  obtain ⟨C,cost⟩ := Restriction.costs N μ many s.mp pos one area ep ap gap
  obtain ⟨R,high⟩ := exists_nat_ge (4/(5*z))
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop B,
    eventually_ge_atTop C,eventually_ge_atTop R] with d ha hb hc hr
  have paid := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 5) s.zp)).mp
    (high.trans (Nat.cast_le.mpr hr))
  refine ⟨(entry d ha).1,(entry d ha).2.2,iter d hb,cost d hc,by linarith only [paid],?_⟩
  intro d' k t dd kd bound need
  have dd' : (d:ℝ) ≤ d'+1 := by exact_mod_cast dd
  rw [Nat.cast_sub kd]
  linarith only [paid,dd',(abs_le.mp bound).2,need]

end MultiTotal.Inputs
