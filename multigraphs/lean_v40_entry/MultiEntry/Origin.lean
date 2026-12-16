import MultiComparison.Layout
import MultiComparison.Cap

/-! Initial absolute counts used with the change of denominator. -/

namespace MultiTotal.Entry

open Finset Division Division.Frame
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    {A B D : Finset E}

variable [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    {U F : Type} {H : Graph U F} [Fintype U] [Fintype F] [DecidableRel H.underlying.Adj]
    {n N m : ℕ} {α : ℕ → ℝ} {β γ r a η θ : ℝ} {Y : H.Extraction T.D n N m α r a β γ}
    {L : Y.later.Tests} [Fintype E]

theorem degree_bound (h : T.Layout Y L η θ) (small : 8*θ ≤ 1) (x : V) :
    (G.star T.A x).card ≤ T.D := by
  by_cases hx : x ∈ P.X ∪ P.W
  · exact (h.regular x hx).le
  exact Nat.cast_le (α := ℝ) |>.mp ((h.rep x (fun a => hx (mem_union_left _ a))
    (fun a => hx (mem_union_right _ a))).trans (mul_le_of_le_one_left (by positivity) small))

theorem signed_bound (h : T.Layout Y L η θ) (i : J) :
    |P.signed T.A i| ≤ 2*η*T.D^2 := by
  refine le_trans ?_ (h.total i)
  have eq : (T.layer T.A T.D).B i = univ.filter (fun x => x ∉ P.W ∧ P.cell x = some i) := by
    ext x
    simp only [T.mem_B,mem_filter,mem_univ,true_and]
  rw [Plan.signed,eq,sum_filter]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x ∉ P.W ∧ P.cell x = some i <;> simp [hx]
  split <;> simp

theorem high_bound (h : T.Layout Y L η θ) (en : 0 ≤ η) (i : J) :
    ((assigned P i).card:ℝ) ≤ 11*T.μ*η*T.D := by
  have many := sum_le_sum (h.home i)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at many
  have cost := mul_le_mul_of_nonneg_left ((assigned_incidence T i).trans (h.total i))
    (by positivity : 0 ≤ 16*(T.μ:ℝ))
  have nn : 0 ≤ T.μ*η*(T.D:ℝ)^2 := by positivity
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr Y.positive)).mp
  linarith only [many,cost,nn]

end
end MultiTotal.Entry
