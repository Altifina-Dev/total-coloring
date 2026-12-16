import MultiEntry.Reserve
import MultiEntry.Start
import MultiEntry.Weaken
import MultiComparison.Theorem
import MultiFactors.Numbers

/-! Scale conditions used for the first split. They depend on the
degree and fixed parameters, never on the order of the graph or on
the particular preliminary matching. -/

namespace MultiTotal.Entry

open Finset Division Division.Frame
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    {A B D : Finset E}

open TotalColoring.Split

structure FirstScale (p μ j s : ℕ) (b η θ z t : ℝ) : Prop where
  positive : 0 < θ
  big : 2 ≤ s
  small : z ≤ 1/20
  large : 4 ≤ z*s
  cap : (b₀ p z:ℝ) ≤ 4*z*s
  low : z*(Real.log s)^6 ≤ ((s-1:ℕ):ℝ)
  budget : allowance μ s η (numberBound μ s (2*η*s^2) θ) ≤ 2*b/3
  tn : 0 ≤ t
  room : 2*Plan.price p j z ≤ t*(4*z*s)
  error : 3*err s ≤ t*(4*z*s)
  total : 5/((s-1:ℕ):ℝ) + t ≤ tolerance s
  local_cost : 80*μ*(a₁ p z+5) ≤ 4*z*s
  core_cost : numberBound μ s (2*η*s^2) θ * (a₁ p z + 5) ≤ s*(Real.log s)^3
  rep_cost : 3 ≤ (Real.log s)^2
  union_cost : 15+2*j*(a₁ p z+5)+(a₁ p z+5)+2*Plan.price p j z ≤ 2*err s

variable [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    {U F : Type} {H : Graph U F} [Fintype U] [Fintype F] [DecidableRel H.underlying.Adj]
    {n N m : ℕ} {α : ℕ → ℝ} {β γ r a η θ : ℝ} {Y : H.Extraction T.D n N m α r a β γ}
    {L : Y.later.Tests} [Fintype E]

variable [Fintype J] [DecidableEq J] {d j u l : ℕ} {b t z : ℝ}

theorem divide_first (h : T.Layout Y L η θ) (v : T.Values N j b η β)
    (s : Parameters T.μ N j T.g b η θ z β γ)
    (q : StageScale p u T.μ N j T.D l T.g b η θ z β)
    (scale : FirstScale p T.μ j T.D b η θ z t)
    (entry : T.Track A d j (2*b/3) (5/((T.D-1:ℕ):ℝ))) (legal : T.Legal A)
    (start : T.D-1 ≤ d) (high : d ≤ T.D) (even : Even d) :
    ∃ k U, FirstSplit T A U d k j (2*b/3) (5/((T.D-1:ℕ):ℝ)+t) z := by
  obtain ⟨bound,_⟩ := q.ok T rfl rfl rfl v
  have low := scale.low.trans (Nat.cast_le (α := ℝ) |>.mpr start)
  have size : (T.n:ℝ) ≤ N*(T.D:ℝ) := by rw [v.size,Nat.cast_mul]
  have small := (le_add_of_nonneg_right scale.tn).trans scale.total
  have total : 5/((T.D-1:ℕ):ℝ) ≤ T.ε := by
    rw [v.scale]
    exact small.trans (le_add_of_nonneg_right (scale.tn.trans
      ((le_add_of_nonneg_left (by positivity)).trans scale.total)))
  have tiny := (add_le_add (le_refl (8*θ)) total).trans (bound.rep.trans (min_le_left _ _))
  exact first_split T h entry legal q.width.large s.zp scale.small scale.large scale.cap
    low size start high even ((add_le_add le_rfl small).trans bound.trim)
    (by linarith only [tiny,s.zn]) scale.tn scale.room
    ((mul_le_mul_of_nonneg_left (err_mono high) (by norm_num)).trans scale.error)

end
end MultiTotal.Entry
