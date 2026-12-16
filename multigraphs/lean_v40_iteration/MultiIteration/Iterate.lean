import MultiIteration.Advance
import MultiIteration.Run

/-! Induction on the remaining number of matchings. The degree
margin stays fixed as both the degree and the target count fall
by the same width at each full step. -/

namespace MultiTotal.Iteration

open Finset Division Division.Frame Layers TotalColoring.Split
open scoped Classical
noncomputable section

variable {p N j a l : ℕ} {b η θ z : ℝ} {V₀ E₀ : Type} {G₀ : Graph V₀ E₀}
    [Fintype V₀] [Fintype E₀] [DecidableRel G₀.underlying.Adj] {n m : ℕ}
    {α : ℕ → ℝ} {β γ ρ ξ : ℝ}

set_option maxHeartbeats 1300000 in
theorem iterate (t : ℕ) :
    ∀ {V E I J C : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
      [DecidableEq V] [DecidableEq E] [DecidableEq J] {G : Graph V E} {P : Plan G J p}
      [Fintype C] [DecidableEq C] {T : Frame P C} {Y : G₀.Extraction T.D n N m α ρ ξ β γ}
      {Z₀ : Y.later.Tests} {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)}
      {A O S : Finset E} {g i : ℕ},
      Setting T Y Z₀ L Z w H j a l b η θ z →
      Working T L Z A O S g i j l N b η z → 10*z*T.D+(t:ℝ) ≤ g →
      ∃ s : ℕ, 0 < s ∧ (s-1)*2^l ≤ t ∧ Run p N j a l b η z T L Z w H A O S g i t s := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro V E I J C _ _ _ _ _ _ _ G P _ _ T Y Z₀ L Z w H A O S g i h u room
    have d := window h u
    have v := ready h u d
    obtain ⟨kp,kh,⟨x,trim⟩,last⟩ := batches h u d v
    by_cases short : t ≤ 2^l
    · obtain ⟨y⟩ := last t short
      exact ⟨1,by decide,by simp,.last u h.ground h.v.size h.tests h.shore short y⟩
    have long := lt_of_not_ge short
    have low : 10*z*T.D ≤ ((g-2^l:ℕ):ℝ) := by
      rw [Nat.cast_sub d.post.le]
      linarith only [room,Nat.cast_lt (α := ℝ) |>.mpr long]
    have room' : 10*z*T.D+((t-2^l:ℕ):ℝ) ≤ ((g-2^l:ℕ):ℝ) := by
      rw [Nat.cast_sub d.post.le,Nat.cast_sub long.le]
      linarith only [room]
    let _ : NeZero T.D := ⟨h.ground.dp.ne'⟩
    obtain ⟨Q,K,U,r,c⟩ := effect x h u d v
    obtain ⟨idx,h',u'⟩ := advance x h u d v kp kh trim c low
    have pos : 0 < (2:ℕ)^l := by positivity
    obtain ⟨s,sp,lim,tail⟩ := ih _ (Nat.sub_lt (pos.trans long) pos) h' u' room'
    refine ⟨s+1,by omega,?_,.more u h.ground h.v.size h.tests h.shore long x Q K U r c idx tail⟩
    have eq : s * 2^l = (s-1)*2^l + 2^l := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel sp]
    rw [Nat.add_sub_cancel,eq]
    omega

end
end MultiTotal.Iteration
