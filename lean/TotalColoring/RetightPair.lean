import TotalColoring.RetightContacts
import TotalColoring.RetainDegree

/-! The two retained sides use the same host index and its reverse.
The signed estimates apply to that ordered pair. Contact tests on
both final sides give the placement conditions for the piece. -/

namespace TotalColoring

open Finset Extraction Host
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d K J : ℕ} {μ w L r ε : ℝ} {σ α : ℕ → ℝ} {A P : Finset (Finset V)}
    {parts : Finset V → Finset (Finset V)}

variable {a : CoreAllowances}
    (data : Prepared G d a.μ w L r ε σ α K J A P parts)
    (paint : data.f.family.Painted G d (exteriorSet G d a.μ A P parts)
      (tightFamily G d a.μ ε A P parts) (a.μ/4))
    (reg : G.IsRegularOfDegree d) (scale : RetightScale a w ε d)

include paint reg scale in
theorem Prepared.retight_pair (W : ↥P) (tight : parts W.val ≠ ∅)
    (R : Retained G (data.q W).1 (data.q W).2) :
    ∃ B : R.C.TightPair paint.paint a w pairCap, B.Contacts (a.μ/4) := by
  obtain ⟨left,right,mem,mem'⟩ := data.retight_origin W tight
  have ne := data.tight_ne reg scale.dp scale.wp scale.ep scale.small scale.tiny W left
  let i : PairFamily.Index (sides A data.q) := ⟨.inr W,data.q W,Or.inl rfl⟩
  have different : data.f.family.opposite i ≠ i := fun same =>
    ne (congrArg data.f.family.part same).symm
  have low : (1-100*w)*d ≤ ((min R.X.card R.Y.card : ℕ) : ℝ) := by
    rw [R.left_card,R.right_card,Nat.cast_min]
    exact le_min (scale.side_size left).1 (scale.side_size right).1
  have high : ((max R.X.card R.Y.card : ℕ) : ℝ) ≤ (1+100*w)*d := by
    rw [R.left_card,R.right_card,Nat.cast_max]
    exact max_le (scale.side_size left).2 (scale.side_size right).2
  have small : max R.X.card R.Y.card ≤ 2*d := by
    have le : 1+100*w ≤ 2 := by linarith only [scale.step,a.small]
    exact_mod_cast high.trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α := ℝ) d))
  obtain ⟨total,single⟩ := paint.signed R.C R.X R.Y i R.left R.right different
  let B : R.C.TightPair paint.paint a w pairCap :=
    ⟨R.X,R.Y,R.paired ne,scale.wp.le,by linarith only [scale.wp,scale.step],
      scale.thin,low,high,R.degree left.degree right.degree,
      data.retight_boundary paint reg scale R.C R.X i R.left left,
      data.retight_boundary paint reg scale R.C R.Y (data.f.family.opposite i) R.right right,
      single small,total⟩
  refine ⟨B,?_,?_⟩
  · exact fun i => by
      cases i
      · exact scale.side_total (C := R.C) left R.left R.left_degree
      · exact scale.side_total (C := R.C) right R.right R.right_degree
  · intro j c
    cases j
    · have h := paint.old _ mem c
      rw [← Piece.mapped_image (C := R.C) R.left] at h
      exact h
    · have h := paint.old _ mem' c
      rw [← Piece.mapped_image (C := R.C) R.right] at h
      exact h

end
end TotalColoring
