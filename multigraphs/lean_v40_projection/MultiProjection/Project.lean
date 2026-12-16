import MultiProjection.Combine
import MultiProjection.Back
import MultiProjection.Last
import MultiIteration.Run

/-! Follow a single copy back through the entire iteration. -/

namespace MultiTotal.Projection

open Finset Division Division.Frame Layers TotalColoring.Split Iteration
open scoped Classical
noncomputable section

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    {t s : ℕ} {δ : ℝ}
    [Fintype E] [Fintype J] [DecidableEq J] [Fintype I] {i l : ℕ} {z : ℝ}

set_option maxHeartbeats 1300000 in
theorem project (run : Run p N j a l b η z T L Z w H A O S g i t s) (zn : 0 ≤ z) :
    ∃ (M : Fin t → _), ∃ D, Result T L Z w H A S N s b η (20*z) M D := by
  induction run with
  | last u gr sz reg shores short x =>
    exact ⟨_,_,last x gr reg shores (u.stock.dis.mono_left u.cover) (by positivity)⟩
  | more u gr sz reg shores long x Q K U r c idx tail ih =>
    obtain ⟨M,D,d⟩ := back reg c idx ih
    exact ⟨_,_,combine long.le x gr reg (u.stock.dis.mono_left u.cover) d⟩

end
end MultiTotal.Projection
