import MultiIteration.Requests
import MultiRestore.Eligible

/-! The tests for regular vertices, representative groups and
opposite shores give one admissible family at entry to each stage. -/

namespace MultiTotal.Iteration

open Finset Division Division.Frame Layers TotalColoring.Split
open scoped Classical
noncomputable section

open Restore

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    [Fintype I] [Fintype J] [Fintype E]

theorem task_family (s : Shores T L Z w N) (h : Regular P L Z H T.D N a)
    (tr : T.Track A g j b e) (gr : T.Ground j b η) (tol : e ≤ T.ε)
    (gp : 0 < g) (gd : g ≤ T.D) (legal : T.Legal A)
    (big : 2 ≤ T.D) (wide : 2002*N ≤ T.D) (ap : 2 ≤ a)
    (size : ∀ i, ((T.layer T.A T.D).B i).card ≤ T.D)
    (vol : ∀ i, ((recv (A ∩ T.A) ((T.layer T.A T.D).B i)).volume G:ℝ) ≤ 2*η*T.D^2)
    (es : 2*η ≤ 1) :
    Family G (A ∩ T.A) (P.X ∪ P.W) (tasks T A L Z H) T.D N T.μ g (a+4) := by
  obtain ⟨deg,reps,mult⟩ := eligible tr gr tol gp gd legal
  refine family G _ _ H _ big deg reps mult ap ?_ wide h.few ?_
    (extras_few _ _ _ _ _ big ap (separated_groups T) s.sepUnion)
  · intro Y hY
    obtain ⟨sub,cap⟩ := h.sets Y hY
    rw [mul_assoc]
    exact ⟨sub,cap.trans (Nat.mul_le_mul_right _ (by decide : 1001 ≤ 2002))⟩
  refine extras_valid G _ _ _ _ _ big ap ?_ ?_ (fun _ => exception_sub A T) ?_ ?_
  · intro i
    exact (size i).trans (by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega))
  · intro i
    refine le_trans (card_union_le _ _) (le_trans ?_ (show 2002*N*T.D ≤ T.D^2 by
      rw [sq]; exact Nat.mul_le_mul_right _ wide))
    rw [mul_assoc]
    have := s.high i
    have := s.order i
    omega
  · intro i
    exact (vol i).trans ((mul_le_of_le_one_left (sq_nonneg _) es).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  · intro i
    exact (s.exception_volume A i).trans
      (add_le_add (mul_le_of_le_one_left (sq_nonneg _) (s.small i)) le_rfl)

end
end MultiTotal.Iteration
