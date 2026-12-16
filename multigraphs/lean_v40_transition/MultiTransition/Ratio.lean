import MultiFactors.Changes
import MultiTransition.LocalMean
import MultiTransition.Reads

/-! Passing from counts to ratios on the graph after removal of
all selected matchings. The denominator is the degree that will
be restored at the end of the stage. -/

namespace MultiTotal.Transition

open Finset Division Division.Frame TotalColoring.Split
open scoped Classical
noncomputable section

theorem residual_ratio {q g : ℕ} {a s v w e u : ℝ} (post : q < g)
    (old : |a/g-v| ≤ e) (sel : |s-(q:ℝ)/g*a| ≤ w)
    (pay : w ≤ u*((g-q:ℕ):ℝ)) :
    |(a-s)/((g-q:ℕ):ℝ)-v| ≤ e+u := by
  have pos : 0 < (g:ℝ)-q := sub_pos.mpr (Nat.cast_lt.mpr post)
  have gp : 0 < (g:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_sub post.le] at pay ⊢
  refine (abs_sub_le _ (a/g) _).trans ?_
  rw [add_comm e u]
  refine add_le_add ?_ old
  have h := normalized_change (a' := a-s) (c := 0) pos gp sel (by simp)
  rw [add_zero] at h
  exact h.trans ((div_le_iff₀ pos).mpr pay)

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {k q g j N : ℕ} {b e z : ℝ} {A B : Finset E}
    [Fintype E] {F : Fin q → Finset E} {H : Finset (Finset V)} {W U : Finset (Finset E)}
    (s : T.Selection F k N H W U)
    {u : ℝ}

theorem kept_sub (h : T.Supply A F k) : univ.biUnion s.kept ⊆ A :=
  biUnion_subset.mpr fun i _ => (s.good i).1.trans (h.sub i)

theorem local_ratio (h : T.Supply A F k) (kp : 0 < k) (post : q < g) (qn : q ≤ T.n)
    (np : 0 < T.n) (zp : 0 < z) (cap : ∀ x, (G.star A x).card ≤ g)
    (pay : 17*err T.D+(a₁ p z+1) ≤ u*((g-q:ℕ):ℝ))
    {x : V} {f : Finset E → ℕ} (loc : Entry.AtVertex G x f) (test : Reads A W f)
    (trim : |(f (univ.biUnion F):ℝ) - ((q*k:ℕ):ℝ)/g * f A| ≤ a₁ p z)
    (old : |(f A:ℝ)/g - (f T.A:ℝ)/T.D| ≤ e) :
    |(f (A \ univ.biUnion s.kept):ℝ)/((g-q:ℕ):ℝ) - (f T.A:ℝ)/T.D| ≤ e+u := by
  rw [local_sub loc (kept_sub s h)]
  exact residual_ratio post old (local_bound s h f test trim kp (by omega) qn np zp
    ((loc.bound A).trans (cap x))) pay

end
end MultiTotal.Transition
