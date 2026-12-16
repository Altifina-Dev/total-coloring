import MultiTransition.Copy
import MultiTransition.Amend
import MultiTransition.Edits
import MultiTransition.Changed
import MultiSwitch.Next

/-! Combine the change estimates with the exact switch and
artificial degree equations on the same resulting graph. -/

namespace MultiTotal.Transition

open Finset Division Division.Frame TotalColoring.Split
open scoped Classical
noncomputable section

open Switch Layers
open TotalColoring.Restore (Copies)

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {k q g j N : ℕ} {b e z : ℝ} {A B : Finset E}
    [Fintype E] [DecidableEq J] {I : Type} {L Z : I → Finset V} {w : I → ℝ}
    {Q : V → Finset E} {r : V → ℕ} {S K X W : Finset E}
    {δ c : ℝ} [NeZero T.D]

set_option maxHeartbeats 600000 in
theorem repaired (h : Approx T A k j b e)
    (s : let R := A \ univ.biUnion Q
         Switched G R W S (R ∩ (T.A ∩ T.virtual)) (P.X ∪ P.W) Q L Z w T.D q k δ K X r)
    (low : ∀ x, r x ≤ T.D) (en : 0 ≤ e)
    (cell : ∀ i, (∑ x ∈ univ.filter (fun x => P.cell x = some i),
      (((G.star (univ.biUnion Q ∪ K ∪ X) x).card:ℝ) + r x)) ≤ c)
    (idx : V → Option (Fin p)) :
    let M := artificial T.D r
    let B := (((A \ univ.biUnion Q) \ K) ∪ X)
    let B' := active (Copies T.D) B (univ : Finset (JoinName T.D r))
    (enlarge T M idx).Track B' k j (b+e+c/k) (e+(22*err T.D+2)/k) := by
  intro M B B'
  have old := copy_approx T M (fun _ => False) (artLab idx) ∅ en h
  obtain ⟨left,right⟩ := differences A (univ.biUnion Q) K X
  have add := artificial_degree T.D r low
  refine amend old (edit_left _ _ left) (edit_right _ _ right) ?_
    (edit_point G M _ add (changed_point s))
    (edit_cell P M (artLab idx) _ add cell) (by unfold err; positivity)
  rintro ⟨i,x⟩ hx
  simp only [mem_union,plan_X,plan_W] at hx
  exact (artificial_star G T.D B r low i x).trans (s.regular x (mem_union.mpr hx))

end
end MultiTotal.Transition
