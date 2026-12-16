import MultiFactors.Compare

/-!
For a low exterior vertex, bound its links to a union of cells
by adding the links to the representatives and to the high
vertices. Multiplicity controls the latter contribution.
-/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer
open scoped Classical

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
  [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype J]
  {T : Frame P C} {j : ℕ} {b η : ℝ}

theorem Ground.low_links (o : T.Ground j b η)
    (light : ∀ I : Finset J, I.card ≤ 4*T.μ → ∀ x ∈ P.X, x ∉ T.pad →
      links G T.A x ((T.layer T.A T.D).reps I) ≤ 0.75*T.D)
    (high : ∀ I X, Region (T.copies T.A T.D) I X →
      (((T.cells T.A T.D).high I).card:ℝ) ≤ T.h)
    (room : (T.μ:ℝ)*T.h ≤ 0.01*T.D) :
    ∀ I X, Region (T.copies T.A T.D) I X → ∀ x ∈ (T.cells T.A T.D).Y X,
      links G T.A x ((T.cells T.A T.D).U I) / T.D ≤ 0.76 := by
  intro I X r x hx
  have ordinary : x ∈ P.X := low r hx
  have exterior : x ∉ T.pad := disjoint_left.mp r.outside (mem_sdiff.mp hx).1
  have first := light I r.few x ordinary exterior
  have sub : (T.cells T.A T.D).high I ⊆ P.W := by
    intro y hy
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp (show y ∈ assigned P i from mem)).1
  have extra := links_mult G T.A x ((T.cells T.A T.D).high I) (μ := T.μ)
    (fun y hy => o.mult x (mem_union_left _ ordinary) y (mem_union_right _ (sub hy)))
  have second := extra.trans
    ((mul_le_mul_of_nonneg_left (high I X r) (Nat.cast_nonneg _)).trans room)
  have dis : Disjoint ((T.layer T.A T.D).reps I) ((T.cells T.A T.D).high I) := by
    refine disjoint_left.mpr ?_
    intro y rep hy
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp rep
    exact ((T.mem_B i y).mp mem).1 (sub hy)
  rw [div_le_iff₀ (Nat.cast_pos.mpr o.dp),Cells.U,links_bundles,sum_union dis,
    ← links_bundles,← links_bundles]
  linarith only [first,second]

end MultiTotal.Division.Frame
