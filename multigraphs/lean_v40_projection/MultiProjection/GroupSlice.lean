import MultiProjection.Slice
import MultiTransition.Cell

/-! No additional edge touches a representative. Restricting to one
copy therefore preserves both the total and the difference of the
numbers of misses on the two shores of each group. -/

namespace MultiTotal.Projection

open Finset Division Division.Frame Layers Iteration TotalColoring.Split
open scoped Classical

variable {V E F K I J C : Type} {t p N s : ℕ} [Fintype K] [DecidableEq K]
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq ((K × E) ⊕ F)]
    {G : Graph V E} {P : Plan G J p} {T : Frame P C}
    {B : Graph (K × V) F} {real : F → Prop} {lab : (K × V) → F → Fin p → Bool}
    {virt : Finset F} {A S : Finset E} {M : Fin t → Finset ((K × E) ⊕ F)}
    {D : Fin t → Finset ((K × V) × (K × V))}
    {L' Z' : I → Finset (K × V)} {w' : I → ℝ} {H' : Finset (Finset (K × V))}
    {b η δ : ℝ}

theorem group_slice (h : Result (frame T B real lab virt) L' Z' w' H'
    (active K A univ) (copies K F S) N s b η δ M D)
    (k : K) (zero : ∀ y, y ∉ P.X ∪ P.W → B.deg (k,y) = 0) :
    (∀ i, |missing G (fun c => edgeSlice (M c) k) (fun c => pairSlice (D c) k) (part P i true) +
        missing G (fun c => edgeSlice (M c) k) (fun c => pairSlice (D c) k) (part P i false) -
        t*(1.25*(T.size i:ℝ)/T.D)| ≤ s*(34*err T.D)) ∧
    ∀ i, (part P i false).Nonempty →
      |missing G (fun c => edgeSlice (M c) k) (fun c => pairSlice (D c) k) (part P i true) -
        missing G (fun c => edgeSlice (M c) k) (fun c => pairSlice (D c) k) (part P i false)| ≤
        t*(b+T.ε+2*η) + s*(34*err T.D) := by
  have shore (i : J) (v : Bool) :
      missing G (fun c => edgeSlice (M c) k) (fun c => pairSlice (D c) k) (part P i v) =
        missing (graph G B) M D (part (plan P B real lab) (k,i) v) := by
    rw [plan_part]
    refine h.pack.slice_exact k _ fun y hy => zero y (Transition.reps_out T i y ?_)
    obtain ⟨_,out,cell,_⟩ := mem_filter.mp hy
    exact (T.mem_B i y).mpr ⟨out,cell⟩
  constructor
  · intro i
    rw [shore,shore]
    exact h.total (k,i)
  · intro i hi
    rw [shore,shore]
    exact h.gap (k,i) (by rw [plan_part,map_nonempty]; exact hi)

end MultiTotal.Projection
