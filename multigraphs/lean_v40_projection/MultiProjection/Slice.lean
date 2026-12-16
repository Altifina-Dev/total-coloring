import MultiProjection.Data
import MultiProjection.StarSlice
import MultiCopies.Vertical

/-! Restrict a packing to a single copy. Only discarded edges of
the additional graph can change the number of missed vertices.
Every copied slot retains its original name and incidence. -/

namespace MultiTotal.Projection

open Finset Division Layers Iteration
open scoped Classical
noncomputable section

variable {V E F K J C : Type} {t p : ℕ} [Fintype K]
    [DecidableEq ((K × E) ⊕ F)]

theorem used_slice [DecidableEq E] (G : Graph V E) (B : Graph (K × V) F)
    (M : Fin t → Finset ((K × E) ⊕ F)) (S : Finset E) (k : K) (x : V) :
    used G (fun c => edgeSlice (M c) k) S x = used (graph G B) M (copies K F S) (k,x) := by
  exact sum_congr rfl fun c _ => congrArg Nat.cast (star_slice_inter G B (M c) k x S)

variable [Fintype V] [DecidableEq V] [DecidableEq K] [Fintype F]
    {G : Graph V E} {P : Plan G J p} {T : Frame P C}
    {B : Graph (K × V) F} {real : F → Prop} {lab : (K × V) → F → Fin p → Bool}
    {virt : Finset F} {A S : Finset E} {M : Fin t → Finset ((K × E) ⊕ F)}
    {D : Fin t → Finset ((K × V) × (K × V))}
    (h : Pack (frame T B real lab virt) (active K A univ) (copies K F S) M D)

include h

theorem Pack.slice [DecidableEq E] (k : K) :
    Pack T A S (fun c => edgeSlice (M c) k) (fun c => pairSlice (D c) k) := by
  refine ⟨?_,?_,?_,fun c => pairSlice_valid (h.pairs c) k⟩
  · intro c e he
    have hit := h.subset c ((mem_edgeSlice (M c) k e).mp he)
    rwa [mem_union,inl_mem_active,inl_mem_copies,← mem_union] at hit
  · intro i j ne
    exact disjoint_left.mpr fun e hi hj => disjoint_left.mp (h.disjoint ne)
      ((mem_edgeSlice (M i) k e).mp hi) ((mem_edgeSlice (M j) k e).mp hj)
  · intro c x
    have bound := h.degree c (k,x)
    rw [star_slice_eq] at bound
    rw [pairSlice_star (h.pairs c)]
    exact le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) bound

theorem Pack.slice_missing (k : K) (Y : Finset V) :
    0 ≤ missing G (fun c => edgeSlice (M c) k) (fun c => pairSlice (D c) k) Y -
      missing (graph G B) M D (Y.map (put k)) ∧
    missing G (fun c => edgeSlice (M c) k) (fun c => pairSlice (D c) k) Y -
      missing (graph G B) M D (Y.map (put k)) ≤ ∑ x ∈ Y, (B.deg (k,x):ℝ) := by
  let changeAt (x : V) :=
    (∑ c, (((graph G B).star (M c) (k,x)).card:ℝ)) -
      ∑ c, ((G.star (edgeSlice (M c) k) x).card:ℝ)
  have amount : missing G (fun c => edgeSlice (M c) k) (fun c => pairSlice (D c) k) Y -
      missing (graph G B) M D (Y.map (put k)) = ∑ x ∈ Y, changeAt x := by
    simp only [missing,sum_map,put_apply]
    rw [← sum_sub_distrib]
    calc
      _ = ∑ c, ∑ x ∈ Y, ((((graph G B).star (M c) (k,x)).card:ℝ) -
          (G.star (edgeSlice (M c) k) x).card) := by
        refine sum_congr rfl fun c _ => ?_
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [pairSlice_star (h.pairs c)]
        ring
      _ = _ := by rw [sum_comm]; simp only [changeAt,sum_sub_distrib]
  rw [amount]
  refine ⟨sum_nonneg fun x _ => sub_nonneg.mpr (star_slice_le G B M k x),?_⟩
  refine sum_le_sum fun x _ => sub_le_iff_le_add'.mpr ?_
  exact star_slice_cost G B M h.disjoint k x

theorem Pack.slice_exact (k : K) (Y : Finset V) (zero : ∀ x ∈ Y, B.deg (k,x) = 0) :
    missing G (fun c => edgeSlice (M c) k) (fun c => pairSlice (D c) k) Y =
      missing (graph G B) M D (Y.map (put k)) := by
  obtain ⟨lo,hi⟩ := h.slice_missing k Y
  have cost : (∑ x ∈ Y, (B.deg (k,x):ℝ)) = 0 :=
    sum_eq_zero fun x hx => by rw [zero x hx,Nat.cast_zero]
  rw [cost] at hi
  exact sub_eq_zero.mp (le_antisymm hi lo)

end
end MultiTotal.Projection
