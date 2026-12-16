import MultiCopies.Vertical
import MultiCopies.PlanParts

/-! The changed names after copying lie in the copies of the old
changes together with all added names. Each cell belongs to a single
copy, so the charge at a vertex is its old change count plus the
degree added there. -/

namespace MultiTotal.Transition

open Finset Division Layers

variable {V E F K J : Type} {G : Graph V E} {p : ℕ}

section

variable (K F : Type) [Fintype K] [Fintype F] [DecidableEq E]
    [DecidableEq ((K × E) ⊕ F)] {A B D : Finset E}

theorem edit_left (left : A \ B ⊆ D) :
    copies K F A \ active K B univ ⊆ active K D univ := by
  rintro (⟨k,e⟩ | f) h
  · simp only [mem_sdiff,inl_mem_copies,inl_mem_active] at h ⊢
    exact left (mem_sdiff.mpr h)
  · exact (inr_mem_active _ _ _ f).mpr (mem_univ f)

theorem edit_right (right : B \ A ⊆ D) :
    active K B univ \ copies K F A ⊆ active K D univ := by
  rintro (⟨k,e⟩ | f) h
  · simp only [mem_sdiff,inl_mem_copies,inl_mem_active] at h ⊢
    exact right (mem_sdiff.mpr h)
  · exact (inr_mem_active _ _ _ f).mpr (mem_univ f)

end

variable [Fintype K] [Fintype F] {r : V → ℕ} {u c : ℝ}

theorem edit_star (G : Graph V E) (H : Graph (K × V) F) (D : Finset E)
    (add : ∀ k x, H.deg (k,x) = r x) (k : K) (x : V) :
    (((graph G H).star (active K D univ) (k,x)).card:ℝ) =
      ((G.star D x).card:ℝ) + r x := by
  rw [active_degree,Nat.cast_add,← add k x,Graph.deg]

theorem edit_point (G : Graph V E) (H : Graph (K × V) F) (D : Finset E)
    (add : ∀ k x, H.deg (k,x) = r x)
    (point : ∀ x, ((G.star D x).card:ℝ) + r x ≤ u) :
    ∀ x, (((graph G H).star (active K D univ) x).card:ℝ) ≤ u := by
  rintro ⟨k,x⟩
  rw [edit_star G H D add]
  exact point x

theorem edit_cell [Fintype V] [DecidableEq K] [DecidableEq J]
    (P : Plan G J p) (H : Graph (K × V) F) (lab : (K × V) → F → Fin p → Bool)
    (D : Finset E) (add : ∀ k x, H.deg (k,x) = r x)
    (cell : ∀ i, (∑ x ∈ univ.filter (fun x => P.cell x = some i),
      (((G.star D x).card:ℝ) + r x)) ≤ c) :
    ∀ i : K × J, (∑ x ∈ univ.filter (fun x => (plan P H (fun _ => False) lab).cell x = some i),
      (((graph G H).star (active K D univ) x).card:ℝ)) ≤ c := by
  rintro ⟨k,i⟩
  have eq : univ.filter (fun x => (plan P H (fun _ => False) lab).cell x = some (k,i)) =
      (univ.filter (fun x => P.cell x = some i)).map (put k) := by
    ext x
    rcases x with ⟨j,x⟩
    simp only [mem_filter,mem_univ,true_and,plan_cell_some,mem_map_put]
  rw [eq,sum_map]
  simp only [put_apply,edit_star G H D add]
  exact cell i

end MultiTotal.Transition
