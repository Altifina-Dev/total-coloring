import MultiCopies.Plan
import MultiCopies.Vertical

/-! The changed names at a copied cell contribute the original
deletions on its representatives and at most three incidences at
each of its assigned high vertices. -/

namespace MultiTotal.Entry

open Finset Division Layers
open scoped Classical

variable {V E F K J : Type} {G : Graph V E} {p : ℕ}
    [Fintype K] [Fintype V] [DecidableEq V] [DecidableEq K] [DecidableEq J]

theorem cell_cost (P : Plan G J p) (D : Finset E) (H : Graph (K × V) F)
    (B : Finset F) (real : F → Prop) (lab : (K × V) → F → Fin p → Bool) {r t : ℝ}
    (onlyReg : ∀ k x, x ∉ P.X → x ∉ P.W → (H.star B (k,x)).card = 0)
    (perHigh : ∀ k x, x ∈ P.W → ((G.star D x).card:ℝ) + (H.star B (k,x)).card ≤ 3)
    (reps : ∀ i, ∀ S : Finset V, (∀ x ∈ S, x ∉ P.X ∪ P.W) →
      (∀ x ∈ S, P.cell x = some i) → (∑ x ∈ S, ((G.star D x).card:ℝ)) ≤ r)
    (high : ∀ i, ((Frame.assigned P i).card:ℝ) ≤ t) :
    ∀ i, (∑ x ∈ univ.filter (fun x => (plan P H real lab).cell x = some i),
      (((graph G H).star (active K D B) x).card:ℝ)) ≤ r + 3*t := by
  rintro ⟨k,i⟩
  let S := univ.filter fun x => x ∉ P.W ∧ P.cell x = some i
  have off (x) (hx : x ∈ S) : x ∉ P.W := (mem_filter.mp hx).2.1
  have same (x) (hx : x ∈ S) : P.cell x = some i := (mem_filter.mp hx).2.2
  have nonreg (x) (hx : x ∈ S) : x ∉ P.X := by
    intro h
    have hc := (P.cells x).mpr h
    rw [same x hx] at hc
    contradiction
  have apart : Disjoint S (Frame.assigned P i) := by
    refine disjoint_left.mpr fun x hx q => off x hx ?_
    simp only [Frame.assigned,mem_filter] at q
    exact q.1
  have partition :
      univ.filter (fun x => (plan P H real lab).cell x = some (k,i)) =
        (S ∪ Frame.assigned P i).map (put k) := by
    ext ⟨j,x⟩
    simp only [mem_filter,mem_univ,true_and,plan_cell_some,mem_map_put,mem_union,
      S,Frame.assigned]
    tauto
  rw [partition,sum_map,sum_union apart]
  simp only [put_apply,active_degree,Nat.cast_add]
  apply add_le_add
  · refine le_trans (sum_le_sum ?_) (reps i S ?_ same)
    · intro x hx
      rw [onlyReg k x (nonreg x hx) (off x hx),Nat.cast_zero,add_zero]
    · intro x hx q
      exact (mem_union.mp q).elim (nonreg x hx) (off x hx)
  · calc
      _ ≤ ∑ _x ∈ Frame.assigned P i, (3:ℝ) := by
        refine sum_le_sum fun x hx => perHigh k x ?_
        simp only [Frame.assigned,mem_filter] at hx
        exact hx.1
      _ ≤ 3*t := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (high i) (by norm_num)

end MultiTotal.Entry
