import TotalColoring.HostBase
import TotalColoring.HostUnion

/-!
# Regularity and contact bounds for the replacement host

A vertex outside all blocks keeps its original degree. Each long-side
vertex receives its prescribed nonvirtual degree, and every short-side
vertex has only virtual neighbors.
-/

namespace TotalColoring.Host.Parts

open SimpleGraph Finset Extraction
open scoped Classical

noncomputable section

variable {I V : Type} (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]

variable [Fintype I] [Fintype V] {L : ℝ} {d : ℕ} (R : P.Rows G L d)

theorem block_degree (i : I) (x : P.Block G L d i) :
    (P.virtuals G R).degree (P.embed G L d i x) = (virtual (R i)).degree x :=
  join_degree _ (fun j => virtual (R j)) (P.separate G L d) i x

theorem host_regular (reg : G.IsRegularOfDegree d)
    (pad : ∀ i, Padding L d (P.prescribed G L d i) (R i)) :
    (P.host G R).IsRegularOfDegree d := by
  intro v
  refine (sup_degree _ _ (P.edge_disjoint G R) v).trans ?_
  by_cases hv : ∃ i x, P.embed G L d i x = v
  · obtain ⟨i, x, rfl⟩ := hv
    rw [P.block_degree G R]
    rcases x with x | z
    · rw [P.base_long, add_comm, (pad i).long]
    · rw [P.base_short, zero_add, (pad i).short]
  · have away : ∀ i x, P.embed G L d i x ≠ v := fun i x he => hv ⟨i, x, he⟩
    rw [virtuals, join_degree_zero _ _ away, add_zero]
    obtain ⟨x, rfl, hx⟩ := P.outside G away
    rw [P.base_original, P.outside_degree G hx, reg x]

theorem virtual_lower (r : Ready L d) (reg : G.IsRegularOfDegree d)
    (h : P.Bounds G d L) (pad : ∀ i, Padding L d (P.prescribed G L d i) (R i))
    (i : I) (x : P.Block G L d i) :
    9 / 10 * (d : ℝ) ≤ (P.virtuals G R).degree (P.embed G L d i x) := by
  rw [P.block_degree]
  exact (pad i).minimum r (P.prescribed_data G r reg h i) x

theorem nonvirtual_bound (r : Ready L d) (reg : G.IsRegularOfDegree d)
    (h : P.Bounds G d L) (i : I) (x : P.Block G L d i) :
    ((P.base G L d).degree (P.embed G L d i x) : ℝ) ≤ d / 10000 + 1 := by
  rcases x with x | z
  · rw [P.base_long]
    exact (P.prescribed_data G r reg h i).cap x
  · rw [P.base_short, Nat.cast_zero]
    positivity

theorem virtual_bound (pad : ∀ i, Padding L d (P.prescribed G L d i) (R i))
    {U : Finset (P.Vertex G L d)} (small : (U.card : ℝ) ≤ L * d) :
    ∑ x ∈ U, degreeTo (P.virtuals G R) U x ≤
      1 / 20 * d * (inner (P.embed G L d) U).card := by
  apply join_bound _ (fun i => virtual (R i)) (P.separate G L d)
  intro i
  let T := pull (P.embed G L d) U i
  have cap : (T.card : ℝ) ≤ L * d := le_trans (by exact_mod_cast pull_card _ _ _) small
  change ∑ x ∈ T, degreeTo (virtual (R i)) T x ≤ 1 / 20 * d * T.card
  by_cases ne : T.Nonempty
  · rw [sum_degreeTo_self]
    linarith only [(pad i).sparse T ne cap]
  · rw [not_nonempty_iff_eq_empty.mp ne]
    simp

end

end TotalColoring.Host.Parts
