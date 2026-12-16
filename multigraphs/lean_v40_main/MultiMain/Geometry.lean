import MultiStages.LiftNames
import MultiTotalNext.PruneBoundary

/-!
# Part geometry used in the protection argument

An ordinary part retains its internal names. For a paired part, charge
the incidences remaining after removing all names joining the two sides.
This is the per-side bound on boundary incidences in Theorem 5.1.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] (G : Graph V E) (P : Parts I V)

structure Geometry (N d : ℕ) (θ₁ η : ℝ) : Prop where
  size : ∀ i, (P.part i).card ≤ (N + 2) * d
  ordinary : ∀ i, P.opposite i = i → 2 * (P.part i).card < d + 2 →
    (49/100 : ℝ) * d ≤ (P.part i).card ∧ (P.part i).card ≤ d ∧
    ((G.boundary (P.part i)).card : ℝ) ≤ η * d ^ 2 ∧
    ∀ x ∈ P.part i, ((G.star (G.boundary (P.part i)) x).card : ℝ) ≤ 2 * θ₁ * d
  paired : ∀ i, P.opposite i ≠ i →
    (∑ x ∈ P.part i, ((G.star (G.keptEdges P) x).card : ℝ)) ≤ η * d ^ 2

theorem star_kept_ordinary {i : I} (fix : P.opposite i = i) {x : V} (hx : x ∈ P.part i) :
    G.star (G.keptEdges P) x = G.star (G.boundary (P.part i)) x := by
  apply Subset.antisymm _ (filter_subset_filter _ (G.ordinary_boundary_kept P fix))
  intro e he
  obtain ⟨hit, inc⟩ := G.mem_star.mp he
  have off := (mem_filter.mp hit).2 i
  rw [G.retained_ordinary P i fix] at off
  refine G.mem_star.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, inc⟩
  intro eq
  apply off
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rcases inc with a | b
  · have mem := a.symm ▸ hx
    exact ⟨mem, eq.mp mem⟩
  · have mem := b.symm ▸ hx
    exact ⟨eq.mpr mem, mem⟩

theorem kept_sum_ordinary {i : I} (fix : P.opposite i = i) :
    (∑ x ∈ P.part i, ((G.star (G.keptEdges P) x).card : ℝ)) =
      (G.boundary (P.part i)).card := by
  rw [← Nat.cast_sum, ← Protect.sum_boundary]
  apply congrArg Nat.cast
  exact sum_congr rfl fun _ hx => congrArg card (G.star_kept_ordinary P fix hx)

theorem kept_missing {d : ℕ} (reg : ∀ x, G.deg x = d) {i : I} {x : V} (hx : x ∈ P.part i) :
    ((G.star (G.keptEdges P) x).card : ℝ) =
      (d : ℝ) - (G.star (G.retainedPart P i) x).card := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast (G.kept_degree P hx).trans (reg x)

end
end MultiTotal.Graph
