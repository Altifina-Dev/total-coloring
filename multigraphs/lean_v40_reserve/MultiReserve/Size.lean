import MultiStep.Pair
import MultiTotalNext.PadSelected
import MultiTotalNext.Extraction

/-!
## Size of the paired sides

A vertex of one part has almost d retained incidences. At most two
can have any fixed opposite endpoint. The original selected sides
are nonempty and absorption keeps all of their vertices.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical

variable {V E I : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (P : Parts I V) {N d : ℕ}

theorem paired_opposite_size (bounds : G.PadBounds P N d) (hm : G.mu ≤ 2)
    (i : I) (hi : P.opposite i ≠ i) (hne : (P.part i).Nonempty) :
    0.49 * (d : ℝ) ≤ ((P.part (P.opposite i)).card : ℝ) := by
  obtain ⟨x, hx⟩ := hne
  have eq : G.retainedPart P i = G.across (P.part i) (P.part (P.opposite i)) := by
    ext e
    simp only [retainedPart, across, mem_filter]
    tauto
  have lower := bounds.degree i x hx
  rw [eq, ← G.edgeTo_across (.inr (P.disjoint _ _ hi.symm)) hx] at lower
  have upper : G.edgeTo (P.part (P.opposite i)) x ≤
      ((P.part (P.opposite i)).card : ℝ) * 2 := by
    calc
      _ ≤ ∑ _y ∈ P.part (P.opposite i), (2 : ℝ) := by
        apply sum_le_sum
        intro y _
        exact_mod_cast (G.bundle_le x y).trans hm
      _ = _ := by simp
  linarith only [lower, upper, Nat.cast_nonneg d (α := ℝ)]

theorem paired_width (bounds : G.PadBounds P N d) (hm : G.mu ≤ 2)
    (i : I) (hi : P.opposite i ≠ i) (hne : (P.part i).Nonempty) :
    0.49 * (d : ℝ) ≤ Walk.width (P.part i) (P.part (P.opposite i)) :=
  le_max_of_le_right (G.paired_opposite_size P bounds hm i hi hne)

namespace Extraction

variable {G} [DecidableRel G.underlying.Adj] {n J : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ}
    (X : G.Extraction d n N J α r a β γ) (T : X.later.Tests)

local notation "H" => X.later.hostParts T X.bound X.positive X.first

theorem paired_nonempty (i : ↥X.A ⊕ X.later.idx) (hi : (H).opposite i ≠ i) :
    ((H).part i).Nonempty := by
  rcases i with s | j
  · exact (hi rfl).elim
  · have old : (X.later.part j).Nonempty :=
      card_pos.mp ((X.later.data j.val.1).positive j.val.2)
    exact old.mono ((X.later.absorb T).old_sub G d j)

theorem paired_width (bounds : G.PadBounds (H) N d) (hm : G.mu ≤ 2)
    (i : ↥X.A ⊕ X.later.idx) (hi : (H).opposite i ≠ i) :
    0.49 * (d : ℝ) ≤ Walk.width ((H).part i) ((H).part ((H).opposite i)) :=
  G.paired_width (H) bounds hm i hi (X.paired_nonempty T i hi)

end Extraction
end MultiTotal.Graph
