import MultiSide.Bridge
import TotalColoring.HostBoundary

/-! The two descriptions of a paired core have opposite discrepancies
and the same absolute discrepancies. The bounds therefore apply to
either choice of the first side. -/

namespace MultiTotal.Side

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J L : Type} [Fintype L] {G : Graph V E} {p z τ : ℕ} {θ b : ℝ}

theorem reversed {f : L → ℤ} (h : Bits.ReplacementBounds f p z τ θ) :
    Bits.ReplacementBounds (fun c => -f c) p z τ θ := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c
    simpa only [abs_neg] using h.single c
  · simpa only [abs_neg] using h.below
  · simpa only [abs_neg] using h.above
  · simpa only [Bits.signedMass,abs_neg] using h.lower
  · simpa only [Bits.signedMass,abs_neg] using h.upper

theorem reverse_offset (M : G.Painting L) (A B : Finset V)
    (h : Bits.ReplacementBounds (M.offset A B ((A.card:ℤ) - B.card)) p z τ θ) :
    Bits.ReplacementBounds (M.offset B A ((B.card:ℤ) - A.card)) p z τ θ := by
  have eq : M.offset B A ((B.card:ℤ) - A.card) =
      fun c => -M.offset A B ((A.card:ℤ) - B.card) c := by
    funext c
    unfold Graph.Painting.offset
    omega
  rw [eq]
  exact reversed h

theorem orient (P : Parts I V) (i : J → I) (M : G.Painting L)
    (h : Checks M (fun l => P.part (i l) ∪ P.part (P.opposite (i l)))
      (P.part ∘ i) (P.part ∘ P.opposite ∘ i) (fun l => P.opposite (i l) ≠ i l)
      (fun l => ((P.part (i l)).card:ℤ) - (P.part (P.opposite (i l))).card) p θ b)
    (nonempty : ∀ a, (P.part a).Nonempty) (a : I) (l : J)
    (eq : P.part (i l) ∪ P.part (P.opposite (i l)) = P.part a ∪ P.part (P.opposite a)) :
    (∀ c, (M.coverage (P.part a) c:ℝ) ≤ b) ∧
    (P.opposite a ≠ a → ∃ z τ, Bits.ReplacementBounds
      (M.offset (P.part a) (P.part (P.opposite a))
        (((P.part a).card:ℤ) - (P.part (P.opposite a)).card)) p z τ θ) := by
  obtain ⟨v,hv⟩ := nonempty a
  have mem : v ∈ P.part (i l) ∪ P.part (P.opposite (i l)) := by
    rw [eq]
    exact mem_union_left _ hv
  have side : a = i l ∨ a = P.opposite (i l) :=
    (mem_union.mp mem).imp (P.unique hv) (P.unique hv)
  by_cases same : P.opposite (i l) = i l
  · have ea : a = i l := side.elim id (fun e => e.trans same)
    subst a
    refine ⟨fun c => ?_,fun ne => (ne same).elim⟩
    simpa only [same,union_idempotent] using h.plain l (not_not.mpr same) c
  obtain ⟨bound,z,τ,data⟩ := h.both l same
  rcases side with rfl | rfl
  · exact ⟨fun c => (bound c).1,fun _ => ⟨z,τ,data⟩⟩
  · refine ⟨fun c => (bound c).2,fun _ => ⟨z,τ,?_⟩⟩
    rw [P.inv (i l)]
    exact reverse_offset M _ _ data

end
end MultiTotal.Side
