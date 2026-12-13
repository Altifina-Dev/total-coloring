import TotalColoring.KernelRounded
import TotalColoring.KernelRoundOccupied
import TotalColoring.KernelCutMixed

/-! Rounding changes few vertices, and the complete paired
cores it leaves have few occupied vertices. -/

namespace TotalColoring.Host.Parts

open Finset StoppedWalk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℝ} {d : ℕ}

def Mixed (d : ℕ) (L ε β : ℝ) :=
  ∀ U : Finset V, (∀ x ∈ U, P.exterior x ∨ ∃ i, P.opposite i ≠ i ∧ x ∈ P.part i) →
    (∀ i, P.opposite i ≠ i → ∀ x ∈ P.part i, x ∈ U →
      P.part i ⊆ U ∧ P.part (P.opposite i) ⊆ U) →
    ε*d ≤ ((U.filter P.exterior).card : ℝ) → (U.card : ℝ) ≤ L*d →
    β*d*U.card ≤ Extraction.cut G U

def Rich (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]
    (W : Finset (P.Vertex G L d)) (m e b : ℝ) :=
  ∀ U : Finset (P.Vertex G L d), (U.card : ℝ) ≤ m*d →
    e*d ≤ ((U ∩ W).card : ℝ) → b*d ≤ cut (P.transition G Q) U

structure TestScale (L γ η ε β m e b : ℝ) (N d : ℕ) : Prop where
  pos : 0 < b
  width : 2.5 * b ≤ m
  window : ∀ a : ℕ, (a : ℝ) ≤ 2*m*d → a ≤ N
  scale : (5 + 46 * Split.err d) * (N : ℝ) ≤ γ * b * d ^ 2 / 2
  length : 2*m ≤ L
  live : 12*m*η + 2.5*b ≤ e/2
  ext : 8*b ≤ e/4
  mix : ε ≤ e/4
  gap : 56*b < β*e
  base : 0 < β

variable {C : Type} {F : SimpleGraph (P.Vertex G L d)} (B : Oriented.System.Classes F C)

theorem target_upper (c : C) (T : Finset (P.Vertex G L d)) :
    ((T ∩ P.targets G B c).card : ℝ) ≤ ((T ∩ P.liveZone G L d).card : ℝ) +
      B.count c (T \ P.liveZone G L d) := by
  let S := (T \ P.liveZone G L d).filter fun x => ¬B.free c x
  have sub : T ∩ P.targets G B c ⊆ (T ∩ P.liveZone G L d) ∪ S := by
    intro x hx
    obtain ⟨hit,mem⟩ := mem_inter.mp hx
    by_cases live : x ∈ P.liveZone G L d
    · exact mem_union_left _ (mem_inter.mpr ⟨hit,live⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hit,live⟩,
      (mem_filter.mp ((mem_union.mp mem).resolve_left live)).2⟩)
  have size := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.cast_add] at size
  exact size

end
end TotalColoring.Host.Parts

namespace TotalColoring

open Host
open scoped Classical

theorem Prepared.mixed {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d K J : ℕ} {μ w L r ε : ℝ} {σ α : ℕ → ℝ} {A P : Finset (Finset V)}
    {parts : Finset V → Finset (Finset V)}
    (data : Prepared G d μ w L r ε σ α K J A P parts) (reg : G.IsRegularOfDegree d) :
    data.f.family.Mixed G d L ε (r^2) := data.mixed_cut reg

end TotalColoring
