import MultiGroup.Names
import MultiGroup.Capacity
import MultiMain.Geometry
import MultiTotalNext.PadExtraction

/-! Representative classes on the original small parts of
the extraction, including exact counts of boundary incidences. -/

namespace MultiTotal.Group

open Finset Graph Graph.Selection
open scoped Classical
noncomputable section

variable {p : ℕ} {γ : ℝ}

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β g r a θ η : ℝ} (X : G.Extraction D n N J α r a β g)
    (c : Cutoffs N n)

local notation "P" => X.later.hostParts (X.later.tests c) X.bound X.positive X.first

variable {R : Finset E}

theorem small_ordinary (all : X.Conclusions c θ) (reg : ∀ x, G.deg x = D)
    (cost : 3*rate N n ≤ η) (tiny : 400*c.θ < γ) (pal : γ*D ≤ p)
    (gp : 0 < γ) (gl : γ ≤ 1) (en : 0 ≤ η) (scale : η ≤ γ^4/10^12)
    (large : 200200 ≤ γ*D) {i : ↥X.A ⊕ X.later.idx} (small : X.smallPart c i)
    (sub : R ⊆ G.keptEdges (P)) :
    100 * count (incidences G R ((P).part i)) p 0 ≤ p ∧
    ∃ f : V → Fin (count (incidences G R ((P).part i)) p 0), Valid G R ((P).part i) p f := by
  obtain ⟨tot,deg⟩ := small_capacity X c all reg cost tiny pal small sub
  have pos : 0 < (p:ℝ) := by linarith only [large,pal]
  refine ⟨count_upper gp gl en scale large pal ?_ ?_,
    ordinary_classes G R pos le_rfl (fun x hx => (deg x hx).le)⟩
  · unfold incidences
    linarith only [tot, Nat.cast_nonneg (α := ℝ)
      (∑ x ∈ (P).part i, (G.star R x).card)]
  · rw [Nat.cast_zero]
    exact mul_nonneg en (Nat.cast_nonneg _)

theorem small_paired (all : X.Conclusions c θ) (reg : ∀ x, G.deg x = D)
    (cost : 3*rate N n ≤ η) (tiny : 400*c.θ < γ) (pal : γ*D ≤ p)
    (gp : 0 < γ) (gl : γ ≤ 1) (en : 0 ≤ η) (scale : η ≤ γ^4/10^12)
    (large : 200200 ≤ γ*D) {i : ↥X.A ⊕ X.later.idx} (small : X.smallPart c i)
    (sub : R ⊆ G.keptEdges (P)) {s : ℤ} (size : (s.natAbs:ℝ) ≤ η*D) :
    100 * count (incidences G R ((P).part i) + incidences G R ((P).part ((P).opposite i))) p s.natAbs ≤ p ∧
    ∃ (f : V → Fin (leftCount (incidences G R ((P).part i) + incidences G R ((P).part ((P).opposite i))) p s))
      (g : V → Fin (rightCount (incidences G R ((P).part i) + incidences G R ((P).part ((P).opposite i))) p s)),
        Valid G R ((P).part i) p f ∧ Valid G R ((P).part ((P).opposite i)) p g := by
  obtain ⟨tot,deg⟩ := small_capacity X c all reg cost tiny pal small sub
  obtain ⟨tot',deg'⟩ := small_capacity X c all reg cost tiny pal
    ((small_opposite X c i).mpr small) sub
  have pos : 0 < (p:ℝ) := by linarith only [large,pal]
  refine ⟨count_upper gp gl en scale large pal ?_ size,
    paired_classes G R pos le_rfl ?_ s⟩
  · rw [Nat.cast_add]
    unfold incidences
    linarith only [tot,tot']
  · intro x hx
    rcases mem_union.mp hx with h|h
    · exact (deg x h).le
    · exact (deg' x h).le

end
end MultiTotal.Group
