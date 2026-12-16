import MultiExpand.Mask
import MultiExpand.Shores
import MultiGroupBalance.Theorem

/-! Initial boundary estimates on the expanded parts. The mask selects
the retained names tested at a part. A grouped part uses its number of
representatives, an ordinary part uses its padding side, and a paired
part uses the coverage bound on its compressed shore. -/

namespace MultiTotal.Expand

open Finset Graph GroupBalance
open scoped Classical
noncomputable section

variable {V E W F Z : Type} [DecidableEq W] {H : Graph W F} {r : ℕ}

def Part (f : V → W) (K : Finset F) (j : ↥K ↪ E)
    (Y : H.Painting (Fin r)) (P : PairedParts W) (sides : Finset (Finset W))
    (d : ℕ) (γ : ℝ) (A : Finset V) (R : Finset E) (kind : Shortcut.PartType) (β : ℝ) : Prop :=
  ∃ (B : Finset W) (T : Finset F),
    (∀ x, x ∈ A ↔ f x ∈ B) ∧ T ⊆ K ∧ (∀ e : ↥K, j e ∈ R ↔ e.val ∈ T) ∧
    (kind.ungrouped →
      |(∑ c, (GroupBalance.count Y B T c : ℝ)) - (r:ℝ)*β*d| ≤ (2300+8200/γ)*d) ∧
    match kind with
    | .grouped t => B.card ≤ t
    | .ordinary => ∃ C ∈ sides, Across H B C T ∧ Disjoint B C ∧
        (∀ e ∈ T, ∀ x ∈ C, ¬H.Inc x e) ∧ (B.card:ℝ) ≤ C.card + β*d + 2
    | .paired => B ∈ P.parts ∧ (∑ c, (Y.coverage B c:ℝ)) ≤ β*(d:ℝ)^2

namespace Part

variable [Fintype W] [Fintype Z] [DecidableEq E] {G : Graph V E} {D : Graph W Z}
    {f : V → W} {K : Finset F} {j : ↥K ↪ E} {Y B' : H.Painting (Fin r)}
    {P : PairedParts W} {sides : Finset (Finset W)} {U : Finset W}
    {weight : W → W → ℝ} {d : ℕ} {γ η b β : ℝ}
    {A : Finset V} {R : Finset E} {kind : Shortcut.PartType}
    (p : Part f K j Y P sides d γ A R kind β)
    (h : Names G H f K j) (good : GroupBalance.Balanced D U sides Y P weight d γ η b B')

include p h good

theorem each [Fintype F]
    (large : 3*10^8*(d:ℝ)^((1:ℝ)/3) ≤ (d:ℝ)^((7:ℝ)/8)) (c : Fin r) :
    Shortcut.boundaryHits G R (classes K j B' c) A ≤
      kind.cap (Fintype.card (Fin r)) d β + (d:ℝ)^((7:ℝ)/8) := by
  obtain ⟨B,T,eq,sub,mapped,_,info⟩ := p
  rw [h.mask B' A B eq T sub R mapped, Fintype.card_fin]
  cases kind with
  | grouped t =>
    have size : B.card ≤ t := info
    exact (Nat.cast_le.mpr ((good.size B T c).trans size)).trans
      (le_add_of_nonneg_right (by positivity))
  | ordinary =>
    obtain ⟨C,mem,across,dis,off,offset⟩ := info
    exact (good.padding B C mem T across dis off β offset c).trans
      (add_le_add le_rfl large)
  | paired =>
    obtain ⟨mem,load⟩ := info
    exact ((Nat.cast_le.mpr (count_le B' B T c)).trans (good.boundary B mem β load c)).trans
      (le_add_of_nonneg_right (by positivity))

theorem all (ungrouped : kind.ungrouped) :
    |(∑ c, Shortcut.boundaryHits G R (classes K j B' c) A) -
      Fintype.card (Fin r) * β*d| ≤ (2300+8200/γ)*d := by
  obtain ⟨B,T,eq,sub,mapped,total,_⟩ := p
  simp_rw [h.mask B' A B eq T sub R mapped]
  rw [Fintype.card_fin, ← Nat.cast_sum, good.totals, Nat.cast_sum]
  exact total ungrouped

end Part
end
end MultiTotal.Expand
