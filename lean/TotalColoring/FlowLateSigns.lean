import TotalColoring.FlowLateNumbers
import TotalColoring.FlowBoundaryInitial
import TotalColoring.KempeBoundary
import TotalColoring.KernelGeometry

/-! The two parts of a paired core have identical retained edge
volumes. Applying the balance of the late colors to the complementary
volumes controls the signed differences across the full palette. -/

namespace TotalColoring.Host.Parts

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V I C : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L γ s η κ δ : ℝ} {d r p : ℕ}

abbrev images (L : ℝ) (d : ℕ) :=
  P.familyImage (.inl : V ↪ P.Vertex G L d)

def Signed [Fintype C] (A : Oriented.System.Classes (P.physical G L d) C) : Prop :=
  ∀ i, P.opposite i ≠ i →
    let φ := A.discrepancy (P.originalPart G L d i) (P.originalPart G L d (P.opposite i))
    (∑ c, |φ c|) ≤ 11/10*(d:ℝ) + 1/100*P.width i ∧
    (P.width i ≤ 2*d → ∀ c, |φ c| ≤ pairCap)

variable {P G} (reg : G.IsRegularOfDegree d) (sizes : P.PairSizes G d η)

omit [Fintype I] in
include reg sizes in
theorem PairSizes.difference (L : ℝ) (i : I) (hi : P.opposite i ≠ i) :
    |((P.originalPart G L d i).card : ℝ) - (P.originalPart G L d (P.opposite i)).card| ≤ η*d := by
  simp only [originalPart,card_map]
  have first := sizes.width_high reg i hi
  have second := sizes.width_high reg _ (P.inv.injective.ne hi)
  rw [width,P.inv,max_comm] at second
  rw [width] at first
  exact abs_sub_le_iff.mpr ⟨by linarith only [(max_le_iff.mp second).1],
    by linarith only [(max_le_iff.mp first).2]⟩

variable (M : Oriented.System.Classes (P.physical G L d) (Fin r))
    (N : Oriented.System.Classes M.remainder (Fin p))
    (full : N.covers) (bal : Kempe.Balanced N (P.images G L d))

include reg sizes full bal

theorem join_signed (card : r + p = d + 2) (rd : r ≤ d) (scale : SignScale γ s η κ δ d p)
    (bounds : ∀ i, P.opposite i ≠ i →
      let φ := M.discrepancy (P.originalPart G L d i) (P.originalPart G L d (P.opposite i))
      (∑ c, |φ c|) ≤ r + (κ + 4*δ)*P.width i ∧
      |∑ c, φ c| ≤ (κ + 4*δ)*P.width i + 32*d/(γ*s) + 2*(d:ℝ)^((9:ℝ)/10))
    (single : ∀ i, P.opposite i ≠ i → ∀ c,
      |M.discrepancy (P.originalPart G L d i) (P.originalPart G L d (P.opposite i)) c| ≤
        2 + (11 + 6*85^4) * ⌈P.width i / d⌉₊) :
    P.Signed G (M.join N) := by
  intro i hi φ
  let U := P.originalPart G L d i
  let W := P.originalPart G L d (P.opposite i)
  have vol : volume (P.physical G L d) U - volume (P.physical G L d) W =
      (d:ℝ) * ((U.card : ℝ) - W.card) := by
    unfold U W
    rw [P.physical_volume G,P.physical_volume G,P.load_difference G reg]
    simp only [originalPart,card_map]
  have count : Fintype.card (Fin r) + Fintype.card (Fin p) = d + 2 := by simpa using card
  have us : U ∈ P.images G L d := P.image_mem _ _
  have ws : W ∈ P.images G L d := P.image_mem _ _
  have pos : 0 ≤ P.width i := (div_nonneg (Nat.cast_nonneg _) (by norm_num)).trans
    (sizes.width_low i hi)
  obtain ⟨all,sig⟩ := bounds i hi
  have diff := sizes.difference reg L i hi
  have late : 0 < Fintype.card (Fin p) := by rw [Fintype.card_fin]; omega
  constructor
  · have combined := M.join_discrepancy_sum N full bal late count us ws vol
    rw [Fintype.card_fin] at combined
    exact combined.trans (scale.total rd pos all sig diff)
  intro small c
  refine M.join_discrepancy_bound N full bal late count us ws vol (by norm_num [pairCap])
    (fun col => scale.individual small (single i hi col)) ?_ c
  rw [Fintype.card_fin]
  exact scale.slack pos small sig diff

end
end TotalColoring.Host.Parts
