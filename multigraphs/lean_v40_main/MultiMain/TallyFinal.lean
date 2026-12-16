import MultiMain.TallyEquation
import MultiMain.TallyBounds

/-! The two estimates in the fourth assertion of Theorem 5.2.
Each h counts incidences in a named matching, so colors on two
parallel names enter separately and an internal name counts twice. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N r : ℕ} (Q : G.PadGraphs P N d)
    (C : Finset (G.padHost P Q).EdgeType) (J : SimpleGraph (G.PadVertex P N d))
    [DecidableRel J.Adj] (U : Fin r → Finset (↥C ⊕ J.edgeSet)) {γ η : ℝ}

local notation "H" => onHost G P Q C J
local notation "hPart" => boundaryCount G P Q C J U

def signedCount (i : I) (j : Fin r) : ℝ :=
  ((hPart) i j : ℝ) - (hPart) (P.opposite i) j - (((P.part i).card : ℝ) - (P.part (P.opposite i)).card)

structure Counts (γ η : ℝ) : Prop where
  part : ∀ i, |(∑ j, ((hPart) i j : ℝ)) - r * density G P d i * d| ≤ (14*(N:ℝ)+50000/γ)*d
  pair : ∀ i, P.opposite i ≠ i →
    |∑ j, signedCount G P Q C J U i j| ≤ 20*η*d + 2*(d:ℝ)^((9:ℝ)/10)

theorem final_counts (ready : Ready N d) (bounds : G.PadBounds P N d)
    (reg : ∀ x, G.deg x = d) (gp : 0 < γ) (gl : γ ≤ 1) (rd : r ≤ d)
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (safe : ∀ x y, J.Adj x y → NewPair ((G.padHost P Q).view univ)
       (side G P N d true) (side G P N d false) x y)
    (thin : ∀ j, (H).Matching (U j)) (dis : Pairwise fun i j => Disjoint (U i) (U j))
    (tot : Totals G P Q (Round.missed (H) U) γ η) :
    Counts G P Q C J U γ η := by
  have eq := tally_identity G P Q C J U ready bounds pads safe thin
  have old := used_old G P Q C J U
  have sep : Pairwise fun i j => Disjoint (usedBase G P Q C J U i) (usedBase G P Q C J U j) :=
    fun _ _ ne => (dis ne).mono inter_subset_left inter_subset_left
  constructor
  · intro i
    have cap : (∑ j, (auxCount G P Q C J U i j : ℝ)) ≤ 2*(d:ℝ) := by
      exact_mod_cast (show (∑ j, auxCount G P Q C J U i j) ≤ 2*d from
        port_total G P Q J C _ sep old ready.pos i)
    obtain ⟨low,high⟩ := offset_density G P reg ready.pos i
    refine tally_bound (eq i) (by positivity) cap low high ?_ gp gl (Nat.cast_nonneg _)
      (Nat.cast_le.mpr rd) (Nat.cast_nonneg _)
    have nn (b : Bool) : 0 ≤ totalMiss G P (Round.missed (H) U) i b := by
      unfold totalMiss
      positivity
    rw [abs_le]
    constructor <;> linarith only [tot.sides i true,tot.sides i false,nn true,nn false]
  · intro i hi
    have other : P.opposite (P.opposite i) ≠ P.opposite i := by
      rw [P.inv]
      exact Ne.symm hi
    have aux : (∑ j, (auxCount G P Q C J U i j : ℝ)) =
        ∑ j, (auxCount G P Q C J U (P.opposite i) j : ℝ) :=
      sum_congr rfl fun j _ => Nat.cast_inj.mpr (port_tally G P Q J C _ (old j) i)
    simp only [signedCount,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← mul_sub]
    exact tally_pair (eq i) (eq (P.opposite i)) aux (offset_difference G P reg ready.pos i)
      (tot.difference i hi) (tot.difference _ other)

end
end MultiTotal.Stage
