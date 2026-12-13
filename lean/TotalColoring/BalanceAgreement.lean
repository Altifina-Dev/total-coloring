import TotalColoring.BalanceLoad
import TotalColoring.BalanceScore

/-! Discrepancy on a paired core after any recoloring with the
two balance properties. Either choice of positive side gives the
same absolute bounds. -/

namespace TotalColoring.Kempe

open Finset Oriented.System
open scoped Classical

variable {V C : Type} [Fintype C] [DecidableEq V] {G : SimpleGraph V} {A : Classes G C}
    {fine coarse : Finset (Finset V)} {flip : V → Prop} {S T : Finset V}

theorem Smooth.either (good : Smooth A fine coarse flip) (mem : S ∪ T ∈ coarse)
    (sep : Disjoint S T)
    (signs : ((∀ x ∈ S, ¬flip x) ∧ (∀ x ∈ T, flip x)) ∨
      ((∀ x ∈ S, flip x) ∧ (∀ x ∈ T, ¬flip x)))
    (small : |∑ c, A.discrepancy S T c| < Fintype.card C) :
    (∀ c, |A.discrepancy S T c| ≤ 2) ∧ ∑ c, |A.discrepancy S T c| ≤ Fintype.card C := by
  rcases signs with ⟨l,r⟩ | ⟨l,r⟩
  · exact good.limit mem sep l r small
  have neg (c) : A.discrepancy S T c = -A.discrepancy T S c := by
    unfold Classes.discrepancy
    ring
  simp_rw [neg, sum_neg_distrib, abs_neg] at small
  simp_rw [neg, abs_neg]
  exact good.limit (by rw [union_comm]; exact mem) sep.symm r l small

end TotalColoring.Kempe

namespace TotalColoring.Host.Parts.Classes

open Finset Round Kempe
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L γ s : ℝ} {d r : ℕ} {R : P.Rows G L d}
    {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    {T : Finset (Finset (P.Vertex G L d))} {J : Fin r → SimpleGraph (P.Vertex G L d)}
    (out : P.Classes G R Q T J γ s)
    (B : Oriented.System.Classes (selected (fun c => P.strip G L d (J c))) (Fin r))
    (full : B.covers)

include out full

theorem paired_total (i : I) (paired : P.opposite i ≠ i) :
    (∑ c, B.discrepancy (P.originalPart G L d i) (P.originalPart G L d (P.opposite i)) c) =
      ∑ c, (P.boundaryCount G (J c) i - P.boundaryCount G (J c) (P.opposite i) -
        ((P.part i).card : ℝ) + (P.part (P.opposite i)).card) := by
  rw [discrepancy_total B out.physical full out.physical_covers]
  have opp : P.opposite (P.opposite i) ≠ P.opposite i := by rw [P.inv]; exact paired.symm
  apply sum_congr rfl
  intro c _
  rw [Oriented.System.Classes.discrepancy, originalPart, originalPart,
    out.physical_count c i paired, out.physical_count c _ opp, card_map, card_map]
  ring

theorem paired_balanced (reg : G.IsRegularOfDegree d) (ready : Ready L d)
    (h : P.Bounds G d L) (gp : 0 < γ) (gl : γ ≤ 1) (rd : r ≤ d)
    (small : 32*d/(γ*s) + 2*(d : ℝ)^((9:ℝ)/10) < r)
    (good : Smooth B (P.fineParts G L d) (P.pairedCores G L d) (P.pairedFlip G L d))
    (i : I) (paired : P.opposite i ≠ i) :
    let φ := B.discrepancy (P.originalPart G L d i) (P.originalPart G L d (P.opposite i))
    (∀ c, |φ c| ≤ 2) ∧ ∑ c, |φ c| ≤ r := by
  have result := good.either (S := P.originalPart G L d i)
    (T := P.originalPart G L d (P.opposite i)) (P.originalCore_mem G L d i paired)
    (P.paired_disjoint G L d i paired) (P.paired_signs G L d i paired)
  rw [out.paired_total B full i paired, Fintype.card_fin] at result
  exact result (((out.totals reg ready h gp gl rd).2 i paired).trans_lt small)

theorem paired_row (pr : 0 < r)
    (good : Smooth B (P.fineParts G L d) (P.pairedCores G L d) (P.pairedFlip G L d))
    (i : I) (paired : P.opposite i ≠ i) (c : Fin r) :
    B.count c (P.originalPart G L d i) ≤ 2 + (P.load G i : ℝ) / r := by
  simpa only [Fintype.card_fin] using good.row (P.originalPart_mem G L d i paired)
    (by simpa only [Fintype.card_fin] using pr) (out.count_le_load B full i paired) c

end
end TotalColoring.Host.Parts.Classes
