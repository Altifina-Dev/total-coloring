import TotalColoring.BalanceOrdinary
import TotalColoring.BalanceAgreement

/-! Section 6. The total signed error is strictly smaller than the
early palette. On ordinary cores the spare allowance absorbs the
rounding error in the number of ports. -/

namespace TotalColoring.Host.Parts

open Finset Round Kempe
open scoped Classical

theorem balance_scale (γ s : ℝ) (gp : 0 < γ) (large : 128 < γ * s) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ r : ℕ, d ≤ 2 * r →
      32 * d / (γ * s) + 2 * (d : ℝ) ^ ((9 : ℝ) / 10) < r := by
  refine ⟨8 ^ 10, ?_⟩
  intro d hd r half
  have high : (8 : ℝ) ^ 10 ≤ d := by exact_mod_cast hd
  have dp : (0 : ℝ) < d := lt_of_lt_of_le (by norm_num) high
  have sp : 0 < s := pos_of_mul_pos_right (by linarith only [large] : 0 < γ * s) gp.le
  have main : 32 * d / (γ * s) < (d : ℝ) / 4 := by
    rw [div_lt_iff₀ (mul_pos gp sp)]
    linarith only [mul_lt_mul_of_pos_left large dp]
  have base : 8 ≤ (d : ℝ) ^ ((1 : ℝ) / 10) := by
    calc
      (8 : ℝ) = (8 ^ 10 : ℝ) ^ ((1 : ℝ) / 10) := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 8)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) high (by norm_num)
  have tail : 8 * (d : ℝ) ^ ((9 : ℝ) / 10) ≤ d := by
    refine (mul_le_mul_of_nonneg_right base (Real.rpow_nonneg dp.le _)).trans_eq ?_
    rw [← Real.rpow_add dp, show (1 : ℝ) / 10 + 9 / 10 = 1 by norm_num, Real.rpow_one]
  have half' : (d : ℝ) ≤ 2 * r := by exact_mod_cast half
  linarith only [main, tail, half']

namespace Classes

variable {V I C : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L γ s : ℝ} {d r : ℕ} {R : P.Rows G L d}
    {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    {T : Finset (Finset (P.Vertex G L d))} {J : Fin r → SimpleGraph (P.Vertex G L d)}
    (h : P.Classes G R Q T J γ s)
    (B : Oriented.System.Classes (selected (fun c => P.strip G L d (J c))) C)

include h

theorem ordinary_row (reg : G.IsRegularOfDegree d) (ready : Ready L d) (bounds : P.Bounds G d L)
    (c : C) (i : I) (ordinary : P.opposite i = i)
    (miss : (((P.shortSet G L d i).filter (B.free c)).card : ℝ) ≤
      2 * 85 ^ 4 * (d : ℝ) ^ ((1 : ℝ) / 3)) :
    P.boundaryCount G (B.colorGraph c) i ≤
      (P.load G i : ℝ) / d + 3 * 85 ^ 4 * (d : ℝ) ^ ((1 : ℝ) / 3) := by
  have dp : (0 : ℝ) < d := by exact_mod_cast ready.pos
  have one : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d from ready.pos)
  have base := Real.one_le_rpow one (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have ports : Fintype.card (P.Port G d i) < 2 * d := by
    simp only [Port, Fintype.card_prod, Fintype.card_fin, factor, ordinary, ↓reduceIte]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ ready.pos) (by decide)
  have off : (P.offset G d i : ℝ) ≤ (P.load G i : ℝ) / d + 2 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ dp]
    have eq := congrArg (Nat.cast : ℕ → ℝ) (P.load_ports G reg i)
    rw [Nat.cast_add, Nat.cast_mul] at eq
    have le : (Fintype.card (P.Port G d i) : ℝ) < 2 * d := by exact_mod_cast ports
    linarith only [eq, le]
  linarith only [h.ordinary_count B reg ready bounds c i, off, miss, base]

theorem paired_count (c : C) (i : I) (paired : P.opposite i ≠ i) :
    B.count c (P.originalPart G L d i) = P.boundaryCount G (B.colorGraph c) i := by
  apply P.count_of_original G B c i
  intro x hx y e
  obtain ⟨j, hj⟩ := B.sub e
  have long : Sum.inl x ∈ P.longSet G L d i := (P.mem_longSet G i _).mpr ⟨.inl ⟨x, hx⟩, rfl⟩
  have base := P.outside_base G R (J j) (h.edges j) i _ long y hj.1
    (fun short => hj.2.2 (P.aux_short G i paired y short))
  rcases y with y | w
  · exact ⟨y, rfl⟩
  · exact False.elim base

theorem paired_boundary
    (B : Oriented.System.Classes (selected (fun c => P.strip G L d (J c))) (Fin r))
    (full : B.covers) (pr : 0 < r)
    (good : Smooth B (P.fineParts G L d) (P.pairedCores G L d) (P.pairedFlip G L d))
    (i : I) (paired : P.opposite i ≠ i) (c : Fin r) :
    P.boundaryCount G (B.colorGraph c) i ≤ 2 + (P.load G i : ℝ) / r := by
  rw [← h.paired_count B c i paired]
  exact h.paired_row B full pr good i paired c

end Classes
end TotalColoring.Host.Parts
