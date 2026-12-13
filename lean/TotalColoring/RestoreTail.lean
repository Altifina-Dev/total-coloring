import TotalColoring.SelectionLocalOpen
import TotalColoring.RestoreTailBudget

/-! A sum of independent indicator variables with mean at most Cd.
Treat success of each indicator as the opening of that coordinate
and apply the existing product moment bound. -/

namespace TotalColoring.Restore

open Finset Selection Real
open scoped Classical

private theorem quadratic {h : ℝ} (nn : 0 ≤ h) (le : h ≤ 1) :
    exp h ≤ 1 + h + h ^ 2 := by
  have small : |h| ≤ 1 := by rwa [abs_of_nonneg nn]
  have bound := (abs_le.mp (Real.exp_bound small (by decide : 0 < 2))).2
  rw [sq_abs] at bound
  norm_num [sum_range_succ, Nat.factorial] at bound
  linarith only [bound, sq_nonneg h]

private def indicators {P A : Type} (f : P → A → Prop) : Schedule P A where
  adj _ := ∅
  symm _ _ h := (notMem_empty _ h).elim
  opened := f
  trial _ _ _ := False
  coin _ _ _ := False
  success _ _ _ h := h.elim
  available _ _ _ := True
  local_rule _ _ _ _ _ _ := Iff.rfl

theorem tail (p : ℕ) (C : ℝ) (cp : 1 ≤ C) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {P A : Type} [Fintype P] [DecidableEq P] [Fintype A]
      (D : Selection.Source P A) (f : P → A → Prop) (m : ℝ),
      (∑ i, ∑ a, if f i a then D.atom i a else 0) ≤ m → m ≤ C * d →
      D.law.prob (fun x => m + Split.err d < ((univ.filter fun i => f i (x i)).card : ℝ)) *
        (d : ℝ) ^ (2 * p + 2) ≤ 1 := by
  obtain ⟨D₀, ready⟩ := tail_budget (2 * p + 2) C cp
  refine ⟨D₀, ?_⟩
  intro d hd P A _ _ _ D f m mean cap
  obtain ⟨h, hn, hl, budget⟩ := ready d hd
  have mn : 0 ≤ m := by
    refine le_trans ?_ mean
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro a _
    split
    · exact D.nonneg i a
    · exact le_rfl
  let k := ⌈m + Split.err d⌉₊
  have level : m + Split.err d ≤ (k : ℝ) := Nat.le_ceil _
  have exponent : (exp h - 1) * m - h * k ≤ h ^ 2 * (C * d) - h * Split.err d := by
    linarith only [mul_le_mul_of_nonneg_right (quadratic hn hl) mn,
      mul_le_mul_of_nonneg_left cap (sq_nonneg h), mul_le_mul_of_nonneg_left level hn]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg d) _)) budget
  refine le_trans ?_ (Real.exp_le_exp.mpr exponent)
  refine le_trans ?_ (D.open_tail (indicators f) univ hn mean k)
  exact D.law.prob_mono (fun x hx => Nat.ceil_le.mpr hx.le)

end TotalColoring.Restore
