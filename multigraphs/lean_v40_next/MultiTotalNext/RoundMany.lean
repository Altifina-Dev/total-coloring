import MultiTotalNext.RoundDivide

/-! Repeated halving on named edges. Both children are retained at each
split. This gives a partition of the original edge names into the required
number of factors, with the errors of v66 SplitMany. -/

namespace MultiTotal.Factor

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq I]
    {j k N : ℕ} {G : Graph V E} {F H U : Finset E} {lab : V → E → I}

structure Piece (G : Graph V E) (lab : V → E → I) (F H : Finset E) (j k N : ℕ) : Prop where
  reg : ∀ x, (G.star H x).card = k
  classes : ∀ x i, |(classCount G lab H x i : ℝ) - (classCount G lab F x i : ℝ) / 2 ^ j| ≤ 2
  dev : ∀ S : Finset V, S.card ≤ N →
    |((G.inside S ∩ H).card : ℝ) - ((G.inside S ∩ F).card : ℝ) / 2 ^ j| ≤
      (43 / 2 : ℝ) * err k * S.card

theorem Piece.step (old : Piece G lab F H j (2 * k) N)
    (next : Child G lab H U (2 * k) N)
    (pos : 0 < k) : Piece G lab F U (j + 1) k N := by
  refine ⟨by simpa using next.reg, ?_, ?_⟩
  · intro x i
    rw [pow_succ, ← div_div]
    have a := abs_le.mp (next.classes x i)
    have b := abs_le.mp (old.classes x i)
    apply abs_le.mpr
    constructor <;> linarith only [a.1, a.2, b.1, b.2]
  · intro S hs
    rw [pow_succ, ← div_div]
    exact error_step pos (by positivity) (next.dev S hs) (old.dev S hs)

variable [Fintype V] [DecidableEq V] {d : ℕ} {L : ℝ}

theorem Divides.many (split : Divides I L d) (cap : (N : ℝ) ≤ L * d) (j : ℕ)
    (pos : 0 < k) (even : Even k) (low : (Real.log d) ^ 5 ≤ k)
    (high : 2 ^ j * k ≤ d) (G : Graph V E)
    (reg : ∀ x, (G.star F x).card = 2 ^ j * k) (lab : V → E → I) :
    ∃ (C : Type) (_ : Fintype C) (A : C → Finset E),
      Fintype.card C = 2 ^ j ∧ (∀ i, Piece G lab F (A i) j k N) ∧
      (∀ e, e ∈ F ↔ ∃ i, e ∈ A i) ∧ Pairwise (fun i z => Disjoint (A i) (A z)) := by
  induction j generalizing k with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => F, by simp,
      fun _ => ⟨by simpa using reg, ?_, ?_⟩, by simp, fun _ _ ne => False.elim (ne rfl)⟩
    · simp
    · intro S _
      simp only [pow_zero, div_one, sub_self, abs_zero]
      unfold err
      positivity
  | succ j ih =>
    simp only [pow_succ, mul_assoc] at reg high
    have low' := low.trans (Nat.cast_le.mpr (show k ≤ 2 * k by omega))
    obtain ⟨C, inst, H, card, good, cov, sep⟩ :=
      ih (by omega) (even_two_mul _) low' high reg
    have bound : 2 * k ≤ d := (Nat.le_mul_of_pos_left _ (by positivity)).trans high
    have four : 4 ∣ 2 * k := by rw [Nat.even_iff] at even; omega
    choose A sub first second using fun i =>
      split (2 * k) N cap low' bound four G (H i) (good i).reg lab
    let B (i : C × Bool) := if i.2 then H i.1 \ A i.1 else A i.1
    have inc (i : C × Bool) : B i ⊆ H i.1 := by
      unfold B
      split
      · exact sdiff_subset
      · exact sub _
    refine ⟨C × Bool, inferInstance, B, by simp [card, pow_succ], ?_, ?_, ?_⟩
    · rintro ⟨i, _ | _⟩
      · exact (good i).step (first i) pos
      · exact (good i).step (second i) pos
    · intro e
      rw [cov]
      constructor
      · rintro ⟨i, hi⟩
        by_cases h : e ∈ A i
        · exact ⟨(i, false), h⟩
        · exact ⟨(i, true), mem_sdiff.mpr ⟨hi, h⟩⟩
      · rintro ⟨i, hi⟩
        exact ⟨i.1, inc i hi⟩
    · intro i z ne
      by_cases eq : i.1 = z.1
      · rcases i with ⟨i, b⟩
        rcases z with ⟨z, c⟩
        change i = z at eq
        subst z
        cases b <;> cases c
        · exact False.elim (ne rfl)
        · exact apart_diff (H i) (A i)
        · exact (apart_diff (H i) (A i)).symm
        · exact False.elim (ne rfl)
      · exact (sep eq).mono (inc i) (inc z)

end
end MultiTotal.Factor
