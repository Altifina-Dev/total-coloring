import TotalColoring.SplitDivision

/-! Repeated halving. The number of parts doubles at every step.
The two errors accumulate at different rates. -/

namespace TotalColoring.Split

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq I]
    {j k N : ℕ} {lab : V → V → I}

def Piece (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (lab : V → V → I) (j k N : ℕ) :=
  H.IsRegularOfDegree k ∧
  (∀ x i, |(classCount H lab x i : ℝ) - (classCount G lab x i : ℝ) / 2 ^ j| ≤ 2) ∧
  ∀ S : Finset V, S.card ≤ N →
    |edges H S - edges G S / 2 ^ j| ≤ (43 / 2 : ℝ) * err k * S.card

theorem Piece.step {G H K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
    (old : Piece G H lab j (2 * k) N) (next : Child H K lab (2 * k) N)
    (pos : 0 < k) : Piece G K lab (j + 1) k N := by
  refine ⟨by simpa using next.1, ?_, ?_⟩
  · intro x i
    rw [pow_succ, ← div_div]
    have a := abs_le.mp (next.2.1 x i)
    have b := abs_le.mp (old.2.1 x i)
    apply abs_le.mpr
    constructor <;> linarith
  · intro S hs
    rw [pow_succ, ← div_div]
    exact error_step pos (by positivity) (next.2.2 S hs) (old.2.2 S hs)

variable [DecidableEq V] {d : ℕ} {L : ℝ}

theorem Divides.many (split : Divides I L d) (cap : (N : ℝ) ≤ L * d) (j : ℕ)
    (pos : 0 < k) (even : Even k) (low : (Real.log d) ^ 5 ≤ k)
    (high : 2 ^ j * k ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree (2 ^ j * k)) (lab : V → V → I) :
    ∃ (C : Type) (_ : Fintype C) (H : C → SimpleGraph V) (_ : ∀ i, DecidableRel (H i).Adj),
      Fintype.card C = 2 ^ j ∧ (∀ i, Piece G (H i) lab j k N) ∧
      (∀ x y, G.Adj x y ↔ ∃ i, (H i).Adj x y) ∧ Pairwise (fun i z => Disjoint (H i) (H z)) := by
  induction j generalizing k with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => G, fun _ => inferInstance, by simp,
      fun _ => ⟨by simpa using reg, ?_, ?_⟩, by simp, fun _ _ ne => False.elim (ne rfl)⟩
    · simp
    · intro S _
      simp only [pow_zero, div_one, sub_self, abs_zero]
      unfold err
      positivity
  | succ j ih =>
    rw [pow_succ, mul_assoc] at reg high
    have low' := low.trans (Nat.cast_le.mpr (show k ≤ 2 * k by omega))
    obtain ⟨C, inst, H, dec, card, good, cov, sep⟩ :=
      ih (by omega) (even_two_mul _) low' high reg
    have bound : 2 * k ≤ d := (Nat.le_mul_of_pos_left _ (by positivity)).trans high
    have four : 4 ∣ 2 * k := by rw [Nat.even_iff] at even; omega
    choose A B da db prop using fun i =>
      split (2 * k) N cap low' bound four (H i) (good i).1 lab
    let F (i : C × Bool) := if i.2 then B i.1 else A i.1
    let df (i : C × Bool) : DecidableRel (F i).Adj := by
      rcases i with ⟨i, _ | _⟩
      · exact da i
      · exact db i
    have sub (i : C × Bool) : F i ≤ H i.1 := by
      rw [(prop i.1).1]
      unfold F
      split
      · exact le_sup_right
      · exact le_sup_left
    refine ⟨C × Bool, inferInstance, F, df, by simp [card, pow_succ], ?_, ?_, ?_⟩
    · rintro ⟨i, _ | _⟩
      · exact (good i).step (prop i).2.2.1 pos
      · exact (good i).step (prop i).2.2.2 pos
    · intro x y
      rw [cov]
      constructor
      · rintro ⟨i, hi⟩
        rw [(prop i).1, sup_adj] at hi
        exact hi.elim (fun h => ⟨(i, false), h⟩) (fun h => ⟨(i, true), h⟩)
      · rintro ⟨i, hi⟩
        exact ⟨i.1, sub i hi⟩
    · intro i z ne
      by_cases eq : i.1 = z.1
      · rcases i with ⟨i, b⟩
        rcases z with ⟨z, c⟩
        change i = z at eq
        subst z
        cases b <;> cases c
        · exact False.elim (ne rfl)
        · exact (prop i).2.1
        · exact (prop i).2.1.symm
        · exact False.elim (ne rfl)
      · exact (sep eq).mono (sub i) (sub z)

end
end TotalColoring.Split
