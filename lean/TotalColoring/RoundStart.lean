import TotalColoring.RoundGap
import TotalColoring.RoundLists

/-! Preparation of one stage, before rounding. Choose the largest
even degree realizable in each part. A common list length then
works for every subgraph and all edge and vertex tests. -/

namespace TotalColoring.Round

open Finset Split
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {j d t N : ℕ} {β L : ℝ}

def Start (G : SimpleGraph V) (j t N : ℕ) (β : ℝ) :=
  ∃ (k : ℕ) (H : SimpleGraph V) (_ : DecidableRel H.Adj)
    (C : Type) (_ : Fintype C) (F : C → SimpleGraph V) (_ : ∀ i, DecidableRel (F i).Adj),
    Even k ∧ 0 < k ∧ 2 ^ j * k ≤ t ∧ t < 2 ^ j * (k + 2) ∧ H ≤ G ∧
    H.IsRegularOfDegree (2 ^ j * k) ∧ Fintype.card C = 2 ^ j ∧
    (∀ i, (F i).IsRegularOfDegree k ∧ Gap (F i) k N (β / 8)) ∧
    (∀ x y, H.Adj x y ↔ ∃ i, (F i).Adj x y) ∧ Pairwise (fun i z => Disjoint (F i) (F z)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ m ≥ n, ∃ M : C → Fin (2 ^ m) → SimpleGraph V,
      ∀ i, ListBounds (F i) m ((1 - (1 : ℝ) / N) / k) (1 / (N : ℝ)) ε (M i)

theorem even_floor (t j : ℕ) : ∃ k, Even k ∧ 2 ^ j * k ≤ t ∧ t < 2 ^ j * (k + 2) := by
  let q := 2 ^ j * 2
  have pos : 0 < q := by unfold q; positivity
  refine ⟨2 * (t / q), even_two_mul _, ?_, ?_⟩
  · rw [← mul_assoc]
    exact Nat.mul_div_le t q
  · have a := Nat.mod_add_div t q
    have b := Nat.mod_lt t pos
    rw [mul_add, ← mul_assoc]
    change t < q * (t / q) + q
    omega

theorem prepare [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree t) (even : Even t) (high : t ≤ d)
    (np : 0 < N) (cap : (N : ℝ) ≤ L * d) (gap : Gap G t N (β / 4))
    (nn : 0 ≤ β) (le : β ≤ 1) (split : Divides Unit L d)
    (ready : ∀ k : ℕ, t ≤ 2 ^ j * (k + 2) → (Real.log d) ^ 5 ≤ k ∧ 0 < k ∧
      2 + 43 * err k ≤ β / 8 * k) :
    Start G j t N β := by
  obtain ⟨k, ev, lo, hi⟩ := even_floor t j
  obtain ⟨lg, kp, budget⟩ := ready k hi.le
  obtain ⟨H, dh, sub, rh⟩ := trim G reg even (ev.mul_left _) lo
  obtain ⟨C, inst, F, df, card, part, cov, sep⟩ :=
    split.many cap j kp ev lg (lo.trans high) H rh (fun _ _ => ())
  have inheritGap (i) := (part i).gap sub gap hi.le nn le budget
  refine ⟨k, H, dh, C, inst, F, df, ev, kp, lo, hi, sub, rh, card,
    fun i => ⟨(part i).1, inheritGap i⟩, cov, sep, ?_⟩
  intro ε pos
  have kb : 1 ≤ β / 8 * k := by
    have nonneg : 0 ≤ err k := by unfold err; positivity
    linarith
  have each (i : C) : ∃ n : ℕ, ∀ m ≥ n, ∃ M,
      ListBounds (F i) m ((1 - (1 : ℝ) / N) / k) (1 / (N : ℝ)) ε M := by
    obtain ⟨A, h, dist⟩ := even_uniform (F i) (part i).1 ev np kb (inheritGap i)
    exact lists h dist pos
  choose n enough using each
  refine ⟨univ.sup n, ?_⟩
  intro m hm
  exact Classical.axiomOfChoice (fun i => enough i m ((le_sup (mem_univ i)).trans hm))

end
end TotalColoring.Round
