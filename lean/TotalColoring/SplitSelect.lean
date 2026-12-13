import TotalColoring.SplitCharge
import TotalColoring.SplitTail
import TotalColoring.DivideLocal

/-! Simultaneous sign choices for all small connected sets. Test
size enters both the exponential tail and the local lemma weight. -/

namespace TotalColoring.Split

open Finset Selection Real
open scoped Classical
noncomputable section

private theorem reserve {d u : ℕ} (hd : 4 ≤ d) {L s : ℝ} (rate : 10 * log d + 2 ≤ s ^ 2 / (2 * L))
    {V : Type} {S : Finset V} (ne : S.Nonempty) (uses : u ≤ d * S.card) :
    2 * exp (-(s ^ 2 / (2 * L) * S.card)) ≤
      price d S * exp (-(2 * (u * (1 / (2 * (d : ℝ)))))) := by
  have pos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have size : (1 : ℝ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card from card_pos.mpr ne)
  have use : 2 * (u * (1 / (2 * (d : ℝ)))) ≤ S.card := by
    have le : (u : ℝ) ≤ d * (S.card : ℝ) := by exact_mod_cast uses
    field_simp
    linarith only [le]
  have two : (2 : ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1 : ℝ)]
  apply le_trans (mul_le_mul_of_nonneg_right two (exp_pos _).le)
  rw [← exp_add, price, ← exp_add, exp_le_exp]
  linarith only [use, size, mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α := ℝ) S.card)]

variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
    {d N : ℕ} {s L : ℝ} (G : SimpleGraph V) [DecidableRel G.Adj]

theorem select (maxdeg : ∀ x, G.degree x ≤ d) (hd : 4 ≤ d)
    (rate : 10 * log d + 2 ≤ s ^ 2 / (2 * L)) (one : 1 ≤ s) (hL : 0 < L)
    (U : Finset V → Finset B) (a : Finset V → B → ℝ)
    (Y : B → Finset V) (size : ∀ b, (Y b).card ≤ 2 * d)
    (read : ∀ S b, b ∈ U S → ¬ Disjoint S (Y b))
    (uses : ∀ S, (U S).card ≤ d * S.card)
    (small : ∀ S b, b ∈ U S → |a S b| ≤ L)
    (mass : ∀ S, ∑ b ∈ U S, |a S b| ≤ s ^ 4 * S.card) :
    ∃ f : B → Bool, ∀ S ∈ connectedTests G N,
      |∑ b ∈ U S, if f b then a S b else -a S b| ≤ s ^ 3 * S.card := by
  let w (S : Finset V) := if S.Nonempty then price d S else 0
  let E (S : Finset V) (f : B → Bool) :=
    s ^ 3 * S.card < |∑ b ∈ U S, if f b then a S b else -a S b|
  have rangeW (S) : 0 ≤ w S ∧ w S ≤ 1 / 2 := by
    unfold w
    split
    · exact price_small hd ‹_›
    · norm_num
  have loc (S) : Depends (U S) (E S) := by
    intro f g agree
    have eq : (∑ b ∈ U S, if f b then a S b else -a S b) =
        ∑ b ∈ U S, if g b then a S b else -a S b :=
      sum_congr rfl fun b hb => by rw [agree _ hb]
    simp only [E, eq]
  have cost (b) : ∑ S ∈ (connectedTests G N).filter (fun S => b ∈ U S), w S ≤
      1 / (2 * (d : ℝ)) := by
    apply le_trans _ (price_sum G maxdeg hd N (Y b) (size b))
    refine le_trans (sum_le_sum (g := price d) ?_) (sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => (exp_pos _).le))
    · intro S _
      unfold w
      split
      · exact le_rfl
      · exact (exp_pos _).le
    · intro S h
      exact mem_filter.mpr ⟨(mem_filter.mp h).1, read S b (mem_filter.mp h).2⟩
  have risk (S) (hs : S ∈ connectedTests G N) : (Divide.fair B).law.prob (E S) ≤
      w S * exp (-(2 * ((U S).card * (1 / (2 * (d : ℝ)))))) := by
    have ne := (mem_filter.mp hs).2.1
    rw [show w S = price d S from ite_eq_left ne]
    exact (block_tail (U S) (a S) one hL (small S) (mass S)).trans (reserve hd rate ne (uses S))
  obtain ⟨f, good⟩ := Divide.weighted_avoidance (Divide.fair B) (connectedTests G N) U E w _
    rangeW loc cost risk
  exact ⟨f, fun S hs => le_of_not_gt (good S hs)⟩

end
end TotalColoring.Split
