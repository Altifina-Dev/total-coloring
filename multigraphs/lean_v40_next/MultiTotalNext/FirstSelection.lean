import MultiTotalNext.FirstFixed
import MultiTotalNext.SelectedTest

/-! The quantitative part bounds for Proposition 14.1. The grouping decision
uses the larger original shore, before any vertices have been added. -/

namespace MultiTotal.Graph.Selection

open Finset TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] {G : Graph V E}
    {D n N J t : ℕ} {α : ℕ → ℝ} {β γ a w : ℝ} {Y : Finset V}
    (P : G.Selection D n N J α β γ Y) (c : Cutoffs N n) (T : P.Tests)

def Grouped (s : P.cores) : Prop := ((P.data s).m : ℝ) ≤ 52 / 100 * D

theorem grouped_iff (i : P.idx) :
    (P.absorb T).Grouped D i ↔ P.Grouped i.val.1 := by
  change max ((P.part i).card : ℝ) (P.part (P.pair i)).card ≤ 52 / 100 * D ↔ _
  rw [P.pair_part, Grouped, Piece.m, Nat.cast_max]
  unfold part
  cases i.val.2 <;> simp only [Bool.not_false, Bool.not_true, max_comm]

variable [Fintype V] [DecidableRel G.underlying.Adj]

def FixedPartBounds (a w : ℝ) : Prop :=
  let Z := P.absorb T
  ∀ i, let S := Z.enlarged G D i
    let B := Z.enlarged G D (P.pair i)
    let m := max (S.card : ℝ) B.card
    let retained := fun x => ((G.star (Z.retained G D i) x).card : ℝ)
    8 * w * D ≤ S.card ∧ (S.card : ℝ) ≤ ((N : ℝ) + 2) * D ∧
    (P.Grouped i.val.1 → ¬Z.tight i ∧ m ≤ 53 / 100 * D) ∧
    (¬P.Grouped i.val.1 → 52 / 100 * D < m) ∧
    (∑ x ∈ S, ((D : ℝ) - retained x)) ≤ 3 * rate N n * D ^ 2 ∧
    |(S.card : ℝ) - B.card| ≤ 3 * rate N n * D ∧
    (Z.tested i → Z.tight i →
      |(S.card : ℝ) - D| ≤ 2 * c.ρ * D ∧ (∀ x ∈ S, (1 - a) * D ≤ retained x) ∧
      ∀ x ∈ Z.exterior G D, degreeTo G.underlying S x ≤ (1 - c.lam) * D) ∧
    (Z.tested i → ¬Z.tight i →
      (S.card : ℝ) ≤ (1 - c.ρ / 2) * D ∧
      (∀ x ∈ Z.exterior G D, G.edgeTo S x ≤ (1 - c.θ) * D) ∧
      ∀ x ∈ S, (1 - 2 * c.θ) * D ≤ retained x) ∧
    (¬Z.tested i → ∀ x ∈ S, (1 - α (P.data i.val.1).j) * D ≤ retained x)

theorem fixed_part_bounds (few : P.cores → Prop) (hG : G.delta ≤ D) (dp : 0 < D)
    (mu : G.mu ≤ t) (tp : 0 < t) (scale : 10 * (t : ℝ) * w ≤ 1)
    (extra : 2 * (t : ℝ) * rate N n ≤ c.θ) (cut : 2 * c.lam ≤ a) :
    P.FixedPartBounds c (P.classify c few) a w := by
  let T := P.classify c few
  have cap : 2 * rate N n ≤ 1 / 100 := by linarith only [c.scale, c.spread, c.width]
  let Z := P.absorb T
  intro i S B m retained
  refine ⟨?_, P.expanded_size T hG dp (small_rate c) i, ?_, ?_, P.expanded_budget T hG dp i,
    Z.imbalance hG dp (P.budget T) i, ?_, ?_, ?_⟩
  · apply Z.fixed_lower mu tp scale
    · exact card_pos.mp ((P.data (P.pair i).val.1).positive (P.pair i).val.2)
    · intro x hx
      have lo := P.initial_degree (P.pair i) x hx
      rw [P.invol] at lo
      exact le_trans (mul_le_mul_of_nonneg_right (show (8 / 10 : ℝ) ≤ 1 - 1 / n by
        linarith only [initial_small c]) (Nat.cast_nonneg D)) lo
  · intro group
    refine ⟨?_, Z.grouped_size hG dp (P.budget T) cap ((P.grouped_iff T i).mpr group)⟩
    intro tight
    have low : (1 - c.ρ) * D ≤ ((P.data i.val.1).m : ℝ) := tight
    unfold Grouped at group
    linarith only [low, group, mul_le_mul_of_nonneg_right c.width (Nat.cast_nonneg D),
      show (0 : ℝ) < D by positivity]
  · intro ungrouped
    exact Z.ungrouped_size (fun h => ungrouped ((P.grouped_iff T i).mp h))
  · intro test tight
    obtain ⟨size, out⟩ := P.tight_control c few hG dp i test tight
    refine ⟨size, ?_, out⟩
    intro x hx
    have low : 1 / (n : ℝ) ≤ a := by linarith only [c.loss, c.spread, c.order, cut]
    have threshold (s : P.cores) (_ : T.test s) : 2 * T.threshold s ≤ a := by
      dsimp only [T, classify]
      split <;> linarith only [cut, c.order, c.spread]
    have deg := P.expanded_degree T hG dp low threshold i x hx
    rw [Z.retained_degree hG dp hx] at deg
    exact deg
  · intro test small
    have low : ((P.data i.val.1).m : ℝ) < (1 - c.ρ) * D := lt_of_not_ge small
    have eq : Z.threshold i = c.θ := ite_eq_right low.not_ge
    refine ⟨?_, ?_, ?_⟩
    · have le : ((P.part i).card : ℝ) ≤ (1 - c.ρ) * D :=
        (Nat.cast_le.mpr ((P.data i.val.1).m_le _)).trans low.le
      apply le_trans (Z.upper_order hG dp (P.budget T) (i := i) le)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      change 1 - c.ρ + 2 * rate N n ≤ _
      linarith only [c.scale, c.spread]
    · intro x hx
      rw [← eq]
      exact Z.fixed_small_score hG dp mu (P.budget T) test small (by rw [eq]; exact extra) hx
    · intro x hx
      apply Z.minimum_degree hG dp _ _ x hx
      · intro z hz
        exact (mul_le_mul_of_nonneg_right (sub_le_sub_left c.loss _) (Nat.cast_nonneg D)).trans
          (P.initial_degree i z hz)
      · intro _
        have h : Z.threshold (Z.paired i) = Z.threshold i :=
          congrArg T.threshold (P.pair_core i)
        rw [h, eq]
  · intro skip x hx
    have deg := P.untested_degree T i skip x hx
    change (1 - α (P.data i.val.1).j) * D ≤ ((G.star (Z.retained G D i) x).card : ℝ)
    rw [← Z.retained_degree hG dp hx]
    exact deg

end
end MultiTotal.Graph.Selection
