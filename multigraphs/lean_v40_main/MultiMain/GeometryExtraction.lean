import MultiMain.Geometry
import MultiTotalNext.PadExtraction

/-!
# Geometry of the parts from Theorem 5.1

No tight part is undersized. A later untested part is unchanged by
absorption, so its original minimum retained degree can be used without
a further restriction on the type-dependent constants.
-/

namespace MultiTotal.Graph.Extraction

open Finset TotalColoring.Extraction Selection
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a θ η : ℝ} (X : G.Extraction D n N J α r a β γ)
    (c : Cutoffs N n)

local notation "Z" => X.later.absorb (X.later.tests c)
local notation "P" => X.later.hostParts (X.later.tests c) X.bound X.positive X.first

private theorem not_tight {m : ℕ} (large : 4 ≤ D) (small : 2 * m < D + 2)
    (tight : |(m : ℝ) - D| ≤ 2 * c.ρ * D) : False := by
  have a : (4 : ℝ) ≤ D := by exact_mod_cast large
  have b : 2 * (m : ℝ) < D + 2 := by exact_mod_cast small
  have cost := mul_le_mul_of_nonneg_right c.width (Nat.cast_nonneg (α := ℝ) D)
  linarith only [a, b, cost, (abs_le.mp tight).1]

private theorem later_floor (mu : G.mu ≤ 2) (i : X.later.idx) :
    (49/100 : ℝ) * D ≤ ((Z).enlarged G D i).card := by
  obtain ⟨x, hx⟩ := card_pos.mp
    ((X.later.data (X.later.pair i).val.1).positive (X.later.pair i).val.2)
  have h := X.later.initial_degree (X.later.pair i) x hx
  rw [X.later.invol] at h
  have count := h.trans (G.edgeTo_le_multiple mu _ _)
  rw [Nat.cast_ofNat] at count
  have high := (degreeTo_le_card G.underlying (X.later.part i) x).trans
    (Nat.cast_le.mpr (card_le_card ((Z).old_sub G D i)))
  linarith only [count, high, mul_le_mul_of_nonneg_right (initial_small c)
    (Nat.cast_nonneg D (α := ℝ)), Nat.cast_nonneg (α := ℝ) D]

private theorem later_degree (concl : X.Conclusions c θ) (large : 4 ≤ D)
    (i : X.later.idx) (small : 2 * ((Z).enlarged G D i).card < D + 2)
    (x : V) (hx : x ∈ (Z).enlarged G D i) :
    (1 - 2 * c.θ) * D ≤ ((G.star ((Z).retained G D i) x).card : ℝ) := by
  by_cases test : (Z).tested i
  · have loose : ¬ (Z).tight i := fun tight =>
      not_tight c large small (((concl.2.1 i).2.2.1 test tight).1)
    exact ((concl.2.1 i).2.2.2.1 test loose).2.2.2 x hx
  · have old : x ∈ X.later.part i := by
      rw [← X.later.unchanged (X.later.tests c) i test]
      exact hx
    rw [← (Z).retained_degree X.bound X.positive hx]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left c.loss _) (Nat.cast_nonneg D)).trans
      ((X.later.initial_degree i x old).trans (G.edgeTo_mono ((Z).old_sub G D _) x))

private theorem later_names (i : X.later.idx) :
    G.retainedPart (P) (.inr i) = (Z).retained G D i :=
  (Z).hostParts_later X.bound X.positive X.first (X.later.host_away (X.later.tests c)) i

private theorem later_cost (concl : X.Conclusions c θ) (reg : ∀ x, G.deg x = D)
    (cost : 3 * Selection.rate N n ≤ η) (i : X.later.idx) :
    (∑ x ∈ (P).part (.inr i), ((G.star (G.keptEdges (P)) x).card : ℝ)) ≤ η * D ^ 2 := by
  have eq (x) (hx : x ∈ (P).part (.inr i)) :
      ((G.star (G.keptEdges (P)) x).card : ℝ) =
        (D : ℝ) - (G.star ((Z).retained G D i) x).card := by
    rw [G.kept_missing (P) reg hx, X.later_names c i]
  rw [sum_congr rfl eq]
  exact (concl.2.1 i).2.1.trans (mul_le_mul_of_nonneg_right cost (sq_nonneg _))

theorem geometry (concl : X.Conclusions c θ) (reg : ∀ x, G.deg x = D)
    (mu : G.mu ≤ 2) (large : 4 ≤ D) (cost : 3 * Selection.rate N n ≤ η) :
    G.Geometry (P) N D c.θ η := by
  constructor
  · rintro (s | i)
    · change s.val.card ≤ (N + 2) * D
      exact_mod_cast (concl.1 s.val s.property).2.1
    · change ((Z).enlarged G D i).card ≤ (N + 2) * D
      exact_mod_cast (concl.2.1 i).1
  · rintro (s | i) fix small
    · exact False.elim (not_tight c large small (concl.1 s.val s.property).1)
    · refine ⟨X.later_floor c mu i, by omega, ?_, ?_⟩
      · rw [← G.kept_sum_ordinary (P) fix]
        exact X.later_cost c concl reg cost i
      · intro x hx
        rw [← G.star_kept_ordinary (P) fix hx, G.kept_missing (P) reg hx, X.later_names c i]
        linarith only [X.later_degree c concl large i small x hx]
  · rintro (s | i) ne
    · exact False.elim (ne rfl)
    · exact X.later_cost c concl reg cost i

end
end MultiTotal.Graph.Extraction
