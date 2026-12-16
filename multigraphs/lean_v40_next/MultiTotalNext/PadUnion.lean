import MultiTotalNext.PadNames

/-!
## Adding virtual edges

The left summand contains all surviving original edge names and the
auxiliary matching. The right summand contains the new virtual edges.
The charge estimate counts copies, even when both ends are outside the
exterior vertex set.
-/

namespace MultiTotal.Graph

open Finset
open scoped Classical
noncomputable section

variable {V E F : Type} (G : Graph V E) (H : Graph V F)

def overlay : Graph V (E ⊕ F) where
  a := Sum.elim G.a H.a
  b := Sum.elim G.b H.b
  ne e := by
    cases e with
    | inl e => exact G.ne e
    | inr e => exact H.ne e

variable [Fintype E] [Fintype F]

theorem overlay_deg (x : V) :
    (G.overlay H).deg x = G.deg x + H.deg x := by
  unfold deg star
  rw [card_filter, card_filter, card_filter, Fintype.sum_sum_type]
  rfl

theorem overlay_bundle (x y : V) :
    ((G.overlay H).bundle x y).card = (G.bundle x y).card + (H.bundle x y).card := by
  unfold bundle
  rw [card_filter, card_filter, card_filter, Fintype.sum_sum_type]
  rfl

theorem overlay_inside (U : Finset V) :
    ((G.overlay H).inside U).card = (G.inside U).card + (H.inside U).card := by
  unfold inside
  rw [card_filter, card_filter, card_filter, Fintype.sum_sum_type]
  rfl

theorem overlay_mu [Fintype V] {m : ℕ} (hm : G.mu ≤ m) (hm' : H.mu ≤ m)
    (dis : ∀ f, G.bundle (H.a f) (H.b f) = ∅) : (G.overlay H).mu ≤ m := by
  refine Finset.sup_le fun x _ => Finset.sup_le fun y _ => ?_
  rw [overlay_bundle]
  rcases (H.bundle x y).eq_empty_or_nonempty with none | ⟨f, hf⟩
  · rw [none, card_empty, Nat.add_zero]
    exact (G.bundle_le x y).trans hm
  have empty : G.bundle x y = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    have mem : e ∈ G.bundle (H.a f) (H.b f) := by
      obtain ⟨_, hf⟩ := mem_filter.mp hf
      obtain ⟨_, he⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      unfold Inc at hf he ⊢
      grind
    rw [dis f] at mem
    exact notMem_empty e mem
  rw [empty, card_empty, Nat.zero_add]
  exact (H.bundle_le x y).trans hm'

theorem charge_inside (U R : Finset V) :
    (G.inside U).card ≤ (G.inside (U \ R)).card + ∑ x ∈ R, G.deg x := by
  unfold deg
  rw [G.sum_inc, inside, inside, card_filter, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases a : G.a e ∈ U <;> by_cases b : G.b e ∈ U <;>
    by_cases c : G.a e ∈ R <;> by_cases f : G.b e ∈ R <;>
      simp [a, b, c, f]

theorem overlay_gap {d : ℕ} {β : ℝ} (hd : 1000 ≤ d) (hb : β ≤ 1 / 2)
    {U R : Finset V} (sub : R ⊆ U)
    (cap : ∀ v ∈ R, (G.deg v : ℝ) ≤ d / 10000 + 1)
    (virt : 2 * ((H.inside U).card : ℝ) ≤ 1 / 20 * d * R.card)
    (gap : 2 * ((G.inside (U \ R)).card : ℝ) ≤ (1 - β) * d * (U \ R).card) :
    2 * (((G.overlay H).inside U).card : ℝ) ≤ (1 - β) * d * U.card := by
  have charge : ((G.inside U).card : ℝ) ≤ ((G.inside (U \ R)).card : ℝ) +
      ∑ v ∈ R, (G.deg v : ℝ) := by exact_mod_cast G.charge_inside U R
  have bound : ∑ v ∈ R, (G.deg v : ℝ) ≤ (d / 10000 + 1 : ℝ) * R.card := by
    refine le_trans (sum_le_sum cap) ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
  have size : (U.card : ℝ) = ((U \ R).card : ℝ) + R.card := by
    exact_mod_cast (card_sdiff_add_card_eq_card sub).symm
  have coeff : 2 * ((d : ℝ) / 10000 + 1) + 1 / 20 * d ≤ (1 - β) * d := by
    linarith only [show (1000 : ℝ) ≤ d by exact_mod_cast hd,
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  rw [overlay_inside, Nat.cast_add, size]
  linarith only [charge, bound, virt, gap,
    mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg R.card : (0 : ℝ) ≤ R.card)]

end
end MultiTotal.Graph
