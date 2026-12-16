import MultiGrouped.Extract

/-! The estimates for a group count both enlarged shores. The upper bounds
remain valid for an ordinary core, whose opposite shore is itself. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N m : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ} (X : G.Extraction D n N m α r a β γ)
    (L : X.later.Tests)

local notation "hostP" => X.later.hostParts L X.bound X.positive X.first
local notation "Z" => X.later.absorb L

private theorem later_kept (i : X.later.idx) (x : V) (hx : x ∈ (Z).enlarged G D i) :
    ((G.star (G.keptEdges hostP) x).card:ℝ) ≤ (D:ℝ) - (G.star ((Z).retained G D i) x).card := by
  have eq := G.kept_degree hostP (i := .inr i) (x := x) hx
  rw [(Z).hostParts_later X.bound X.positive X.first (X.later.host_away L)] at eq
  apply le_sub_iff_add_le.mpr
  rw [← Nat.cast_add,eq]
  exact Nat.cast_le.mpr ((G.deg_le x).trans X.bound)

theorem group_point (c : Cutoffs N n) {w θ : ℝ} (parts : X.later.FixedPartBounds c L a w)
    (tc : c.θ ≤ θ) (i : ↥X.A ⊕ X.later.idx) (hi : i ∉ (X.grouping L).K)
    (x : V) (hx : x ∈ (hostP).part i) : ((G.star (G.keptEdges hostP) x).card:ℝ) ≤ 2*(θ*D) := by
  cases i with
  | inl s => exact (hi (X.group_first L s)).elim
  | inr i =>
    have hit : X.later.Grouped i.val.1 :=
      by_contra fun ng => hi ((X.group_later L i).mpr ng)
    have low : (1-2*c.θ)*D ≤ ((G.star ((Z).retained G D i) x).card:ℝ) := by
      by_cases test : (Z).tested i
      · obtain ⟨_,_,small,_,_,_,_,control,_⟩ := parts i
        exact (control test (small hit).1).2.2 x hx
      · refine (Z).minimum_degree X.bound X.positive (i := i) ?_ ?_ x hx
        · intro y hy
          exact (mul_le_mul_of_nonneg_right (sub_le_sub_left c.loss _) (Nat.cast_nonneg D)).trans
            (X.later.initial_degree i y hy)
        · intro other
          change L.test (X.later.pair i).val.1 at other
          rw [X.later.pair_core] at other
          exact (test other).elim
    exact (X.later_kept L i x hx).trans (by
      linarith only [low,mul_le_mul_of_nonneg_right tc (Nat.cast_nonneg (α := ℝ) D)])

theorem later_weight {η : ℝ} (scale : 3 * rate N n ≤ η) (i : X.later.idx) :
    Grouping.weight (P := hostP) G ((Z).enlarged G D i) ≤ η*D^2 :=
  (sum_le_sum (X.later_kept L i)).trans ((X.later.expanded_budget L X.bound X.positive i).trans
    (mul_le_mul_of_nonneg_right scale (sq_nonneg _)))

private theorem scale_lower (D μ : ℕ) : (D:ℝ)/(2*μ) ≤ 8*fixedScale μ*D := by
  calc
    _ = (5*(D:ℝ))/(10*μ) := by
      rw [show 10*(μ:ℝ) = 5*(2*μ) by ring,mul_div_mul_left _ _ (by norm_num : (5:ℝ) ≠ 0)]
    _ ≤ (8*(D:ℝ))/(10*μ) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg D)) (by positivity)
    _ = _ := by rw [fixedScale,← mul_div_assoc,mul_one,div_mul_eq_mul_div]

variable [DecidableEq V]

theorem group_union (j : X.GroupCore) :
    (X.grouping L).body j = X.later.L L j.val ∪ X.later.R L j.val := by
  ext x
  rw [Grouping.mem_body,mem_union]
  rfl

theorem group_size (c : Cutoffs N n) {μ : ℕ}
    (parts : X.later.FixedPartBounds c L a (fixedScale μ)) (j : X.GroupCore) :
    (D:ℝ)/(2*μ) ≤ ((X.grouping L).body j).card ∧
      (((X.grouping L).body j).card:ℝ) ≤ 1.06*D := by
  rw [X.group_union L j]
  obtain ⟨lo,_,small,_⟩ := parts (X.later.left j.val)
  refine ⟨(scale_lower D μ).trans (lo.trans (Nat.cast_le.mpr (card_le_card subset_union_left))),?_⟩
  apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
  rw [Nat.cast_add]
  obtain ⟨left,right⟩ := max_le_iff.mp (small j.property).2
  exact (add_le_add left right).trans (by linarith)

theorem group_weight {η : ℝ} (scale : 3 * rate N n ≤ η) (j : X.GroupCore) :
    Grouping.weight (P := hostP) G ((X.grouping L).body j) ≤ 2*η*D^2 := by
  rw [X.group_union L j]
  let w (x : V) := ((G.star (G.keptEdges hostP) x).card:ℝ)
  have nn : 0 ≤ ∑ x ∈ X.later.L L j.val ∩ X.later.R L j.val, w x :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  apply le_trans (le_add_of_nonneg_right nn)
  unfold Grouping.weight
  rw [sum_union_inter]
  exact (add_le_add (X.later_weight L scale (X.later.left j.val))
    (X.later_weight L scale (X.later.pair (X.later.left j.val)))).trans (by linarith)

end
end MultiTotal.Graph.Extraction
