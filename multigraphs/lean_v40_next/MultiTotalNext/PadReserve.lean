import MultiTotalNext.PadSplit

/-!
## Surviving reserve at an exterior vertex

These are the two uses of the incidence labels at the start of the
small-core argument. Allow twelve units of discrepancy for the union
of two shores, six for each separately. The resulting constant loss
of sixteen in the outside estimate is absorbed by the same asymptotic
degree condition.
-/

namespace MultiTotal.PadClasses

open Finset Factor TotalColoring.EvenHost
open TotalColoring.Reserve (share)
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] [Fintype I] [DecidableEq E] {G : Graph V E}
    {C : PadClasses G I} {d n j k h : ℕ} {τ θ γ : ℝ} {lab : V → E → Label τ}
    {R H T : Finset E} {x : V} {i : I}

theorem Refines.reserve_core (ref : C.Refines τ d lab) (split : OnOriginal G R H lab d n j k h)
    (hx : C.exterior x) (hi : i ∈ C.heavy τ d x) :
    |((R ∩ C.core x i).card : ℝ) - share j * (C.core x i).card| ≤ 12 := by
  have a := ref.reserve split hx hi
  by_cases fix : C.parts.opposite i = i
  · have eq : C.core x i = C.shore x i := by
      ext e
      rw [C.mem_core, fix, or_self]
    rw [eq]
    exact a.trans (by norm_num)
  have b := ref.reserve split hx ((C.heavy_opposite x i).mpr hi)
  have dis : Disjoint (C.shore x i) (C.shore x (C.parts.opposite i)) :=
    disjoint_left.mpr fun _ e f => fix (C.shore_unique f e)
  have eq : C.core x i = C.shore x i ∪ C.shore x (C.parts.opposite i) := by
    ext e
    rw [C.mem_core, mem_union]
  have pair : Disjoint (R ∩ C.shore x i) (R ∩ C.shore x (C.parts.opposite i)) :=
    dis.mono inter_subset_right inter_subset_right
  rw [eq, inter_union_distrib_left, card_union_of_disjoint pair,
    card_union_of_disjoint dis, Nat.cast_add, Nat.cast_add, abs_le]
  constructor <;> linarith only [(abs_le.mp a).1, (abs_le.mp a).2,
    (abs_le.mp b).1, (abs_le.mp b).2]

theorem Refines.surviving_shore (ref : C.Refines τ d lab)
    (split : OnOriginal G R H lab d n j k h) (hx : C.exterior x)
    (small : C.small i) (tp : 0 < θ) (gl : γ ≤ 1) (threshold : τ = θ * γ)
    (many : θ * d / 4 ≤ ((C.shore x i).card : ℝ))
    (large : 6 ≤ scale d)
    (loss : ((G.star R x \ G.star T x).card : ℝ) ≤ 3 * scale d) :
    share j * (C.shore x i).card - 4 * scale d ≤ ((T ∩ C.shore x i).card : ℝ) := by
  have hi : i ∈ C.heavy τ d x := by
    refine mem_filter.mpr ⟨mem_univ _, .inl small, ?_⟩
    have sub : C.shore x i ⊆ C.core x i := fun _ h => C.mem_core.mpr (.inl h)
    apply le_trans _ (Nat.cast_le.mpr (card_le_card sub))
    rw [threshold]
    linarith only [many, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gl tp.le)
      (Nat.cast_nonneg d), mul_nonneg tp.le (Nat.cast_nonneg d)]
  have sub : R ∩ C.shore x i ⊆ (T ∩ C.shore x i) ∪ (G.star R x \ G.star T x) := by
    intro e he
    obtain ⟨hr, hs⟩ := mem_inter.mp he
    by_cases ht : e ∈ T
    · exact mem_union_left _ (mem_inter.mpr ⟨ht, hs⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨G.mem_star.mpr ⟨hr, (C.mem_shore.mp hs).1⟩,
      fun h => ht (G.mem_star.mp h).1⟩)
  have bound : ((R ∩ C.shore x i).card : ℝ) ≤ ((T ∩ C.shore x i).card : ℝ) +
      (G.star R x \ G.star T x).card := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  linarith only [(abs_le.mp (ref.reserve split hx hi)).1, bound, loss, large]

theorem Refines.surviving_outside (ref : C.Refines τ d lab)
    (split : OnOriginal G R H lab d n j k h) (hx : C.exterior x)
    (small : C.small i) (tp : 0 < θ) (tl : θ ≤ 1) (dyadic : γ = 4 * share j)
    (threshold : τ = θ * γ) (outside : ((C.core x i).card : ℝ) ≤ (1 - θ / 2) * d)
    (loss : ((G.star R x \ G.star T x).card : ℝ) ≤ 3 * scale d)
    {p : ℕ} (limit : (p : ℝ) ≤ 2 * γ * d)
    (large : 16 + 3 * scale d ≤ θ * γ * d / 40) :
    θ * p / 20 ≤ ((G.star T x \ C.core x i).card : ℝ) := by
  have pos : 0 ≤ share j := by unfold share; positivity
  have upper : ((R ∩ C.core x i).card : ℝ) ≤ share j * ((1 - θ / 2) * d) + 12 := by
    by_cases high : τ * d / 100 ≤ ((C.core x i).card : ℝ)
    · have hi : i ∈ C.heavy τ d x := mem_filter.mpr ⟨mem_univ _, .inl small, high⟩
      linarith only [(abs_le.mp (ref.reserve_core split hx hi)).2,
        mul_le_mul_of_nonneg_left outside pos]
    · apply le_trans (Nat.cast_le.mpr (card_le_card inter_subset_right))
      rw [threshold, dyadic] at high
      linarith only [not_le.mp high,
        mul_le_mul_of_nonneg_right tl (mul_nonneg pos (Nat.cast_nonneg d)),
        mul_nonneg pos (Nat.cast_nonneg d)]
  have sub : G.star R x ⊆ ((G.star T x \ C.core x i) ∪ (R ∩ C.core x i)) ∪
      (G.star R x \ G.star T x) := by
    intro e he
    by_cases ht : e ∈ G.star T x
    · apply mem_union_left
      by_cases hc : e ∈ C.core x i
      · exact mem_union_right _ (mem_inter.mpr ⟨(G.mem_star.mp he).1, hc⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ht, hc⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨he, ht⟩)
  have count : ((G.star R x).card : ℝ) ≤ ((G.star T x \ C.core x i).card : ℝ) +
      (R ∩ C.core x i).card + (G.star R x \ G.star T x).card := by
    exact_mod_cast (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have reg : (k : ℝ) ≤ (G.star R x).card + (1 : ℝ) := by
    exact_mod_cast (show k ≤ (G.star R x).card + 1 by rcases split.regR x with a | b <;> omega)
  rw [dyadic] at limit large
  linarith only [count, upper, loss, reg, split.degrees.low, large,
    mul_le_mul_of_nonneg_left limit tp.le]

end
end MultiTotal.PadClasses
