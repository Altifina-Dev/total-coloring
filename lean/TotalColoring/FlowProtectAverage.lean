import TotalColoring.FlowProtectCoef

/-! A covered set can be charged to every covering set because
the weights are nonnegative. For forbidden endpoints, this gives the
average loss bound from one linear test per real vertex. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)

theorem protect_cover {α ι : Type} [DecidableEq α] (T : Finset α) (I : Finset ι)
    (sets : ι → Finset α) (f : α → ℝ) (nn : ∀ a, 0 ≤ f a)
    (cover : ∀ a ∈ T, ∃ i ∈ I, a ∈ sets i) :
    ∑ a ∈ T, f a ≤ ∑ i ∈ I, ∑ a ∈ sets i, f a := by
  calc
    _ ≤ ∑ a ∈ T, ∑ i ∈ I, if a ∈ sets i then f a else 0 := by
      apply sum_le_sum
      intro a ha
      obtain ⟨i, hi, hit⟩ := cover a ha
      refine le_trans (b := if a ∈ sets i then f a else 0) (by simp [hit]) ?_
      refine single_le_sum (f := fun i => if a ∈ sets i then f a else 0) ?_ hi
      intro j _
      split
      · exact nn a
      · exact le_rfl
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [sum_ite_mem]
      exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun a _ _ => nn a

theorem protect_union {α : Type} [DecidableEq α] (T U W : Finset α)
    (f : α → ℝ) (nn : ∀ a, 0 ≤ f a) (sub : T ⊆ U ∪ W) :
    ∑ a ∈ T, f a ≤ (∑ a ∈ U, f a) + ∑ a ∈ W, f a := by
  rw [← sum_union_inter]
  exact (sum_le_sum_of_subset_of_nonneg sub fun a _ _ => nn a).trans
    (le_add_of_nonneg_right (sum_nonneg fun a _ => nn a))

theorem protectEnds_sub (U : C → Finset V) (incl : ∀ c, U c ⊆ S) (c : C) :
    D.protectEnds h U c ⊆ S := by
  intro y hy
  rcases mem_union.mp hy with global | near
  · obtain ⟨k, _, hit⟩ := mem_biUnion.mp global
    exact incl k hit
  · obtain ⟨v, _, hit⟩ := mem_biUnion.mp near
    exact D.protectNear_sub h v hit

private theorem protect_one (U : C → Finset V) (x : V) (outside : ∀ k, x ∉ U k) (c : C) :
    (if x ∈ D.protectEnds h U c then (1:ℝ) else 0) +
      (∑ y ∈ D.protectEnds h U c, mass D.weights c x y) ≤
      (∑ y ∈ U c, D.protectLocal h x c y) + ∑ k, ∑ y ∈ U k, mass D.weights c x y := by
  have one : (if x ∈ D.protectEnds h U c then (1:ℝ) else 0) ≤
      ∑ y ∈ U c, if x ∈ D.protectNear h y then 1 else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    split
    next hit =>
      have near := (mem_union.mp hit).resolve_left fun all => by
        obtain ⟨k, _, hk⟩ := mem_biUnion.mp all
        exact outside k hk
      obtain ⟨y, hy, hx⟩ := mem_biUnion.mp near
      exact_mod_cast (card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hx⟩⟩ :
        0 < ((U c).filter fun y => x ∈ D.protectNear h y).card)
    · exact Nat.cast_nonneg _
  have two := protect_cover ((U c).biUnion (D.protectNear h)) (U c)
    (D.protectNear h) (mass D.weights c x) (D.protect_mass_nn c x)
    (fun _ ha => mem_biUnion.mp ha)
  have three := protect_cover (univ.biUnion U) univ U (mass D.weights c x)
    (D.protect_mass_nn c x) (fun _ ha => mem_biUnion.mp ha)
  have val := protect_union (D.protectEnds h U c) (univ.biUnion U)
    ((U c).biUnion (D.protectNear h)) (mass D.weights c x)
    (D.protect_mass_nn c x) (Subset.refl _)
  simp only [protectLocal, sum_add_distrib]
  linarith only [one, two, three, val]

theorem protect_avg (U : C → Finset V) (x : V) (outside : ∀ k, x ∉ U k)
    {t : ℝ} (test : ∑ c, ∑ y ∈ U c, D.protectCoef h x c y ≤ t) :
    ∑ c, ((if x ∈ D.protectEnds h U c then (1:ℝ) else 0) +
      ∑ y ∈ D.protectEnds h U c, mass D.weights c x y) ≤ (Fintype.card C : ℝ) * t := by
  refine (sum_le_sum (s := univ) (fun c _ => D.protect_one h U x outside c)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left test (Nat.cast_nonneg _))
  rw [sum_add_distrib, sum_comm (f := fun c k => ∑ y ∈ U k, mass D.weights c x y),
    ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro c _
  have rp : (0:ℝ) < Fintype.card C := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨c⟩)
  rw [sum_comm, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro y _
  rw [protectCoef, mul_div_cancel₀ _ rp.ne']

end
end TotalColoring.Oriented.System
