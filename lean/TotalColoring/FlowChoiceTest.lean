import TotalColoring.FlowChoiceLocal
import TotalColoring.FlowChoiceLaw
import TotalColoring.FlowChoiceFactorial

/-! A test fails as soon as k + 1 distinct variables hit. Charge a
given variable for its own hit probability and k further hits. -/

namespace TotalColoring.FlowChoice

open Finset Selection
open scoped Classical

variable {I A : Type} (H : I → A → Prop) (k : ℕ)

def excess (S : Finset I) (x : I → A) : Prop :=
  S.card = k + 1 ∧ ∀ i ∈ S, H i (x i)

theorem excess_local (S : Finset I) : Depends S (excess H k S) := by
  intro x y he
  refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun hi => ?_)
  rw [he i hi]

variable [Fintype I] [DecidableEq I] [Fintype A] (D : Source I A)

theorem excess_price (S : Finset I) (size : S.card = k + 1) :
    price D (excess H k) S = ∏ j ∈ S, 2 * chance D j (H j) := by
  have eq : excess H k S = (fun x => ∀ j ∈ S, H j (x j)) := by
    funext x
    simp [excess, size]
  rw [price, eq, all_hits, prod_mul_distrib, prod_const]

theorem excess_cost (i : I) {t w : ℝ} (mean : ∑ j, chance D j (H j) ≤ t)
    (cost : (2 * t) ^ k / k.factorial ≤ w) :
    ∑ S ∈ row i, price D (excess H k) S ≤ 2 * chance D i (H i) * w := by
  let R := (powersetCard (k + 1) (univ : Finset I)).filter (fun S => i ∈ S)
  let f (j : I) := 2 * chance D j (H j)
  have nn (j) : 0 ≤ f j := mul_nonneg (by norm_num) (chance_nn D j _)
  have mass : ∑ j, f j ≤ 2 * t := by
    unfold f
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left mean (by norm_num)
  have sub : R ⊆ row i := fun S hs => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2⟩
  have off (S : Finset I) (hs : S ∈ row i) (miss : S ∉ R) : price D (excess H k) S = 0 := by
    have size : S.card ≠ k + 1 := fun eq => miss (mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, eq⟩, (mem_filter.mp hs).2⟩)
    simp [price, Law.prob, excess, size]
  calc
    _ = ∑ S ∈ R, price D (excess H k) S := (sum_subset sub off).symm
    _ = ∑ S ∈ R, ∏ j ∈ S, f j := sum_congr rfl fun S hs =>
      excess_price H k D S (mem_powersetCard.mp (mem_filter.mp hs).1).2
    _ ≤ _ := (erase_bound f nn i k).trans
      (mul_le_mul_of_nonneg_left ((product_bound f nn mass k).trans cost) (nn i))

omit [DecidableEq I] [Fintype A] in
theorem test_count (x : I → A) (safe : ∀ S : Finset I, S.Nonempty → ¬ excess H k S x) :
    (univ.filter fun i => H i (x i)).card ≤ k := by
  by_contra! big
  obtain ⟨S, sub, size⟩ := exists_subset_card_eq (show k + 1 ≤ _ from big)
  exact safe S (card_pos.mp (by omega)) ⟨size, fun i hi => (mem_filter.mp (sub hi)).2⟩

end TotalColoring.FlowChoice
