import TotalColoring.FlowEnergy

/-! Section 7, Step 3. If the total capacity of a set of destinations
does not exceed the number of sources then this set receives at most
one sixteenth of the starting mass under the original walk. -/

namespace TotalColoring.StoppedWalk

open Finset

theorem mass_of_energy {V : Type*} [Fintype V] (K : Matrix V V ℝ) (X Z : Finset V)
    {l : ℝ} {d : ℕ}
    (energy : ∑ y, (∑ x ∈ X, K x y) ^ 2 ≤ 4 * ((6 * 85^4) * X.card / (l * d)))
    (small : (Z.card : ℝ) * (1024 * (6 * 85^4) / (l * d)) ≤ X.card) :
    ∑ x ∈ X, ∑ y ∈ Z, K x y ≤ (X.card : ℝ) / 16 := by
  let F (y : V) := ∑ x ∈ X, K x y
  have cs : (∑ y ∈ Z, F y) ^ 2 ≤ (Z.card : ℝ) * ∑ y ∈ Z, F y ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq Z (fun _ => (1 : ℝ)) F
  have norm : ∑ y ∈ Z, F y ^ 2 ≤ 4 * ((6 * 85^4) * X.card / (l * d)) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ Z) fun _ _ _ => sq_nonneg _).trans energy
  have bound : (∑ y ∈ Z, F y) ^ 2 ≤ ((X.card : ℝ) / 16) ^ 2 := by
    calc
      _ ≤ (Z.card : ℝ) * (4 * ((6 * 85^4) * X.card / (l * d))) :=
        cs.trans (mul_le_mul_of_nonneg_left norm (Nat.cast_nonneg _))
      _ = (Z.card * (1024 * (6 * 85^4) / (l * d))) * X.card / 256 := by ring
      _ ≤ (X.card : ℝ) * X.card / 256 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _))
          (by norm_num)
      _ = _ := by ring
  rw [sum_comm (f := fun x y => K x y)]
  exact le_of_sq_le_sq bound (by positivity)

end TotalColoring.StoppedWalk
