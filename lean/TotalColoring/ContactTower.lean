import TotalColoring.ContactForce

/-!
# Averaging over a prefix and a fresh continuation

Exchange the first n columns of two independent copies of one table.
The second component is the spliced run. The exchange preserves the
product mass even when a trial has been forced to succeed.
-/

namespace TotalColoring.Selection.BitTable

open Finset

variable {P : Type} [Fintype P] [DecidableEq P] {R : ℕ}

theorem splice_avg (B : BitTable P R) (n : ℕ) (f : Run P R → ℝ) :
    B.source.law.avg f =
      B.source.law.avg (fun x => B.source.law.avg (fun y => f (splice n n x y))) := by
  let μ := B.source.law
  let ν := μ.tensor μ
  have agree : B.Agree B n n := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hall (z : Run P R × Run P R) : z ∈ ν.outcomes := by
    simp [ν, μ, Law.tensor, Source.law]
  have mass (z : Run P R × Run P R) : ν.mass (swap n n z) = ν.mass z := by
    simp only [ν, μ, Law.tensor, Source.law, swap]
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => B.exchange_atom B agree z.1 z.2 p
  calc
    μ.avg f = ν.avg (fun z => f z.2) := by
      simp only [ν, Law.avg, Law.tensor, sum_product, mul_assoc, ← mul_sum]
      rw [← sum_mul, μ.total, one_mul]
    _ = ν.avg (fun z => f (swap n n z).2) := by
      unfold Law.avg
      symm
      apply sum_bij' (fun z _ => swap n n z) (fun z _ => swap n n z)
        (fun _ _ => hall _) (fun _ _ => hall _) (fun _ _ => swap_twice n n _)
        (fun _ _ => swap_twice n n _)
      intro z _
      rw [mass]
    _ = _ := by
      simp only [ν, μ, Law.avg, Law.tensor, sum_product, mul_sum, mul_assoc, swap]

end TotalColoring.Selection.BitTable
