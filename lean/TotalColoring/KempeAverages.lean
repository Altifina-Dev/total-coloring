import TotalColoring.KempeCountDef
import TotalColoring.SwitchDiscrepancy

/-! Balanced counts differ by at most two from their average.
The difference of the counts on the two sides of a bipartite core
therefore differs by at most four from its average. -/

namespace TotalColoring.Kempe

open Finset Oriented.System
open scoped Classical

variable {V C : Type} {G : SimpleGraph V}

theorem count_cast (A : Classes G C) (S : Finset V) (a : C) :
    (count A S a : ℝ) = A.count a S := by
  simp only [count, Classes.count, used_iff_not_free]

variable {A : Classes G C} {parts : Finset (Finset V)} {S T : Finset V}

theorem Balanced.count_gap (bal : Balanced A parts) (hs : S ∈ parts) (a b : C) :
    |A.count a S - A.count b S| ≤ 2 := by
  rw [← count_cast, ← count_cast]
  have first : (count A S a : ℝ) ≤ count A S b + 2 := by exact_mod_cast bal S hs a b
  have second : (count A S b : ℝ) ≤ count A S a + 2 := by exact_mod_cast bal S hs b a
  exact abs_le.mpr ⟨by linarith only [second], by linarith only [first]⟩

variable [Fintype C]

private theorem deviation (f : C → ℝ) (pos : 0 < Fintype.card C) {k : ℝ}
    (pairs : ∀ a b, |f a - f b| ≤ k) (c : C) :
    |f c - (∑ d, f d) / Fintype.card C| ≤ k := by
  have p : 0 < (Fintype.card C : ℝ) := by exact_mod_cast pos
  calc
    _ = |(∑ d, (f c - f d)) / Fintype.card C| := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sub_div]
      field_simp
    _ ≤ _ := by
      rw [abs_div, abs_of_pos p, div_le_iff₀ p]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _d : C, k := sum_le_sum fun d _ => pairs c d
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

theorem Balanced.count_average (bal : Balanced A parts) (pos : 0 < Fintype.card C)
    (hs : S ∈ parts) (c : C) :
    |A.count c S - (∑ d, A.count d S) / Fintype.card C| ≤ 2 :=
  deviation (fun d => A.count d S) pos (bal.count_gap hs) c

theorem Balanced.discrepancy_average (bal : Balanced A parts) (pos : 0 < Fintype.card C)
    (hs : S ∈ parts) (ht : T ∈ parts) (c : C) :
    |A.discrepancy S T c - (∑ d, A.discrepancy S T d) / Fintype.card C| ≤ 4 := by
  refine deviation (A.discrepancy S T) pos ?_ c
  intro a b
  have u := abs_le.mp (bal.count_gap hs a b)
  have v := abs_le.mp (bal.count_gap ht a b)
  unfold Classes.discrepancy
  exact abs_le.mpr ⟨by linarith only [u.1, v.2], by linarith only [u.2, v.1]⟩

theorem Balanced.discrepancy_bound (bal : Balanced A parts) (pos : 0 < Fintype.card C)
    (hs : S ∈ parts) (ht : T ∈ parts) (c : C) :
    |A.discrepancy S T c| ≤ |∑ d, A.discrepancy S T d| / Fintype.card C + 4 := by
  have h := (abs_sub_abs_le_abs_sub _ _).trans (bal.discrepancy_average pos hs ht c)
  rw [abs_div, abs_of_pos (by exact_mod_cast pos : 0 < (Fintype.card C : ℝ))] at h
  linarith only [h]

theorem Balanced.discrepancy_sum (bal : Balanced A parts) (pos : 0 < Fintype.card C)
    (hs : S ∈ parts) (ht : T ∈ parts) :
    ∑ c, |A.discrepancy S T c| ≤ |∑ c, A.discrepancy S T c| + 4 * Fintype.card C := by
  have p : 0 < (Fintype.card C : ℝ) := by exact_mod_cast pos
  refine (sum_le_sum (s := univ) (fun c _ => bal.discrepancy_bound pos hs ht c)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_add, mul_div_cancel₀ _ p.ne', mul_comm]

theorem Balanced.discrepancy_five (bal : Balanced A parts) (pos : 0 < Fintype.card C)
    (hs : S ∈ parts) (ht : T ∈ parts)
    (small : |∑ c, A.discrepancy S T c| ≤ Fintype.card C) (c : C) :
    |A.discrepancy S T c| ≤ 5 := by
  have p : 0 < (Fintype.card C : ℝ) := by exact_mod_cast pos
  have one := (div_le_one p).mpr small
  linarith only [bal.discrepancy_bound pos hs ht c, one]

end TotalColoring.Kempe
