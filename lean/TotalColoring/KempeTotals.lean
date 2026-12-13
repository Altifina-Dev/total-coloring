import TotalColoring.LateComplete
import TotalColoring.SwitchDiscrepancy

/-! For a complete edge colouring, summing the counts on a part
counts all incident edges once at each end in that part. This gives
the total discrepancy across the early and late palettes. -/

namespace TotalColoring.Oriented.System

open Finset
open scoped Classical
noncomputable section

variable {V C E : Type}

def volume (K : SimpleGraph V) [Fintype V] [DecidableRel K.Adj] (S : Finset V) : ℝ :=
  ∑ x ∈ S, (K.degree x : ℝ)

namespace Classes

variable {K : SimpleGraph V} (M : Classes K C) (A : Classes M.remainder E)

theorem join_count_inl (c : C) (S : Finset V) :
    (M.join A).count (.inl c) S = M.count c S := rfl

theorem join_count_inr (c : E) (S : Finset V) :
    (M.join A).count (.inr c) S = A.count c S := rfl

theorem join_discrepancy_inl (S T : Finset V) (c : C) :
    (M.join A).discrepancy S T (.inl c) = M.discrepancy S T c := rfl

theorem join_discrepancy_inr (S T : Finset V) (c : E) :
    (M.join A).discrepancy S T (.inr c) = A.discrepancy S T c := rfl

variable [Fintype V] [DecidableRel K.Adj] [Fintype C]

theorem count_of_cover (full : M.covers) (S : Finset V) :
    ∑ c, M.count c S = volume K S := by
  have row (c : C) : M.count c S = ∑ x ∈ S, if ¬M.free c x then (1 : ℝ) else 0 :=
    (sum_boole (fun x => ¬M.free c x) S).symm
  simp_rw [row]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_boole]
  have colors := card_filter_add_card_filter_not (s := univ) (fun c => M.free c x)
  rw [card_univ] at colors
  have degree := M.free_card_of_cover full x
  exact_mod_cast (show (univ.filter fun c => ¬M.free c x).card = K.degree x by omega)

variable [Fintype E]

theorem total_count (full : A.covers) (S : Finset V) :
    (∑ c, M.count c S) + (∑ c, A.count c S) = volume K S := by
  have total := (M.join A).count_of_cover (M.join_cover A full) S
  rw [Fintype.sum_sum_type] at total
  exact total

theorem total_discrepancy {d : ℕ} (full : A.covers) (S T : Finset V)
    (vol : volume K S - volume K T = (d : ℝ) * ((S.card : ℝ) - T.card))
    (card : Fintype.card C + Fintype.card E = d + 2) :
    (∑ c, M.discrepancy S T c) + (∑ c, A.discrepancy S T c) =
      -2 * ((S.card : ℝ) - T.card) := by
  have colors : (Fintype.card C : ℝ) + Fintype.card E = d + 2 := by exact_mod_cast card
  simp only [discrepancy, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ]
  linarith only [M.total_count A full S, M.total_count A full T, vol,
    congrArg (fun r : ℝ => r * ((S.card : ℝ) - T.card)) colors]

end Classes
end
end TotalColoring.Oriented.System
