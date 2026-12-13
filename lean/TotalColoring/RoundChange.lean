import TotalColoring.RoundStack

/-! Signed changes count the difference between twice the merged
matching and the sum of its two inputs. The number of pairs that
can contain any particular edge bounds the change in that entry. -/

namespace TotalColoring.Round

open Finset
open scoped Classical
noncomputable section

variable {I V : Type} [Fintype I] (A B : SimpleGraph (I × V))
    [Fintype (chain A B).ConnectedComponent]

theorem signed_delta (f : (chain A B).ConnectedComponent → Bool) (x y : V) :
    signed (delta A B) f x y =
      ∑ i, if f (mark A B (i,x)) then diff A B i x y else -diff A B i x y := by
  calc
    _ = ∑ c, ∑ i, if mark A B (i,x) = c then
          (if f c then diff A B i x y else -diff A B i x y) else 0 := by
      unfold signed delta
      apply sum_congr rfl
      intro c _
      cases f c <;> simp [← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      split <;> simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp

theorem delta_change (f : (chain A B).ConnectedComponent → Bool) (x y : V) :
    signed (delta A B) f x y =
      2 * (∑ i, bit (merge A B f) i x y) - (∑ i, bit A i x y) - ∑ i, bit B i x y := by
  rw [signed_delta, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : A.Adj (i,x) (i,y) <;> by_cases b : B.Adj (i,x) (i,y) <;>
    cases hf : f (mark A B (i,x)) <;> norm_num [bit, diff, merge, hf, a, b]

def load (A B : SimpleGraph (I × V)) (x y : V) :=
  (univ.filter fun i => (chain A B).Adj (i,x) (i,y)).card

theorem delta_entry (f : (chain A B).ConnectedComponent → Bool) (x y : V) :
    |signed (delta A B) f x y| ≤ (load A B x y : ℝ) := by
  rw [signed_delta, load, card_filter, Nat.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  by_cases a : A.Adj (i,x) (i,y) <;> by_cases b : B.Adj (i,x) (i,y) <;>
    cases f (mark A B (i,x)) <;> norm_num [diff, bit, chain, a, b]

def volume (A : SimpleGraph (I × V)) (S : Finset V) :=
  ∑ x ∈ S, ∑ y ∈ S, ∑ i, bit A i x y

theorem delta_volume (f : (chain A B).ConnectedComponent → Bool) (S : Finset V) :
    (∑ x ∈ S, ∑ y ∈ S, signed (delta A B) f x y) =
      2 * volume (merge A B f) S - volume A S - volume B S := by
  simp only [delta_change, volume, sum_sub_distrib, mul_sum]

end
end TotalColoring.Round
