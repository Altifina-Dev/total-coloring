import MultiFactors.Round
import MultiFactors.Pool
import MultiFactors.ExtractSigns

/-! The auxiliary pairs have no net effect on a signed sum. -/

namespace MultiTotal.Division.Frame.Selection

open Finset Distribution Distribution.Layer Rounding TotalColoring.Round TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E] {T : Frame P C}
    {k n N : ℕ} {A : Finset E} {F : Fin n → Finset E}
    {H : Finset (Finset V)} {W U : Finset (Finset E)}
    (s : T.Selection F k N H W U)

private theorem end_sum (S : Finset V) :
    (∑ c, ∑ x ∈ S, ((G.star (retained G (T.layers F k) s.law s.M c) x).card:ℝ)) =
      ∑ x ∈ S, ((G.star (univ.biUnion s.kept) x).card:ℝ) := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have dis : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun c => G.star (s.kept c) x) :=
    fun _ _ _ _ ne => (s.separate ne).mono (filter_subset _ _) (filter_subset _ _)
  have eq : G.star (univ.biUnion s.kept) x =
      univ.biUnion (fun c => G.star (s.kept c) x) := filter_biUnion _ _ _
  rw [eq,card_biUnion dis,Nat.cast_sum]
  rfl

private theorem load_sum (h : T.Supply A F k) (S : Finset V) :
    (∑ c, ∑ x ∈ S, (T.layers F k c).load x) =
      (1-1/(T.n:ℝ))/k * ∑ x ∈ S, ((G.star (univ.biUnion F) x).card:ℝ) := by
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun x _ => pool_load (T.layers F k) h.disjoint (fun _ => rfl) x

theorem signs (h : T.Supply A F k) (i : J) (ne : (part P i false).Nonempty)
    (l : part P i true ∈ H) (r : part P i false ∈ H) :
    |P.signed (univ.biUnion s.kept) i -
      (1-1/(T.n:ℝ))/k * P.signed (univ.biUnion F) i| ≤ 34*err T.D := by
  have bound := retained_signed G (T.layers F k) s.law s.M s.w h.base i
    (part P i true) (part P i false) (fun _ => rfl) (fun _ => rfl) ne s.agree s.rounded l r
  rw [s.end_sum,s.end_sum,load_sum h,load_sum h,← mul_sub] at bound
  rw [signed_eq,signed_eq]
  exact bound

end
end MultiTotal.Division.Frame.Selection
