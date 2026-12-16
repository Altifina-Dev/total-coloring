import MultiMain.Projected
import TotalColoring.StagesSum

/-! Misses from restriction are counted separately from misses in
rounding. The former cost at most the unpaired deficits at a paired pad. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Split TotalColoring.Restore
open TotalColoring.Round TotalColoring.Stages
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Graph V E} {F : SimpleGraph V} {T : Finset (Finset V)} {L Z : I → Finset V}
    {a : I → ℝ} {C K : Finset E} {J : SimpleGraph V} [DecidableRel J.Adj] {q : V → ℕ}
    {d N r s j n t : ℕ} {γ : ℝ} {M : Fin r → Finset E}
    {U : Fin s → SimpleGraph (Copies d × V)} {b : Copies d × V → ℕ}

omit [Fintype V] in
theorem both_sides {Y W : Finset V} (dis : Disjoint Y W)
    {m k : ℕ} (left : (∑ x ∈ Y, q x) = m-k) (right : (∑ x ∈ W, q x) = k-m) :
    (∑ x ∈ Y ∪ W, (q x:ℝ)) = |(m:ℝ)-k| := by
  rw [← Nat.cast_sum,sum_union dis,left,right]
  rcases le_total m k with h | h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

theorem projected_sums [DecidableEq E] {P : Type} [Fintype P]
    {H : Graph (Copies d × V) P} {F' : SimpleGraph (Copies d × V)}
    (pick : Picked G univ T d N j t r γ M)
    (later : Projected H F' (layers (Copies d) T)
      (parts (Copies d) L) (parts (Copies d) Z) (fun z => a z.2) U b d N n γ)
    (i : Copies d) (J' : Fin (r+s) → SimpleGraph V) (b' : V → ℕ)
    (upper : ∀ x, b' x ≤ b (i,x) + q x)
    (eq : ∀ x, (requests J' x : ℝ) - b' x =
      Round.missed G M x + ((requests U (i,x) : ℝ) - b (i,x)))
    (test : ∀ S ∈ T, (∑ x ∈ S, (q x:ℝ)) ≤ pointRate d N r γ * S.card + err d)
    (pad : ∀ k, (∑ x ∈ L k ∪ Z k, (q x:ℝ)) ≤ sideError d N r (a k) γ) :
    (∀ S ∈ T, |(∑ x ∈ S, ((requests J' x : ℝ) - b' x)) -
      ((r+s : ℕ) : ℝ) * S.card / ((N*d:ℕ):ℝ)| ≤ ((n+1 : ℕ) : ℝ) * (17 * err d)) ∧
    (∀ S ∈ T, (∑ x ∈ S, (b' x : ℝ)) ≤ incomingCost d N (r+s) (n+1) γ * S.card +
      ((n+1 : ℕ) : ℝ)*err d) ∧
    ∀ k, (∑ x ∈ L k ∪ Z k, (b' x : ℝ)) ≤ padCost d N (r+s) (n+1) (a k) γ := by
  have cost (S : Finset V) : (∑ x ∈ S, (b' x : ℝ)) ≤
      (∑ y ∈ layer i S, (b y : ℝ)) + (∑ x ∈ S, (q x:ℝ)) := by
    rw [sum_layer,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    exact_mod_cast upper x
  have mem (S) (hs : S ∈ T) : layer i S ∈ layers (Copies d) T :=
    mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨S,hs,rfl⟩⟩
  refine ⟨?_,?_,?_⟩
  · intro S hs
    have old := pick.misses S hs
    have next := later.near _ (mem S hs)
    rw [sum_layer,card_layer] at next
    rw [sum_congr rfl (fun x _ => eq x),sum_add_distrib]
    simp only [abs_le,Nat.cast_add,Nat.cast_one,div_eq_mul_inv] at old next ⊢
    constructor <;> linarith only [old.1,old.2,next.1,next.2]
  · intro S hs
    have next := later.test _ (mem S hs)
    rw [card_layer] at next
    refine ((cost S).trans (add_le_add next (test S hs))).trans_eq ?_
    unfold incomingCost pointRate
    push_cast
    ring
  · intro k
    have next := later.block (i,k)
    simp only [parts,← layer_union] at next
    refine ((cost _).trans (add_le_add next (pad k))).trans_eq ?_
    unfold padCost sideError
    push_cast
    ring

end
end MultiTotal.Stage
