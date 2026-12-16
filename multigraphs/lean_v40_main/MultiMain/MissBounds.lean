import MultiMain.RestrictCosts

/-!
## Miss estimates on the original vertex set

The estimate for a paired pad uses its one charge bound on the union of
the two sides. The main terms subtract, while the two rounding errors
add. Any further loss can be charged once at each affected vertex.
-/

namespace MultiTotal.Stage.FirstOutput

open Finset TotalColoring.Split TotalColoring.Round
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {d N r n : ℕ} {G : Graph V E} {F : SimpleGraph V} {T : Finset (Finset V)}
    {L Z : I → Finset V} {a : I → ℝ} {U : Fin r → SimpleGraph V} {b w q : V → ℕ} {γ : ℝ}

omit [Fintype V] [DecidableEq V] in
private theorem charges (b : V → ℕ) (hq : ∀ x, w x ≤ q x) (S : Finset V) :
    (∑ x ∈ S, ((b x + w x : ℕ) : ℝ)) ≤
      (∑ x ∈ S, (b x : ℝ)) + ∑ x ∈ S, (q x : ℝ) := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [Nat.cast_add]
  exact add_le_add le_rfl (Nat.cast_le.mpr (hq x))

variable (o : FirstOutput G F T L Z a U b w d N n γ) (hq : ∀ x, w x ≤ q x)

include o hq

theorem miss_sum (S : Finset V) (hs : S ∈ T) :
    (∑ x ∈ S, (requests U x : ℝ)) ≤ r * (S.card : ℝ) / ((N*d:ℕ):ℝ) +
      n * (18 * err d) + incomingCost d N r n γ * S.card + ∑ x ∈ S, (q x : ℝ) := by
  have high := (abs_le.mp (o.near S hs)).2
  rw [sum_sub_distrib] at high
  linarith only [high, charges b hq S, o.test S hs]

theorem miss_singleton (x : V) (hx : {x} ∈ T) :
    (requests U x : ℝ) ≤ (r : ℝ) / ((N*d:ℕ):ℝ) + n * (18 * err d) +
      incomingCost d N r n γ + q x := by
  simpa only [sum_singleton, card_singleton, Nat.cast_one, mul_one] using o.miss_sum hq {x} hx

theorem miss_balance (i : I) (left : L i ∈ T) (right : Z i ∈ T)
    (dis : Disjoint (L i) (Z i)) (order : (Z i).card ≤ (L i).card) :
    |(∑ x ∈ L i, (requests U x : ℝ)) - (∑ x ∈ Z i, (requests U x : ℝ))| ≤
      r * ((L i).card - (Z i).card : ℝ) / ((N*d:ℕ):ℝ) + n * (34 * err d) +
        padCost d N r n (a i) γ + ∑ x ∈ L i ∪ Z i, (q x : ℝ) := by
  have hl := o.near _ left
  have hz := o.near _ right
  rw [sum_sub_distrib, abs_le] at hl hz
  have cap := (charges b hq (L i ∪ Z i)).trans (add_le_add (o.block i) le_rfl)
  rw [sum_union dis] at cap
  have nn (S : Finset V) : 0 ≤ ∑ x ∈ S, ((b x + w x : ℕ) : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have gap : 0 ≤ r * ((L i).card - (Z i).card : ℝ) / ((N*d:ℕ):ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr order)))
      (Nat.cast_nonneg _)
  rw [mul_sub, sub_div] at gap ⊢
  apply abs_le.mpr
  constructor
  · linarith only [hl.1, hz.2, nn (L i), cap, gap]
  · linarith only [hl.2, hz.1, nn (Z i), cap]

theorem miss_sum_loss (S : Finset V) (hs : S ∈ T) (l : V → ℕ) :
    (∑ x ∈ S, ((requests U x + l x : ℕ) : ℝ)) ≤ r * (S.card : ℝ) / ((N*d:ℕ):ℝ) +
      n * (18 * err d) + incomingCost d N r n γ * S.card + (∑ x ∈ S, (q x : ℝ)) +
        ∑ x ∈ S, (l x : ℝ) := by
  simp only [Nat.cast_add, sum_add_distrib]
  exact add_le_add (o.miss_sum hq S hs) le_rfl

theorem miss_singleton_loss (x : V) (hx : {x} ∈ T) (l : V → ℕ) (one : l x ≤ 1) :
    ((requests U x + l x : ℕ) : ℝ) ≤ (r : ℝ) / ((N*d:ℕ):ℝ) + n * (18 * err d) +
      incomingCost d N r n γ + q x + 1 := by
  rw [Nat.cast_add]
  exact add_le_add (o.miss_singleton hq x hx) (by exact_mod_cast one)

theorem miss_balance_loss (i : I) (left : L i ∈ T) (right : Z i ∈ T)
    (dis : Disjoint (L i) (Z i)) (order : (Z i).card ≤ (L i).card) (l : V → ℕ) :
    |(∑ x ∈ L i, ((requests U x + l x : ℕ) : ℝ)) -
      (∑ x ∈ Z i, ((requests U x + l x : ℕ) : ℝ))| ≤
      r * ((L i).card - (Z i).card : ℝ) / ((N*d:ℕ):ℝ) + n * (34 * err d) +
        padCost d N r n (a i) γ + (∑ x ∈ L i ∪ Z i, (q x : ℝ)) +
          ∑ x ∈ L i ∪ Z i, (l x : ℝ) := by
  have bound := abs_le.mp (o.miss_balance hq i left right dis order)
  have nn (S : Finset V) : 0 ≤ ∑ x ∈ S, (l x : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  simp only [Nat.cast_add, sum_add_distrib, sum_union dis, abs_le] at bound ⊢
  constructor
  · linarith only [bound.1, nn (L i)]
  · linarith only [bound.2, nn (Z i)]

end
end MultiTotal.Stage.FirstOutput
