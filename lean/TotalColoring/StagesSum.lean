import TotalColoring.StagesData

/-! Section 5. Restriction to one copy preserves the tested sums.
Crossing edges can add misses when we restrict. Their local and
block bounds add to the corresponding bounds from the later stages. -/

namespace TotalColoring.Stages

open Restore Round Split Finset

variable {V K C : Type}

theorem sum_layer {B : Type} [AddCommMonoid B] (i : C) (S : Finset V) (f : C × V → B) :
    ∑ y ∈ layer i S, f y = ∑ x ∈ S, f (i, x) := by
  rw [layer, sum_map]
  rfl

theorem layer_union [DecidableEq V] [DecidableEq C] (i : C) (S T : Finset V) :
    layer i (S ∪ T) = layer i S ∪ layer i T := by
  ext x
  simp [and_or_left]

theorem slope_layer (i : C) (Y Z U : Finset V) (X : V → Finset V) (N : ℕ) (b : ℝ) :
    slope (layer i Y) (layer i Z) (layer i U) (parts C X) N b = slope Y Z U X N b := by
  simp only [slope, arcs_card, sum_layer, parts, card_layer]

theorem toll_layer (i : C) (U : Finset V) (d : ℕ) (b : ℝ) :
    toll (layer i U) d b = toll U d b := by
  rw [toll, card_layer, toll]

theorem grant_add (d N r s n : ℕ) (γ : ℝ) :
    grant d N (r+s) (n+1) γ = grant d N s n γ + rate d N r γ := by
  unfold grant rate
  push_cast
  ring

variable [Fintype V] [DecidableEq V] {d N t r s j n : ℕ} {L g β γ : ℝ}
    {A : Finset (Finset V)} {Y Z U : K → Finset V} {X : V → Finset V}
    {G F : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph (Copies d × V)} [DecidableRel H.Adj]
    {J : Fin r → SimpleGraph V} {M : Fin s → SimpleGraph (Copies d × V)}
    {a : Copies d × V → ℕ}

theorem stage_sums (pick : Picked G A d N j t r L J)
    (step : Step G F H A Y Z U X J t N g β γ)
    (later : Output H (clone (Copies d) F ⊔ H) (layers (Copies d) A)
      (parts (Copies d) Y) (parts (Copies d) Z) (parts (Copies d) U) (parts (Copies d) X)
      M a d N n γ)
    (i : Copies d) (J' : Fin (r+s) → SimpleGraph V) (a' : V → ℕ)
    (upper : ∀ x, a' x ≤ a (i, x) + cross H i x)
    (eq : ∀ x, (requests J' x : ℝ) - a' x =
      requests J x + ((requests M (i, x) : ℝ) - a (i, x))) :
    (∀ S ∈ A, |(∑ x ∈ S, ((requests J' x : ℝ) - a' x)) -
      ((r+s : ℕ) : ℝ) * (S.card / (N : ℝ))| ≤ ((n+1 : ℕ) : ℝ) * (17 * err d)) ∧
    (∀ S ∈ A, (∑ x ∈ S, (a' x : ℝ)) ≤ S.card * grant d N (r+s) (n+1) γ +
      ((n+1 : ℕ) : ℝ) * err d) ∧
    ∀ k, (∑ x ∈ Y k ∪ Z k, (a' x : ℝ)) ≤
      ((r+s : ℕ) : ℝ) * slope (Y k) (Z k) (U k) X N (γ*d/3) +
      ((n+1 : ℕ) : ℝ) * toll (U k) d (γ*d/3) := by
  have cost (S : Finset V) : (∑ x ∈ S, (a' x : ℝ)) ≤
      (∑ y ∈ layer i S, (a y : ℝ)) + ((∑ x ∈ S, cross H i x : ℕ) : ℝ) := by
    rw [sum_layer, Nat.cast_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    exact_mod_cast upper x
  refine ⟨?_, ?_, ?_⟩
  · intro S hs
    have old := pick.requests_near hs
    have next := later.near _ (layer_mem_layers i hs)
    rw [sum_layer, card_layer] at next
    rw [sum_congr rfl (fun x _ => eq x), sum_add_distrib]
    simp only [abs_le, Nat.cast_add, Nat.cast_one] at old next ⊢
    constructor <;> linarith only [old.1, old.2, next.1, next.2]
  · intro S hs
    have next := later.test _ (layer_mem_layers i hs)
    rw [card_layer] at next
    refine ((cost S).trans (add_le_add next (step.test i S hs))).trans_eq ?_
    rw [grant_add, Nat.cast_add, Nat.cast_one]
    ring
  · intro k
    have next := later.block (i, k)
    simp only [parts, ← layer_union, slope_layer, toll_layer] at next
    refine ((cost _).trans (add_le_add next (step.block i k))).trans_eq ?_
    push_cast
    ring

end TotalColoring.Stages
