import TotalColoring.RoundFlat

/-! Lift the vertex sets and the endpoints of the named edge tests
to the layers of the paired lists. The deletion step needs both
families. The loss tests only need the first. -/

namespace MultiTotal.Rounding

open Finset TotalColoring TotalColoring.Round
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
  {d p : ℕ}

def layers (I : Type) [Fintype I] (S : Finset V) := (univ : Finset I) ×ˢ S

def lifted (I : Type) [Fintype I] [DecidableEq I] (T : Finset (Finset V)) :=
  T.image (layers I)

theorem lifted_few (I : Type) [Fintype I] [DecidableEq I] (T : Finset (Finset V))
    (few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p) (x : I × V) :
    ((lifted I T).filter fun S => x ∈ S).card ≤ d ^ p := by
  refine le_trans (card_le_card ?_) (card_image_le.trans (few x.2) :
    ((T.filter fun S => x.2 ∈ S).image (layers I)).card ≤ d ^ p)
  intro R hr
  obtain ⟨hu, hit⟩ := mem_filter.mp hr
  obtain ⟨S, hs, rfl⟩ := mem_image.mp hu
  exact mem_image.mpr ⟨S, mem_filter.mpr ⟨hs, (mem_product.mp hit).2⟩, rfl⟩

theorem lifted_size (count : 2 * Fintype.card I ≤ d) (T : Finset (Finset V))
    (small : ∀ S ∈ T, 3 * S.card ≤ d ^ 2) (R) (hr : R ∈ lifted I T) :
    3 * R.card ≤ d ^ 3 := by
  obtain ⟨S, hs, rfl⟩ := mem_image.mp hr
  rw [show (layers I S).card = Fintype.card I * S.card by simp [layers],
    mul_comm (Fintype.card I), ← mul_assoc, show 3 = 2 + 1 by rfl, pow_succ]
  exact Nat.mul_le_mul (small S hs) (by omega)

theorem add_tests (T : Finset (Finset V)) (W : Finset (Finset E))
    (U : Finset E → Finset V) (two : 2 ≤ d)
    (few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p)
    (readers : ∀ x, (W.filter fun R => x ∈ U R).card ≤ d ^ p) (x : V) :
    ((T ∪ W.image U).filter fun S => x ∈ S).card ≤ d ^ (p+1) := by
  have cap : ((W.image U).filter fun S => x ∈ S).card ≤ d ^ p := by
    refine le_trans (card_le_card ?_) (card_image_le.trans (readers x) :
      ((W.filter fun R => x ∈ U R).image U).card ≤ d ^ p)
    intro S hs
    obtain ⟨hu, hx⟩ := mem_filter.mp hs
    obtain ⟨R, hr, rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨R, mem_filter.mpr ⟨hr, hx⟩, rfl⟩
  rw [filter_union, pow_succ]
  exact (card_union_le _ _).trans ((Nat.add_le_add (few x) cap).trans
    ((mul_two _).ge.trans (Nat.mul_le_mul_left _ two)))

end
end MultiTotal.Rounding
