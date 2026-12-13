import TotalColoring.FlowChoiceLaw
import TotalColoring.FlowLong

/-! Total outcome mass over all transfer variables. A union bound
may use any finite cover of the positive outcomes. -/

namespace TotalColoring.Flow.Table

open Finset FlowChoice
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] {S : C → Finset V} {n : ℕ}
    (U : Table S n) (H F : Index S → Pick V n → Prop)

noncomputable def hitMass := ∑ i, chance U.law i (H i)

theorem hitMass_nn : 0 ≤ U.hitMass H := sum_nonneg fun i _ => chance_nn _ i _

theorem hitMass_or :
    U.hitMass (fun i a => H i a ∨ F i a) ≤ U.hitMass H + U.hitMass F := by
  unfold hitMass chance
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a _
  by_cases left : H i a <;> by_cases right : F i a <;>
    simp [left, right, U.law.nonneg i a]

theorem hitMass_cover {T : Type} (D : Finset T) (E : T → Index S → Pick V n → Prop)
    {u : ℝ} (cover : ∀ i a, 0 < U.law.atom i a → H i a → ∃ t ∈ D, E t i a)
    (cost : ∀ t ∈ D, U.hitMass (E t) ≤ u) : U.hitMass H ≤ D.card * u := by
  calc
    _ ≤ ∑ t ∈ D, U.hitMass (E t) := by
      unfold hitMass chance
      rw [sum_comm (s := D)]
      apply sum_le_sum
      intro i _
      rw [sum_comm (s := D)]
      apply sum_le_sum
      intro a _
      have nn (t : T) : 0 ≤ if E t i a then U.law.atom i a else 0 := by
        split
        · exact U.law.nonneg i a
        · exact le_rfl
      by_cases hit : H i a
      · rw [ite_eq_left hit]
        rcases (U.law.nonneg i a).eq_or_lt with zero | pos
        · rw [← zero]
          simp
        obtain ⟨t, ht, event⟩ := cover i a pos hit
        exact (ite_eq_left event).symm.le.trans (single_le_sum (fun t _ => nn t) ht)
      rw [ite_eq_right hit]
      exact sum_nonneg fun t _ => nn t
    _ ≤ ∑ _t ∈ D, u := sum_le_sum cost
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem hitMass_eq (E : C → V → Pick V n → Prop) :
    U.hitMass (fun i a => E i.1 i.2.val a) =
      ∑ c, ∑ x ∈ S c, ∑ a, if E c x a then weight U.direct U.long c x a else 0 := by
  rw [hitMass, Fintype.sum_sigma]
  apply sum_congr rfl
  intro c _
  rw [← sum_attach (S c) (fun x => ∑ a, if E c x a then weight U.direct U.long c x a else 0)]
  rfl

variable [DecidableEq (Index S)]

theorem partner_mono (i : Index S)
    (incl : ∀ j, j ≠ i → ∀ b, 0 < U.law.atom j b → H j b → F j b) :
    ∑ j ∈ univ.erase i, chance U.law j (H j) ≤ U.hitMass F := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
    (f := fun j => chance U.law j (F j)) (fun j _ _ => chance_nn _ j _))
  apply sum_le_sum
  intro j hj
  apply sum_le_sum
  intro b _
  rcases (U.law.nonneg j b).eq_or_lt with zero | pos
  · simp [← zero]
  by_cases hit : H j b
  · rw [ite_eq_left hit, ite_eq_left (incl j (mem_erase.mp hj).1 b pos hit)]
  rw [ite_eq_right hit]
  split <;> first | exact pos.le | exact le_rfl

end TotalColoring.Flow.Table
