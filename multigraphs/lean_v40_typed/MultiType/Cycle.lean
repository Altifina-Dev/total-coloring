import MultiSlot.Unused
import MultiSlot.PairedCounts

/-! Give one unused slot to each remaining odd column. The support
sum shows that the leftover slots come in pairs. The core may be larger than the palette.
Allow each color to receive up to half of N + 3 pairs. -/

namespace MultiTotal.Ordinary

open Finset
open scoped Classical

theorem cycle_plan {C : Type} [Fintype C] (m : ℕ) (h : C → ℕ) {e N : ℕ}
    (room : m ≤ (N+2)*Fintype.card C) (fit : (columns m h).card ≤ m)
    (total : (∑ c, (m-h c)) = 2*e + m) :
    ∃ U : C → ℕ, (∑ c, U c) = m ∧ (∀ c, U c ≤ N+5) ∧
      ∀ c, U c ≤ m-h c → Even (m-h c-U c) := by
  have odd : (∑ c, (m-h c) % 2) = (columns m h).card := by
    rw [columns,card_filter]
    refine sum_congr rfl fun c _ => ?_
    simp only [Nat.odd_iff]
    split <;> omega
  have split : (∑ c, ((m-h c) % 2 + 2*((m-h c)/2))) = ∑ c, (m-h c) :=
    sum_congr rfl fun c _ => Nat.mod_add_div _ _
  rw [sum_add_distrib,← mul_sum,odd,total] at split
  let k := (m-(columns m h).card)/2
  have left : (columns m h).card + 2*k = m := by unfold k; omega
  have enough : k ≤ ∑ _c : C, (N+3)/2 := by
    rw [sum_const,card_univ,Nat.nsmul_eq_mul]
    have h := Nat.mul_le_mul_right (Fintype.card C) (show N+2 ≤ 2*((N+3)/2) by omega)
    rw [Nat.mul_assoc,Nat.mul_comm ((N+3)/2)] at h
    omega
  obtain ⟨R,size,cap⟩ := Slots.Paired.subcounts (fun _ : C => (N+3)/2) enough
  let U (c : C) := (m-h c) % 2 + 2*R c
  refine ⟨U,?_,?_,?_⟩
  · unfold U
    rw [sum_add_distrib,← mul_sum,odd,size]
    exact left
  · intro c
    have := cap c
    unfold U
    omega
  · intro c le
    rw [Nat.even_iff]
    unfold U at le ⊢
    omega

end MultiTotal.Ordinary
