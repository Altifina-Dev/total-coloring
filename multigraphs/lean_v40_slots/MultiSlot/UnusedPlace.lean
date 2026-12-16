import MultiSlot.UnusedSupport
import MultiSlot.Scale
import MultiSlot.Paired

/-! Placement after assigning vertex colors. The ordinary placement
exhausts the parity prescription. For a paired side the correction
multiplicities can be large, so only the extra slots enter the row
estimate for Hall's theorem. -/

namespace MultiTotal.Slots

open Finset
open scoped Classical

variable {V E C : Type} [Fintype C] [DecidableEq C] [Nonempty C] {G : Graph V E}
    {R : Finset E} (A : (G.spanning R).Painting C) (S : Finset V) (f : V → C)
    {d p : ℕ} {a z l ρ ν θ η : ℝ} (sc : Scale d p a z l ρ ν θ η)

include sc

theorem ordinary_unused {e : ℕ} (free : ∀ x ∈ S, ¬A.hit (f x) x)
    (degree : ∀ x ∈ S, ((G.star R x).card:ℝ) ≤ a*d)
    (room : S.card ≤ 2*Fintype.card C) (lower : 0.49*d ≤ (S.card:ℝ))
    (hits : ∀ c, (A.coverage S c:ℝ) ≤ 101*z*d)
    (vertices : ∀ c, (S.filter fun x => f x = c).card ≤ 2)
    (fit : (Ordinary.columns S.card
      (fun c => A.coverage S c + (S.filter fun x => f x = c).card)).card ≤ S.card)
    (total : (∑ c, (S.card - (A.coverage S c + (S.filter fun x => f x = c).card))) =
      2*e + S.card) :
    ∃ u : V → C, (∀ x ∈ S, ¬A.hit (u x) x ∧ f x ≠ u x) ∧
      (∀ c, Even (S.card - (A.coverage S c + (S.filter fun x => f x = c).card +
        (S.filter fun x => u x = c).card))) ∧
      ∀ c, (S.filter fun x => u x = c).card ≤ 3 := by
  let h (c : C) := A.coverage S c + (S.filter fun x => f x = c).card
  obtain ⟨U,sum,cap,parity⟩ := Ordinary.unused_plan S.card h room fit total
  have col (c : C) :
      (A.coverage S c : ℝ) + (S.filter fun x => f x = c).card ≤ 101*z*d+2 :=
    add_le_add (hits c) (by exact_mod_cast vertices c)
  have pay : 101*z*d+2+(3:ℕ)*(a*d+1) ≤ ∑ c, (U c : ℝ) := by
    rw [← Nat.cast_sum,sum,Nat.cast_ofNat]
    exact sc.ordinary_room lower
  obtain ⟨u,ok,count⟩ := assign_unused A S f U (k := 3) sum degree col
    ⟨U,fun _ => le_rfl,cap,pay⟩
  refine ⟨u,ok,fun c => ?_,fun c => (count c).trans_le (cap c)⟩
  have available : h c + U c ≤ S.card := by
    rw [← count c]
    exact support_bound A S f u free ok c
  rw [count c,← Nat.sub_sub]
  exact parity c (by omega)

theorem paired_unused {F : Finset C} {L U : C → ℕ}
    (degree : ∀ x ∈ S, ((G.star R x).card:ℝ) ≤ a*d)
    (side : SidePlan d charge S.card F L U)
    (hits : ∀ c, (A.coverage S c:ℝ) ≤ 2*z*d)
    (vertices : ∀ c, (S.filter fun x => f x = c).card = L c) :
    ∃ u : V → C, (∀ x ∈ S, ¬A.hit (u x) x ∧ f x ≠ u x) ∧
      ∀ c, (S.filter fun x => u x = c).card = U c := by
  have col (c : C) :
      (A.coverage S c : ℝ) + (S.filter fun x => f x = c).card ≤ 2*z*d+3*(charge:ℝ) := by
    rw [vertices c]
    exact add_le_add (hits c) (by exact_mod_cast side.vcap c)
  obtain ⟨T,each,many⟩ := side.many
  refine assign_unused A S f U (k := 7) side.unused degree col
    ⟨T,fun c => (each c).1,fun c => (each c).2,?_⟩
  rw [← Nat.cast_sum,Nat.cast_ofNat]
  exact sc.paired_room.trans many

end MultiTotal.Slots
