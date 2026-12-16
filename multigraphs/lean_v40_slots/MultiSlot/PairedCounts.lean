import MultiTrade.Result

/-!
# Initial slots on a paired core

The signed sum determines the two totals of the initial corrections.
The finite selection argument of v66 works with arbitrary color names.
It is applied here after deleting forbidden colors from one side.
-/

namespace MultiTotal.Slots

open Finset
open scoped Classical
noncomputable section

variable {C : Type} [Fintype C]

def half (s : C → ℤ) : ℝ := ((∑ c, (s c).natAbs : ℕ) : ℝ) / 2

theorem half_mass {B : Type} [Fintype B] (s : C ⊕ B → ℤ) :
    half s = Trade.mass s := by
  have cast (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  simp only [half,Fintype.sum_sum_type,Nat.cast_add,Nat.cast_sum,cast,Trade.mass,
    Bits.halfSum,Trade.early,Bits.signedMass,Trade.finalPart,Int.cast_sum,Int.cast_abs]

namespace Paired

theorem totals (s : C → ℤ) {mA mB : ℕ}
    (signed : ∑ c, s c = -2*((mA:ℤ)-mB)) :
    ∃ k : ℕ, half s = (k:ℝ) ∧
      (∑ c, (-s c).toNat) + mB = k + mA ∧
      (∑ c, (s c).toNat) + mA = k + mB := by
  have abs : (∑ c, (s c).natAbs) =
      (∑ c, (-s c).toNat) + ∑ c, (s c).toNat := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun c _ => by omega
  have diff : ((∑ c, (s c).toNat : ℕ) : ℤ) - ((∑ c, (-s c).toNat : ℕ) : ℤ) =
      -2*((mA:ℤ)-mB) := by
    rw [← signed,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
    exact sum_congr rfl fun c _ => by change ((s c).toNat : ℤ) - _ = s c; omega
  let k := (∑ c, (s c).natAbs) / 2
  have even : (∑ c, (s c).natAbs) = 2*k := by unfold k; omega
  refine ⟨k,?_,by omega⟩
  rw [half,even,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem subcounts {k : ℕ} (a : C → ℕ) (large : k ≤ ∑ c, a c) :
    ∃ t : C → ℕ, (∑ c, t c) = k ∧ ∀ c, t c ≤ a c := by
  let Y := Σ c, Fin (a c)
  have size : k ≤ (univ : Finset Y).card := by simpa [Y,Fintype.card_sigma] using large
  obtain ⟨S,_,count⟩ := exists_subset_card_eq size
  refine ⟨fun c => (S.filter fun y => y.1 = c).card,?_,?_⟩
  · rw [sum_card_fiberwise_eq_card_filter S univ (fun y : Y => y.1)]
    simpa using count
  · intro c
    have sub : (S.filter fun y => y.1 = c) ⊆
        univ.image (fun i : Fin (a c) => (⟨c,i⟩ : Y)) := by
      rintro ⟨j,i⟩ h
      have e : j = c := (mem_filter.mp h).2
      subst j
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem designate (a : C → ℕ) (F : Finset C) {g k : ℕ} (cap : ∀ c, a c ≤ 2*g)
    (room : k + F.card*(2*g) ≤ ∑ c, a c) :
    ∃ x : C → ℕ, (∑ c, x c) = k ∧ (∀ c, x c ≤ a c) ∧ ∀ c ∈ F, x c = 0 := by
  let b c := if c ∈ F then 0 else a c
  have amount : k ≤ ∑ c, b c := by
    have split : (∑ c, a c) = (∑ c, b c) + ∑ c ∈ F, a c := by
      have all : (univ.filter fun c => c ∈ F) = F := by ext; simp
      conv_rhs => rhs; rw [← all,sum_filter]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun c _ => by unfold b; split <;> simp
    have lost : (∑ c ∈ F, a c) ≤ F.card*(2*g) := by
      simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum (s := F) (fun c _ => cap c)
    omega
  obtain ⟨x,count,le⟩ := subcounts b amount
  refine ⟨x,count,fun c => (le c).trans ?_,fun c hc => ?_⟩
  · unfold b
    split <;> omega
  · exact Nat.eq_zero_of_le_zero (by simpa [b,hc] using le c)

end Paired
end
end MultiTotal.Slots
