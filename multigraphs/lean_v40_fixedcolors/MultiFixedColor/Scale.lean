import MultiFixedColor.OwnerPrice
import MultiFixedColor.Pair
import MultiSlot.UnusedPlace

/-! Scale comparisons for the placement of vertices and the
second, unused color on each tight or small part. The argument
uses a single charge for the two kinds of parts. -/

namespace MultiTotal.FixedColor

open Finset Slots
open scoped Classical
noncomputable section

def cost (η t : ℝ) := 2*η/t

structure RowScale (d p : ℕ) (a w t l ρ ν θ θ₂ η : ℝ) : Prop where
  limits : OwnerScale a charge w t l
  vn : 0 ≤ ν
  light : 20*ν ≤ l
  close : ρ ≤ l/100
  spread : 100*w ≤ ρ
  thin : η ≤ w
  en : 0 ≤ η
  tiny : cost η t ≤ t/10000
  space : cost η t ≤ ρ/2
  plenty : 5*(charge:ℝ)*cost η t*d ≤ θ₂*p/2
  many : 6*(charge:ℝ)+5 ≤ w*d
  large : 80 ≤ l/8*d
  big : 1000 ≤ d
  scale : 2*θ ≤ a
  saving : 100*a ≤ t

namespace RowScale

variable {d p : ℕ} {a w t l ρ ν θ θ₂ η : ℝ} (h : RowScale d p a w t l ρ ν θ θ₂ η)
include h

theorem paid : η ≤ cost η t := by
  rw [cost,le_div_iff₀ h.limits.tp]
  linarith only [mul_le_mul_of_nonneg_left h.limits.tl h.en,h.en]

theorem wide : 2*cost η t*d ≤ θ₂*p/2 := by
  have large : 7 ≤ (charge:ℝ) := by exact_mod_cast charge_large
  refine le_trans ?_ h.plenty
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [large]) (h.en.trans h.paid)) (by positivity)

theorem density : η ≤ 100*w := by linarith only [h.thin,h.limits.root]

theorem long : 100 ≤ t*d := by
  linarith only [h.large,mul_le_mul_of_nonneg_right h.limits.lt (Nat.cast_nonneg (α := ℝ) d)]

theorem funds : 101*w*d + 3*(charge:ℝ) + 2 + 18*(a*d+1) ≤ t*d := by
  have large : 7 ≤ (charge:ℝ) := by exact_mod_cast charge_large
  have wd : 10000*w ≤ t := by linarith only [h.limits.lt,h.close,h.spread]
  have dn := Nat.cast_nonneg (α := ℝ) d
  linarith only [h.many,h.long,mul_le_mul_of_nonneg_right wd dn,
    mul_le_mul_of_nonneg_right h.saving dn,large]

theorem ordinary_room {m : ℕ} (size : 7*t*d ≤ (m:ℝ)) :
    101*w*d+2+3*(a*d+1) ≤ (m:ℝ) := by
  linarith only [size,h.funds,h.long,mul_nonneg h.limits.positive.le
    (Nat.cast_nonneg (α := ℝ) d),Nat.cast_nonneg (α := ℝ) charge]

theorem paired_room : 2*w*d+3*(charge:ℝ)+18*(a*d+1) ≤ t*d := by
  linarith only [h.funds,mul_nonneg h.limits.root (Nat.cast_nonneg (α := ℝ) d)]

end RowScale

variable {V E C : Type} [Fintype C] [DecidableEq C] [Nonempty C] {G : Graph V E}
    {R : Finset E} (A : (G.spanning R).Painting C) (S : Finset V) (f : V → C)
    {d p : ℕ} {a z l ρ ν θ η t θ₂ : ℝ} (sc : RowScale d p a z t l ρ ν θ θ₂ η)

include sc

theorem ordinary_unused {e : ℕ} (free : ∀ x ∈ S, ¬A.hit (f x) x)
    (degree : ∀ x ∈ S, ((G.star R x).card:ℝ) ≤ a*d)
    (room : S.card ≤ 2*Fintype.card C) (lower : 7*t*d ≤ (S.card:ℝ))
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
    (side : SidePlan d charge S.card t F L U)
    (hits : ∀ c, (A.coverage S c:ℝ) ≤ 2*z*d)
    (vertices : ∀ c, (S.filter fun x => f x = c).card = L c) :
    ∃ u : V → C, (∀ x ∈ S, ¬A.hit (u x) x ∧ f x ≠ u x) ∧
      ∀ c, (S.filter fun x => u x = c).card = U c := by
  have col (c : C) :
      (A.coverage S c : ℝ) + (S.filter fun x => f x = c).card ≤ 2*z*d+3*(charge:ℝ) := by
    rw [vertices c]
    exact add_le_add (hits c) (by exact_mod_cast side.vcap c)
  obtain ⟨T,each,many⟩ := side.many
  refine assign_unused A S f U (k := 18) side.unused degree col
    ⟨T,fun c => (each c).1,fun c => (each c).2,?_⟩
  rw [← Nat.cast_sum,Nat.cast_ofNat]
  exact sc.paired_room.trans many

end
end MultiTotal.FixedColor
