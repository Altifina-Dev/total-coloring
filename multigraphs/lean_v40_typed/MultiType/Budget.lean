import MultiType.Scale
import MultiType.Designate

/-! The losses of designations pay for the matched pairs. Both
sides retain enough positions to apply Hall to unused colors. -/

namespace MultiTotal.Typed

open Finset Slots
open scoped Classical
noncomputable section

variable {C L : Type} [Fintype C] [Fintype L] {N d t n m : ℕ} {a q b ρ : ℝ}

theorem trade_limit {s : C ⊕ L → ℤ} {w : ℝ} (dp : 0 < d)
    (width : w ≤ ((N:ℝ)+2)*d) (h : Trade.bounds s d w (10^8)) :
    (∀ c, (s c).natAbs ≤ cap N) ∧ half s ≤ 0.55*d+0.01*w := by
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr dp
  have step : ⌈w/d⌉₊ ≤ N+2 := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ pos,Nat.cast_add,Nat.cast_ofNat]
    exact width
  constructor
  · intro c
    have point : |(s c:ℝ)| ≤ 40*((10:ℝ)^8+10)*⌈w/d⌉₊ := by
      rcases c with i | l
      · exact h.early i
      · exact h.late l
    have le : ((s c).natAbs:ℝ) ≤ 40*((10:ℝ)^8+10)*((N:ℝ)+2) := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
      exact point.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast step) (by positivity))
    unfold cap charge
    exact_mod_cast le
  · rw [half_mass]
    exact h.upper

variable {s : C → ℤ} {F H : Finset C} {X Y : C → ℕ}

theorem price (sc : Small N a q b ρ) (sz : Size N d b ρ)
    (sel : Designation s F H m n (cap N) X Y t)
    (fewA : (F.card:ℝ) ≤ 200*((N:ℝ)+2)*a*d)
    (fewB : (H.card:ℝ) ≤ 200*((N:ℝ)+2)*a*d)
    (sizeA : (m:ℝ) ≤ ((N:ℝ)+2)*d) (sizeB : (n:ℝ) ≤ ((N:ℝ)+2)*d) :
    (t:ℝ) ≤ 0.01*d ∧ (t:ℝ)*((m:ℝ)+n) ≤ ρ/3*d^2 := by
  have lost := (Nat.cast_le (α := ℝ)).mpr sel.lost
  rw [Nat.cast_mul,Nat.cast_add] at lost
  have pay : (t:ℝ) ≤ (cap N:ℝ)*(400*((N:ℝ)+2)*a*d) :=
    lost.trans (mul_le_mul_of_nonneg_left (by linarith only [fewA,fewB]) (by positivity))
  have dn := Nat.cast_nonneg (α := ℝ) d
  have cost : 6*((N:ℝ)+2)*t ≤ ρ*d := by
    linarith only [mul_le_mul_of_nonneg_left pay (by positivity : 0 ≤ 6*((N:ℝ)+2)),
      mul_le_mul_of_nonneg_right sc.pair dn]
  constructor
  · linarith only [cost,mul_le_mul_of_nonneg_right sz.rs dn,Nat.cast_nonneg (α := ℝ) t,dn,
      show 0 ≤ (N:ℝ)*t by positivity]
  · linarith only [mul_le_mul_of_nonneg_left (add_le_add sizeA sizeB) (Nat.cast_nonneg (α := ℝ) t),
      mul_le_mul_of_nonneg_right cost dn]

theorem fit (sel : Designation s F H m n (cap N) X Y t)
    (hm : 0.49*d ≤ (m:ℝ)) (hn : 0.49*d ≤ (n:ℝ))
    (diff : |(m:ℝ)-n| ≤ 0.001*d)
    (mass : half s ≤ 0.55*d + 0.01*max (m:ℝ) n)
    (pair : (t:ℝ) ≤ 0.01*d) (big : 1000 ≤ d) :
    (t:ℝ) + ((∑ c, X c:ℕ):ℝ) + 0.15*d ≤ m ∧
    (t:ℝ) + ((∑ c, Y c:ℕ):ℝ) + 0.15*d ≤ n := by
  have xa : 2*(∑ c, X c) + n ≤ t + (∑ c, X c) + (∑ c, Y c) + m := by
    have := sel.floor
    have := sel.countA
    omega
  have yb : 2*(∑ c, Y c) + m ≤ t + (∑ c, X c) + (∑ c, Y c) + n + 1 := by
    have := sel.ceil
    have := sel.countB
    omega
  have ca := (Nat.cast_le (α := ℝ)).mpr xa
  have cb := (Nat.cast_le (α := ℝ)).mpr yb
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_add,Nat.cast_add] at ca
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_add,Nat.cast_add,
    Nat.cast_add,Nat.cast_one] at cb
  have dp : (1000:ℝ) ≤ d := by exact_mod_cast big
  obtain ⟨le,ge⟩ := abs_le.mp diff
  rcases le_total (m:ℝ) n with h|h
  · rw [max_eq_right h] at mass
    constructor <;> linarith only [mass,hm,hn,le,ge,pair,sel.sum,ca,cb,dp]
  · rw [max_eq_left h] at mass
    constructor <;> linarith only [mass,hm,hn,le,ge,pair,sel.sum,ca,cb,dp]

theorem placement (sc : Small N a q b ρ) (sz : Size N d b ρ)
    (pair : (t:ℝ) ≤ 0.01*d) (card : Fintype.card C = d+2) :
    (Fintype.card C:ℝ)/2 + 1 + t + 4*a*d < Fintype.card C ∧
    (Fintype.card C:ℝ)/2 + 1 + t + 2*((d/6:ℕ):ℝ) ≤ Fintype.card C ∧
    2*a*d + a*d + (d:ℝ)/40 < ((d/6:ℕ):ℝ) := by
  have big := sz.big
  have large : (1000:ℝ) ≤ d := by exact_mod_cast big
  have lo : (d:ℝ) ≤ 6*((d/6:ℕ):ℝ)+5 := by exact_mod_cast (show d ≤ 6*(d/6)+5 by omega)
  have hi : 6*((d/6:ℕ):ℝ) ≤ d := by exact_mod_cast (show 6*(d/6) ≤ d by omega)
  rw [card,Nat.cast_add,Nat.cast_ofNat]
  refine ⟨?_,?_,?_⟩ <;> linarith only [lo,hi,pair,large,
    mul_le_mul_of_nonneg_right sc.tiny (Nat.cast_nonneg (α := ℝ) d)]

end
end MultiTotal.Typed
