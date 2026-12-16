import MultiFixedColor.TableBase
import MultiOwner.Forbidden

/-! A tight part uses the exterior bound, a hidden small part uses
the visibility threshold, and an exposed part uses the exclusions
made before choosing its slots. -/

namespace MultiTotal.FixedColor

open Finset Owners
open scoped Classical
noncomputable section

variable {V E C X : Type} [Fintype X] [Fintype C] [DecidableEq C]
    (G : Graph V E) [DecidableRel G.underlying.Adj] {R : Finset E}
    (A : (G.spanning R).Painting C) {O : Finset V} (f : ↥O → C)
    (S : Finset V) (U : X → Finset V) (slots : X → C)
    {d g : ℕ} {a w t lam ρ ν : ℝ}

def PartTest (d : ℕ) (w t lam ρ ν : ℝ) : Prop :=
  ((1-2*ρ)*d ≤ (Fintype.card X : ℝ) ∧
    (∀ i, (A.coverage S i : ℝ) ≤ 101*w*d) ∧
    ∀ i, Bits.reached G.underlying f S i ≤ (1-lam+2*ν)*d) ∨
  ((∀ i, (A.coverage S i : ℝ) ≤ 2*w*d) ∧
    ∀ i, Bits.reached G.underlying f S i ≤ (2*t+2*ν)*d) ∨
  ∀ y, ((S.filter fun v => slots y ∈ forbidden G A f v).card : ℝ) ≤ t*d

theorem table_room (h : OwnerScale a g w t lam) (vn : 0 ≤ ν) (light : 20*ν ≤ lam)
    (close : ρ ≤ lam/100) (spread : 100*w ≤ ρ)
    (size : 7*t*d ≤ (Fintype.card X : ℝ))
    (test : PartTest G A f S slots d w t lam ρ ν) (y : X) :
    ((S.filter fun v => slots y ∈ forbidden G A f v).card : ℝ) + lam/8*d ≤ Fintype.card X := by
  have loss := forbidden_color G A f S (slots y)
  have dn := Nat.cast_nonneg (α := ℝ) d
  rcases test with ⟨high,edge,outer⟩ | ⟨edge,outer⟩ | few
  · have tight : 101*w + (1-lam+2*ν) + lam/8 ≤ 1-2*ρ := by
      linarith only [vn,light,close,spread]
    linarith only [high,edge (slots y),outer (slots y),loss,mul_le_mul_of_nonneg_right tight dn]
  · have small : 2*w + (2*t+2*ν) + lam/8 ≤ 7*t := by
      linarith only [vn,light,close,spread,h.lt]
    linarith only [size,edge (slots y),outer (slots y),loss,mul_le_mul_of_nonneg_right small dn]
  · have exposed : t + lam/8 ≤ 7*t := by linarith only [h.lt,h.tp]
    linarith only [size,few y,mul_le_mul_of_nonneg_right exposed dn]

variable [DecidableEq X]

set_option maxHeartbeats 1400000 in
theorem restrict (h : OwnerScale a g w t lam) (vn : 0 ≤ ν) (light : 20*ν ≤ lam)
    (close : ρ ≤ lam/100) (spread : 100*w ≤ ρ) (dp : 0 < d) (large : 80 ≤ lam/8*d)
    (size : 7*t*d ≤ (Fintype.card X : ℝ))
    (inside : ∀ x, U x ⊆ S) (small : ∀ x, (U x).card ≤ 2)
    (apart : Pairwise fun i j => Disjoint (U i) (U j))
    (cap : ∀ c, (univ.filter fun y => slots y = c).card ≤ 3*g)
    (full : ∀ y ∈ O, ∀ e, G.Inc y e → e ∈ R)
    (degree : ∀ v ∈ S, ((G.star R v).card : ℝ) ≤ a*d)
    (mass : (Group.incidences G R S : ℝ) ≤ 100*w*d^2)
    (test : PartTest G A f S slots d w t lam ρ ν) :
    Restricted (allowed U (forbidden G A f) slots) (t*d) g (w/t^2) (lam/t) := by
  refine FixedColor.table S U _ slots h (Nat.cast_pos.mpr dp) large size inside small apart cap ?_ ?_
    (table_room G A f S slots h vn light close spread size test)
  · intro v hv
    have le := (Nat.cast_le (α := ℝ)).mpr (forbidden_card G A f full v)
    rw [Nat.cast_mul,Nat.cast_ofNat] at le
    linarith only [le,degree v hv]
  · have le := (Nat.cast_le (α := ℝ)).mpr (forbidden_total G A f full S)
    rw [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat] at le
    linarith only [le,mass]

end
end MultiTotal.FixedColor
