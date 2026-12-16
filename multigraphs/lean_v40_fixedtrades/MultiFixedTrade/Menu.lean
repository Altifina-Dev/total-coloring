import MultiFixedTrade.Action
import MultiFixedTrade.Range

/-! Discrepancies after the simultaneous trades. The two mass
bounds apply at every width. Only the uniform bound for tight
and small cores needs the upper bounds on their widths. -/

namespace MultiTotal.FixedTrade

open Finset Graph TotalColoring.Host Stage Trade Bits
open scoped Classical
noncomputable section

variable {p r d : ℕ} {m b κ δ γ t θ₂ η : ℝ} {a : Bool} {s : Fin r ⊕ Fin p → ℤ}

structure Menu (s : Fin r ⊕ Fin p → ℤ) (a : Bool) (d : ℕ) (m : ℝ) : Prop where
  grouped : a = true → mass s < 1.5*m
  ungrouped : a = false → mass s ≤ 0.55*d + 0.01*m
  point : ∀ c, |(s c:ℝ)| ≤ 40*((10:ℝ)^8+10)*⌈m/d⌉₊

theorem Menu.small (h : Menu s a d m)
    (grouped : a = true → m ≤ 0.53*d) (other : a = false → m ≤ 1.06*d) :
    mass s ≤ 0.80*d := by
  cases a
  · linarith only [h.ungrouped rfl,other rfl,Nat.cast_nonneg (α := ℝ) d]
  · linarith only [h.grouped rfl,grouped rfl,Nat.cast_nonneg (α := ℝ) d]

theorem menu_initial (sc : Attach.Scale p d θ₂ γ η) (pal : r+p = d+2)
    (fee : κ+4*δ ≤ γ/10000) (tiny : b ≤ γ/10000)
    (short : (p:ℝ) < t*d/4) (lower : 8*t*d ≤ m)
    (old : Placement.OffsetBounds (early s) a d m b (10^8) κ δ)
    (point : ∀ j, |(finalPart s j:ℝ)| ≤ 3+m/d)
    (sum : signedMass (finalPart s) ≤ max (p:ℝ) ((κ+4*δ)*m+6*b*d)) :
    Menu s a d m := by
  have large : 200200 ≤ (d:ℝ) :=
    sc.large.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) sc.gl)
  have dp : (0:ℝ) < d := by linarith only [large]
  have mp : 0 < m := by linarith only [short,lower,Nat.cast_nonneg (α := ℝ) p]
  have one : (1:ℝ) ≤ ⌈m/d⌉₊ :=
    Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (div_pos mp dp))
  have cost : (κ+4*δ)*m ≤ m/10000 :=
    mul_le_mul_of_nonneg_right (show κ+4*δ ≤ 1/10000 by linarith only [fee,sc.gl]) mp.le
      |>.trans_eq (by ring)
  have late : signedMass (finalPart s) ≤ (p:ℝ) + m/10000 := by
    refine sum.trans (max_le (le_add_of_nonneg_right (by positivity)) ?_)
    linarith only [cost,mul_le_mul_of_nonneg_right tiny dp.le,sc.pal,Nat.cast_nonneg (α := ℝ) p]
  constructor
  · intro eq
    subst a
    have tot := old.total
    change (∑ c, |early s c|) ≤ 2.9*m + (κ+4*δ)*m at tot
    unfold Trade.mass halfSum
    linarith only [tot,late,short,lower,cost,mp]
  · intro eq
    subst a
    have tot := old.total
    change (∑ c, |early s c|) ≤ (r:ℝ) + (κ+4*δ)*m at tot
    have colors : (r:ℝ)+p = d+2 := by exact_mod_cast pal
    unfold Trade.mass halfSum
    linarith only [tot,late,cost,colors,large,mp]
  · rintro (c | c)
    · change |early s c| ≤ _
      linarith only [one,old.individual c]
    · change |(finalPart s c:ℝ)| ≤ _
      linarith only [one,point c,Nat.le_ceil (m/(d:ℝ))]

theorem menu_changed (sc : Attach.Scale p d θ₂ γ η)
    (short : (p:ℝ) < t*d/4) (lower : 8*t*d ≤ m)
    (h : bounds s d m (10^8)) (low : mass s < 3*θ₂*p) :
    Menu s a d m := by
  refine ⟨fun _ => ?_,fun _ => h.upper,?_⟩
  · have pn := Nat.cast_nonneg (α := ℝ) p
    linarith only [low,lower,short,mul_le_mul_of_nonneg_right sc.small pn,pn]
  · rintro (c | c)
    · exact h.early c
    · exact h.late c

variable {V E I : Type} [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {P : Parts I V} {O : Finset V} {small : I → Prop}
    {M N : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)}
    (adj : Adjusted P O small d θ₂ t M N)
    (sc : Attach.Scale p d θ₂ γ η) (pal : r+p = d+2)
    (fee : κ+4*δ ≤ γ/10000) (tiny : b ≤ γ/10000) (short : (p:ℝ) < t*d/4)
    (i : I) (pair : P.opposite i ≠ i)

local notation "m₀" => Walk.width (P.part i) (P.part (P.opposite i))
local notation "s₀" => M.offset (P.part i) (P.part (P.opposite i)) (difference P i)
local notation "s₁" => N.offset (P.part i) (P.part (P.opposite i)) (difference P i)

include adj sc pal fee tiny short pair

theorem Adjusted.menu_of_sum (lower : 8*t*d ≤ m₀)
    (old : Placement.OffsetBounds (early s₀) a d m₀ b (10^8) κ δ)
    (point : ∀ j, |(finalPart s₀ j:ℝ)| ≤ 3+m₀/d)
    (sum : signedMass (finalPart s₀) ≤ max (p:ℝ) ((κ+4*δ)*m₀+6*b*d)) :
    Menu s₁ a d m₀ := by
  rcases (adj.paired i pair).1 with same | ⟨h,low⟩
  · rw [same]
    exact menu_initial sc pal fee tiny short lower old point sum
  · exact menu_changed sc short lower h low

theorem Adjusted.menu (lower : 8*t*d ≤ m₀)
    (old : Placement.OffsetBounds (early s₀) a d m₀ b (10^8) κ δ)
    (late : LateCount (finalPart s₀)) :
    Menu s₁ a d m₀ := by
  refine adj.menu_of_sum sc pal fee tiny short i pair lower old ?_
    (late.sum.trans (le_max_left _ _))
  intro j
  have mn : 0 ≤ m₀ := le_max_of_le_left (Nat.cast_nonneg _)
  have le : |(finalPart s₀ j:ℝ)| ≤ 3 := by exact_mod_cast late.point j
  exact le.trans (le_add_of_nonneg_right (div_nonneg mn (Nat.cast_nonneg _)))

end
end MultiTotal.FixedTrade
