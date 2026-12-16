import MultiGrouped.Extract
import MultiSlot.PairedGeometry
import MultiStep.Pair

/-! The two shores use the same test. Their maximum inherits the
lower bound from either shore. The grouped upper bound is taken
after absorption. The target bound uses the two conclusions for
tested parts and is independent of grouping. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {d n N m : ℕ} {α : ℕ → ℝ} {β γ w a t : ℝ} (X : G.Extraction d n N m α w a β γ)
    (c : Cutoffs N n) (L : X.later.Tests)
    (first : X.FixedFirst c t) (parts : X.later.FixedPartBounds c L a t)

local notation "P" => X.later.hostParts L X.bound X.positive X.first
local notation "Z" => X.later.absorb L

include first parts in
theorem trade_lower (i : ↥X.A ⊕ X.later.idx) :
    8*t*d ≤ Walk.width ((P).part i) ((P).part ((P).opposite i)) := by
  apply le_max_of_le_left
  rcases i with s | i
  · exact (first.2 s.val s.property).1
  · exact (parts i).1

include parts in
theorem trade_grouped (i : ↥X.A ⊕ X.later.idx) (hi : i ∉ (X.grouping L).K) :
    Walk.width ((P).part i) ((P).part ((P).opposite i)) ≤ 0.53*d := by
  rcases i with s | i
  · exact (hi (X.group_first L s)).elim
  have grouped : X.later.Grouped i.val.1 :=
    by_contra fun ng => hi ((X.group_later L i).mpr ng)
  have high := ((parts i).2.2.1 grouped).2
  rw [show (53:ℝ)/100 = 0.53 by norm_num] at high
  exact high

include first parts in
theorem trade_target_size (S : Finset V) (hs : S ∈ (Z).targets G d X.A) :
    (S.card:ℝ) ≤ 1.06*d := by
  have dn := Nat.cast_nonneg (α := ℝ) d
  have near (S : Finset V) (size : |(S.card:ℝ)-d| ≤ 2*c.ρ*d) :
      (S.card:ℝ) ≤ 1.06*d := by
    linarith only [(abs_le.mp size).2,mul_le_mul_of_nonneg_right c.width dn,dn]
  rcases (Z).mem_targets.mp hs with old | ⟨i,test,rfl⟩
  · exact near S (first.1 S old).1
  obtain ⟨_,_,_,_,_,_,tight,small,_⟩ := parts i
  by_cases high : (Z).tight i
  · exact near _ (tight test high).1
  have rho : 0 ≤ c.ρ :=
    (show 0 ≤ 4*rate N n by unfold rate; positivity).trans (c.scale.trans c.spread)
  linarith only [(small test high).1,mul_nonneg rho dn,dn]

local notation "T" => X.later.tests c
local notation "H" => X.later.hostParts (T) X.bound X.positive X.first

include first in
theorem trade_target (chosen : X.later.FixedPartBounds c (T) a t)
    (i : ↥X.A ⊕ X.later.idx) (hi : (H).part i ∈ (X.later.absorb (T)).targets G d X.A) :
    Walk.width ((H).part i) ((H).part ((H).opposite i)) ≤ 1.06*d :=
  max_le (X.trade_target_size c (T) first chosen _ hi)
    (X.trade_target_size c (T) first chosen _ (X.target_opposite c i hi))

end
end MultiTotal.Graph.Extraction
