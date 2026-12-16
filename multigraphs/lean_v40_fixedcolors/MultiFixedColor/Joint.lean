import MultiFixedColor.Setting
import MultiFixedColor.Orient

/-! Coupled choices for both orientations of a tested pair.
The bound by four fifths of the degree is used only here. -/

namespace MultiTotal.FixedColor

theorem point_bound {r p : ℕ} {s : Fin r ⊕ Fin p → ℤ}
    {d : ℕ} {m : ℝ} {a : Bool} (dp : 0 < d) (width : m ≤ 1.06*d)
    (h : FixedTrade.Menu s a d m) :
    (∀ c, (s c).natAbs ≤ 2*(40*(10^8+10))) := by
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr dp
  have step : ⌈m/d⌉₊ ≤ 2 := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ pos,Nat.cast_ofNat]
    linarith only [width,pos]
  intro c
  have point : |(s c:ℝ)| ≤ 40*((10:ℝ)^8+10)*⌈m/d⌉₊ := h.point c
  have le : ((s c).natAbs:ℝ) ≤ 2*(40*((10:ℝ)^8+10)) := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,mul_comm 2]
      exact point.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast step) (by positivity))
  exact_mod_cast le

end MultiTotal.FixedColor

namespace MultiTotal.Graph.Extraction

open Finset Selection Stage TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {d n N J μ j r p k : ℕ} {α q : ℕ → ℝ} {β γ w a b η z θ₁ θ₂ κ δ ν t ε : ℝ}
    (X : G.Extraction d n N J α w a β γ) (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first
local notation "C" => Fin r ⊕ Fin p

open Owners Slots

local notation "η₀" => 3*Selection.rate N n

variable {A : (G.spanning (G.keptEdges (X.later.hostParts (X.later.tests c)
    X.bound X.positive X.first))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (X.later.tests c)).exterior G d) → Fin r ⊕ Fin p}

variable (concl : X.FixedConclusions c t ε) (reg : ∀ x, G.deg x = d)
    (sc : FixedColor.RowScale d p a w t c.lam c.ρ ν c.θ θ₂ (3*Selection.rate N n))
    (late : X.FixedColors c p r t θ₂ ν q A f)

include concl reg sc late

set_option maxHeartbeats 3300000 in
theorem fixed_paired_plan (pal : r+p = d+2) :
    ∃ B U : (↥X.A ⊕ X.later.idx) → (C) → ℕ, ∀ i, X.targetPart c i → (P).opposite i ≠ i →
      FixedColor.planAt (P) A (X.fixedExcluded c t A f) i d charge t (B i) (B ((P).opposite i))
        (U i) (U ((P).opposite i)) := by
  apply FixedColor.consistent (P) A (X.targetPart c) (X.fixedExcluded c t A f) (X.target_opposite c)
  intro i hi pair
  have card : Fintype.card (C) = d+2 := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pal]
  have first := X.fixed_slot_size c concl i hi
  have second := X.fixed_slot_size c concl _ (X.target_opposite c i hi)
  have size : Walk.width ((P).part i) ((P).part ((P).opposite i)) ≤ 1.06*d :=
    max_le first.2 second.2
  have menu := (late.paired i pair).1
  have cap := FixedColor.point_bound X.positive size menu
  refine FixedColor.paired _ _ _ card sc.big (g := charge) (by decide)
    sc.limits.tp sc.limits.tl sc.long (sc.en.trans sc.paid) sc.tiny first second
    ((X.fixed_diff c concl i pair).trans (mul_le_mul_of_nonneg_right sc.paid (by positivity)))
    (Slots.signed_total G (P) A reg card i) cap ?_ ?_
    (X.fixed_excluded_size c concl reg sc i) (X.fixed_excluded_size c concl reg sc _) ?_
  · rw [half_mass]
    rw [show (0.8:ℝ) = 0.80 by norm_num]
    exact menu.small (fun h => X.trade_grouped c (T) concl.2.1 i
      ((groupedFlag_iff _ _).mp h)) (fun _ => size)
  · rw [half_mass]
    by_cases h : i ∉ (X.grouping (T)).K
    · exact .inl (menu.grouped ((groupedFlag_iff _ _).mpr h)).le
    right
    refine ⟨?_,menu.ungrouped (Bool.eq_false_iff.mpr (fun e => h ((groupedFlag_iff _ _).mp e)))⟩
    rcases i with s | i
    · exact (pair rfl).elim
    · exact X.fixed_ungrouped c concl i (not_not.mp h)
  · intro removed
    rw [half_mass]
    apply sc.plenty.trans
    rcases removed with left|right
    · obtain ⟨sm,vis⟩ := X.fixed_excluded_visible c i left
      exact (late.paired i pair).2 sm vis
    · obtain ⟨sm,vis⟩ := X.fixed_excluded_visible c _ right
      have old := (X.fixed_small_bounds c concl.2.1 le_rfl reg).paired _ sm
      have see := vis.opposite
      rw [(P).inv] at old see
      exact (late.paired i pair).2 old see

end
end MultiTotal.Graph.Extraction
