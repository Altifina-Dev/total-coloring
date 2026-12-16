import MultiFixedColor.Bounds
import MultiFixedColor.Colors
import MultiType.Budget

/-! The two alternatives for the mass of a paired core also
govern the choice for an ordinary core. The first alternative
uses the estimate on grouped parts. In the other alternative
the larger shore has more than half the degree in vertices. -/

namespace MultiTotal.FixedColor

open Finset Slots

theorem area_menu {p r d N : ℕ} {s : Fin r ⊕ Fin p → ℤ} {m : ℝ} {a : Bool}
    (dp : 0 < d) (width : m ≤ ((N:ℝ)+2)*d) (h : FixedTrade.Menu s a d m)
    (wide : a = false → 0.52*d ≤ m) :
    (∀ c, (s c).natAbs ≤ Typed.cap N) ∧
      (half s ≤ 1.5*m ∨ (0.52*d ≤ m ∧ half s ≤ 0.55*d + 0.01*m)) := by
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr dp
  have step : ⌈m/d⌉₊ ≤ N+2 := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ pos,Nat.cast_add,Nat.cast_ofNat]
    exact width
  constructor
  · intro c
    have le : ((s c).natAbs:ℝ) ≤ 40*((10:ℝ)^8+10)*((N:ℝ)+2) := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
      exact (h.point c).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast step) (by positivity))
    unfold Typed.cap charge
    exact_mod_cast le
  · rw [half_mass]
    cases a
    · exact .inr ⟨wide rfl,h.ungrouped rfl⟩
    · exact .inl (h.grouped rfl).le

end MultiTotal.FixedColor

namespace MultiTotal.Graph.Extraction

open Finset Selection
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J p r : ℕ} {α q : ℕ → ℝ} {β γ z a ν t ε θ₂ : ℝ}
    (X : G.Extraction D n N J α z a β γ) (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first

variable (concl : X.FixedConclusions c t ε)

include concl

theorem area_wide (i : X.later.idx) (hi : groupedFlag (X.grouping (T)) (.inr i) = false) :
    0.52*D ≤ Walk.width ((P).part (.inr i)) ((P).part ((P).opposite (.inr i))) := by
  apply X.fixed_ungrouped c concl i
  by_contra ng
  have := (groupedFlag_iff (X.grouping (T)) (.inr i)).mpr ng
  exact Bool.false_ne_true (hi.symm.trans this)

theorem area_ordinary
    {A : (G.spanning (G.keptEdges (P))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (T)).exterior G D) → Fin r ⊕ Fin p}
    (late : X.FixedColors c p r t θ₂ ν q A f) (i : X.later.idx)
    (fixed : (P).opposite (.inr i) = .inr i) :
    ((Ordinary.columns ((P).part (.inr i)).card (A.coverage ((P).part (.inr i)))).card:ℝ) ≤
      1.5*((P).part (.inr i)).card ∨ 0.52*D ≤ (((P).part (.inr i)).card:ℝ) := by
  by_cases grouped : Sum.inr i ∈ (X.grouping (T)).K
  · have wide := X.fixed_ungrouped c concl i grouped
    rw [fixed,Walk.width,max_self] at wide
    exact .inr wide
  exact .inl (late.grouped (.inr i) fixed grouped)

end
end MultiTotal.Graph.Extraction
