import MultiSurvive.Family

/-! The exterior and all selected parts under the host indexing. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableRel G.underlying.Adj] {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a ρ : ℝ}
    (X : G.Extraction D n N J α σ a β γ) (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first

theorem parts_nonempty (concl : X.Conclusions c ρ) : ∀ i, ((P).part i).Nonempty := by
  rintro (s | i)
  · have tight := (concl.1 s.val s.property).1
    have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr X.positive
    have pos : 0 < (s.val.card:ℝ) := by
      linarith only [dp,(abs_le.mp tight).1,mul_le_mul_of_nonneg_right c.width dp.le]
    exact card_pos.mp (Nat.cast_pos.mp pos)
  · have old : (X.later.part i).Nonempty :=
      card_pos.mp ((X.later.data i.val.1).positive i.val.2)
    exact old.mono ((Z).old_sub G D i)

theorem parts_exterior (x : V) :
    (P).exterior x ↔ x ∈ (Z).exterior G D :=
  (Z).hostParts_exterior X.bound X.positive X.first
    (X.later.host_away (T)) (X.later.host_exterior (T)) x

end MultiTotal.Graph.Extraction
