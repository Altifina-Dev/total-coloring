import MultiFixedTrade.GeometryBase
import MultiFixedTrade.GeometryWidth
import MultiContacts.Small
import MultiPlacement.ParityUpper
import MultiPlacement.ChecksTargets

/-! Geometry for the original parts and target family of the extraction.
The chosen enumeration of the later parts does not affect the estimates. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {d n N m μ p : ℕ} {α : ℕ → ℝ} {β γ w a b η ξ : ℝ} (X : G.Extraction d n N m α w a β γ)
    (c : Cutoffs N n)

@[instance_reducible] private def tradeIndex : Fintype X.later.idx := inferInstance

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "C" => X.grouping (T)

variable (concl : X.FixedConclusions c (fixedScale μ) ξ) (reg : ∀ x, G.deg x = d)
    (np : 3 ≤ N) (large : 50 ≤ d) (scale : 3*rate N n ≤ η)
    (pay : 4*η ≤ b) (contact : 3*rate N n ≤ 100*w)
    (short : (p:ℝ) < fixedScale μ*d/4)

include concl reg np large scale pay contact short

set_option maxHeartbeats 650000 in
theorem trade_geometry :
    FixedTrade.Geometry (C) G (X.smallPart c) ((Z).exterior G d) ((Z).targets G d X.A)
      d p μ c.θ η b w := by
  have first := concl.1
  have parts := concl.2.1
  exact ⟨X.fixed_small_bounds c parts scale reg, Rows.part_nonempty X (T),
    X.group_exterior (T), Tests.contacts X (T) contact,
    X.fixed_target_two c (T) first.1 parts, X.coverage_density (T) scale,
    X.trade_few c reg np scale pay, X.trade_lower c (T) first parts,
    X.trade_grouped c (T) parts, X.trade_target c first parts,
    X.parity_late (T) parts short, X.parity_order (T) first parts large⟩

set_option maxHeartbeats 650000 in
theorem trade_geometry_for (ft : Fintype X.later.idx) :
    FixedTrade.Geometry (C) G (X.smallPart c) ((Z).exterior G d)
      (@Absorption.targets V E X.later.idx ft _ (Z) G _ d X.A)
      d p μ c.θ η b w := by
  have eq : ft = tradeIndex X := Subsingleton.elim _ _
  subst ft
  exact X.trade_geometry c concl reg np large scale pay contact short

end
end MultiTotal.Graph.Extraction
