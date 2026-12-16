import MultiFixedTrade.CoverageDensity
import MultiInc.Absorbed
import MultiTests.Geometry
import MultiRows.Shapes

/-! Common data for balancing, the estimates on a chosen part,
and the trade at an exterior vertex of a dominated pair. -/

namespace MultiTotal.FixedTrade

open Finset Graph TotalColoring.Host
open scoped Classical

variable {V E I J : Type} [Fintype V] [Fintype E] {P : Parts I V}

structure Geometry (C : Grouping P J) (G : Graph V E) [DecidableRel G.underlying.Adj]
    (small : I → Prop) (Z : Finset V) (H : Finset (Finset V))
    (d p μ : ℕ) (θ η b w : ℝ) : Prop where
  geo : G.SmallBounds P small d θ η
  nonempty : ∀ i, (P.part i).Nonempty
  out : ∀ x, P.exterior x ↔ x ∈ Z
  contacts : First.Contacts G.underlying d w Z H
  two : ∀ S ∈ H, S.card ≤ 2*d
  density : ∀ i, i ∉ C.K ∨ P.opposite i ≠ i → Stage.density G P d i ≤ η
  few : ∀ i, small i → ∃ U : Finset V, (U.card:ℝ) ≤ b*d ∧
    ∀ x ∈ P.part i, x ∉ U → ((G.star (G.keptEdges P) x).card:ℝ) ≤ b*d
  lower : ∀ i, 8*fixedScale μ*d ≤ Walk.width (P.part i) (P.part (P.opposite i))
  grouped : ∀ i ∉ C.K, Walk.width (P.part i) (P.part (P.opposite i)) ≤ 0.53*d
  target : ∀ i, P.part i ∈ H → Walk.width (P.part i) (P.part (P.opposite i)) ≤ 1.06*d
  late : ∀ i ∉ C.K, (p:ℝ) < ((P.part i).card:ℝ)/20
  order : ∀ i ∈ C.K, P.opposite i = i → d+2 < 2*(P.part i).card

end MultiTotal.FixedTrade

namespace MultiTotal.Graph.Extraction

open Finset Selection
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {d n N m : ℕ} {α : ℕ → ℝ} {β γ w a b η : ℝ} (X : G.Extraction d n N m α w a β γ)
    (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first

theorem trade_few (reg : ∀ x, G.deg x = d) (np : 3 ≤ N)
    (scale : 3*rate N n ≤ η) (pay : 4*η ≤ b)
    (i : ↥X.A ⊕ X.later.idx) (hi : X.smallPart c i) :
    ∃ U : Finset V, (U.card:ℝ) ≤ b*d ∧
      ∀ x ∈ (P).part i, x ∉ U → ((G.star (G.keptEdges (P)) x).card:ℝ) ≤ b*d := by
  obtain ⟨U,sz,rest⟩ := X.few_absorbed c reg np i hi
  have bound : 3*rate N n ≤ b := by
    have nonneg : 0 ≤ rate N n := by unfold rate; positivity
    linarith only [nonneg,scale,pay]
  have use := mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α := ℝ) d)
  exact ⟨U,sz.trans use,fun x hx out => (rest x hx out).trans use⟩

end MultiTotal.Graph.Extraction
