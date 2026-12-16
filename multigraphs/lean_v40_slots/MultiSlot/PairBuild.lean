import MultiSlot.Setting
import MultiSlot.Orient
import MultiSlot.PairedGeometry
import MultiSlot.PairedTotal
import MultiSlot.PairedTrade

/-! The two orientations of each tight or small bipartite core use
the same slots. The exterior exclusions are made on both sides. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection Owners Slots Stage TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J p r : ℕ} {α q : ℕ → ℝ} {β γ z a ν : ℝ} (X : G.Extraction D n N J α z a β γ)
    (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first
local notation "η" => 3*Selection.rate N n
local notation "C" => Fin r ⊕ Fin p

variable {A : (G.spanning (G.keptEdges (X.later.hostParts (X.later.tests c)
    X.bound X.positive X.first))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (X.later.tests c)).exterior G D) → Fin r ⊕ Fin p}

variable (concl : X.Conclusions c (weightThreshold z)) (reg : ∀ x, G.deg x = D)
    (sc : Slots.Scale D p a z c.lam c.ρ ν c.θ (3*Selection.rate N n))
    (late : X.LateColors c p r ν q A f)

include concl reg sc late

set_option maxHeartbeats 3300000 in
theorem paired_plan (pal : r+p = D+2) :
    ∃ B U : (↥X.A ⊕ X.later.idx) → (C) → ℕ, ∀ i, X.targetPart c i → (P).opposite i ≠ i →
      planAt (P) A (X.excludeSlots c A f) i D charge (B i) (B ((P).opposite i))
        (U i) (U ((P).opposite i)) := by
  apply consistent (P) A (X.targetPart c) (X.excludeSlots c A f) (X.target_opposite c)
  intro i hi pair
  have card : Fintype.card (C) = D+2 := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pal]
  have first := X.slot_size c concl reg sc i hi
  have second := X.slot_size c concl reg sc _ (X.target_opposite c i hi)
  have size : Walk.width ((P).part i) ((P).part ((P).opposite i)) ≤ 1.01*D :=
    max_le first.2 second.2
  obtain ⟨cap,high⟩ := trade_numeric X.positive size (late.paired i pair).1
  refine Slots.paired _ _ _ card sc.big charge_large (by unfold Selection.rate; positivity)
    sc.tiny first second (X.paired_difference c concl reg i hi pair)
    (Slots.signed_total G (P) A reg card i) cap high
    (X.excluded_size c concl reg sc i) (X.excluded_size c concl reg sc _) ?_
  intro removed
  rw [half_mass]
  apply sc.plenty.trans
  rcases removed with left|right
  · obtain ⟨sm,vis⟩ := X.excluded_visible c i left
    exact (late.paired i pair).2 sm vis
  · obtain ⟨sm,vis⟩ := X.excluded_visible c _ right
    have old := (X.small_bounds c concl reg).paired _ sm
    have see := vis.opposite
    rw [(P).inv] at old see
    exact (late.paired i pair).2 old see

end
end MultiTotal.Graph.Extraction
