import MultiContacts.ExteriorCount
import MultiResidual.TraceLive

/-! At an exterior vertex the live reserve loses at most the legal
number of early incidences. Subtracting the reserved contacts with
both parts of the core leaves enough edges avoiding the core. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical Division
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N p k j r late : ℕ} {θ z θ₁ : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} [Fintype J] {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}
    {Y Y₂ : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E)}

local notation "M" => expanded C G Q
local notation "v" => orig C G N d
local notation "D" => reserved C G Q O

set_option maxHeartbeats 1800000 in
theorem exterior (h : Entry.Reserved R.frame O k N j z)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (i : I) (x : V) (hx : P.exterior x)
    (raw : ∀ t : I, ((((M).star D (v x)).filter fun e =>
      (M).other (v x) e ∈ (P.part t).map v).card:ℝ) ≤ G.edgeTo (P.part t) x)
    (split : ∀ t : I, θ₁*(20*z)*d/100 ≤ G.edgeTo (P.part t ∪ P.part (P.opposite t)) x →
      |((((M).star D (v x)).filter fun e => (M).other (v x) e ∈ (P.part t).map v).card:ℝ) -
        (k:ℝ)/d*G.edgeTo (P.part t) x| ≤ a₁ p z+5)
    (few : G.edgeTo (P.part i ∪ P.part (P.opposite i)) x ≤ (1-θ₁/2)*d)
    (loss : (((M).star (D ∩ (univ.biUnion Y ∪ univ.biUnion Y₂)) (v x)).card:ℝ) ≤
      2*(d:ℝ)^((7:ℝ)/8))
    (dp : 0 < d) (zp : 0 < z) (tp : 0 < θ₁) (tl : θ₁ ≤ 1) (size : (late:ℝ) ≤ 2*(20*z)*d)
    (scale : 2*(a₁ p z+5) + 2 + 2*(d:ℝ)^((7:ℝ)/8) ≤ θ₁*(20*z)*d/40) :
    θ₁*late/20 ≤ ((Odd.away M ((P.part i ∪ P.part (P.opposite i)).map v) (v x) ∩
      Residual.left C G Q Y₂).card:ℝ) := by
  have vis := exterior_live C G N d x hx
  have full : k ≤ ((M).star D (v x)).card + 1 := by
    rcases Rows.regular R h pads (v x) vis with eq | eq <;> omega
  have low : (k:ℝ)-1 ≤ ((M).star D (v x)).card :=
    sub_le_iff_le_add.mpr (by exact_mod_cast full)
  have trace := Residual.trace_live B Q reg O pads (v x) vis loss
  rw [← Rows.star_live B Q reg O pads (v x) vis] at trace
  have an : 0 ≤ a₁ p z+5 := by linarith only [Plan.cost_pos p zp]
  have core := exterior_core P G i x (entering M D v x) an (entering_union M D v x) raw split
  have out : x ∉ P.part i ∪ P.part (P.opposite i) :=
    fun hit => (mem_union.mp hit).elim (hx i) (hx _)
  have count := away_cover M D v x (Residual.left C G Q Y₂) _ out
  have near : |(k:ℝ) - 5*z*d| ≤ 1 := h.near
  exact exterior_number an (Nat.cast_pos.mpr dp) (Nat.cast_nonneg k) (by positivity)
    tp tl (by linarith only [(abs_le.mp near).1]) size scale few core
    (low.trans (trace.trans (add_le_add count le_rfl)))

end
end MultiTotal.Contacts
