import MultiContacts.Exterior
import MultiContacts.Labels

/-! An additional restriction of the late edges preserves the
exterior estimate if every surviving star at an exterior vertex
is kept. Only the star of the vertex under consideration is used. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical Division
open scoped Classical
noncomputable section

private theorem kept_away {V E : Type} [Fintype E] [DecidableEq E] (G : Graph V E)
    {D A : Finset E} {x : V} (S : Finset V) (keep : G.star D x ⊆ A) :
    Odd.away G S x ∩ D ⊆ Odd.away G S x ∩ A := by
  intro e he
  obtain ⟨hit,mem⟩ := mem_inter.mp he
  exact mem_inter.mpr ⟨hit,keep (G.mem_star.mpr ⟨mem,(G.mem_star.mp hit).2⟩)⟩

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
theorem exterior_of_labels (h : Entry.Reserved R.frame O k N j z)
    (labels : ShoreLabels R (θ₁*(20*z)))
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (A : Finset (M).EdgeType)
    (keep : ∀ x, P.exterior x → (M).star (Residual.left C G Q Y₂) (v x) ⊆ A)
    (i : I) (x : V) (hx : P.exterior x)
    (few : G.edgeTo (P.part i ∪ P.part (P.opposite i)) x ≤ (1-θ₁/2)*d)
    (loss : (((M).star (D ∩ (univ.biUnion Y ∪ univ.biUnion Y₂)) (v x)).card:ℝ) ≤
      2*(d:ℝ)^((7:ℝ)/8))
    (dp : 0 < d) (zp : 0 < z) (tp : 0 < θ₁) (tl : θ₁ ≤ 1) (size : (late:ℝ) ≤ 2*(20*z)*d)
    (scale : 2*(a₁ p z+5) + 2 + 2*(d:ℝ)^((7:ℝ)/8) ≤ θ₁*(20*z)*d/40) :
    θ₁*late/20 ≤ ((Odd.away M ((P.part i ∪ P.part (P.opposite i)).map v) (v x) ∩ A).card:ℝ) := by
  have enough := exterior R h pads i x hx (fun t => toward_le C G Q x hx O (P.part t) pads)
    (toward_split R h labels pads x hx) few loss dp zp tp tl size scale
  exact enough.trans (Nat.cast_le.mpr (card_le_card (kept_away M _ (keep x hx))))

end
end MultiTotal.Contacts
