import MultiContacts.Boundary
import MultiContacts.ExteriorLabels
import MultiContacts.Choice

/-! The boundary and exterior estimates hold for the same
family after any deletion disjoint from the exterior. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical Division
open scoped Classical
noncomputable section

variable {V E I J K : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N p k j : ℕ} {θ θ₁ z : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} [Fintype J] {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

local notation "M" => expanded C G Q
local notation "v" => orig C G N d
local notation "D" => reserved C G Q

variable {r late : ℕ} {t : ℝ} {Y Y₂ : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E)}

local notation "L" => Residual.left C G Q Y₂

variable [DecidableRel G.underlying.Adj]

variable {small : I → Prop} {W : K → Finset ↥(vertices C G N d)} {i : K → I}
    (fam : Family G P (orig C G N d) t small d θ₁ W i)
    (h : Entry.Reserved R.frame O k N j z) (labels : ShoreLabels R (θ₁*(20*z)))
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (loss : ∀ x, (((expanded C G Q).star (reserved C G Q O ∩
      (univ.biUnion Y ∪ univ.biUnion Y₂)) x).card:ℝ) ≤ 2*(d:ℝ)^((7:ℝ)/8))
    (dp : 0 < d) (size : (late:ℝ) ≤ 2*(20*z)*d)
    (A : Finset (Edge (activeGraph C G Q) (vertices C G N d) E))
    (keep : ∀ x, P.exterior x → (expanded C G Q).star (Residual.left C G Q Y₂)
      (orig C G N d x) ⊆ A)

include fam h labels pads loss dp size keep

set_option maxHeartbeats 420000 in
theorem family_boundary (test : θ₁*(20*z)/100 ≤ 2*t) (tp : 0 < t)
    (cost : 2*t+(a₁ p z+5) + 2*(d:ℝ)^((7:ℝ)/8) ≤ t*(20*z)*d/10) :
    ∀ l, t*late/8 ≤ ((M).boundary (W l) ∩ A).card := by
  intro l
  rw [fam.part]
  exact exposed R h labels pads (i l) (fam.picked l).2.1 test loss tp dp size cost A keep

set_option maxHeartbeats 420000 in
theorem family_exterior (zp : 0 < z) (tp : 0 < θ₁) (tl : θ₁ ≤ 1)
    (scale : 2*(a₁ p z+5) + 2 + 2*(d:ℝ)^((7:ℝ)/8) ≤ θ₁*(20*z)*d/40) :
    ∀ x, P.exterior x → ∀ l, θ₁*late/20 ≤ ((Odd.away M (W l) (v x) ∩ A).card:ℝ) := by
  intro x hx l
  rw [fam.part]
  exact exterior_of_labels R h labels pads A keep (i l) x hx ((fam.picked l).few x hx)
    (loss _) dp zp tp tl size scale

end
end MultiTotal.Contacts
