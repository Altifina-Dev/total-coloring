import MultiContacts.DiscardStar
import MultiContacts.Signed

/-! No boundary name of a paired part is removed when
discarding the padding of the selected ordinary parts. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J K : Type} {P : Parts I V} [Fintype V] [Fintype E]
    (C : Grouping P J) (G : Graph V E) {N d r : ℕ} (Q : G.PadGraphs C.pads N d)

local notation "T" => vertices C G N d
local notation "M" => expanded C G Q
local notation "v" => orig C G N d
local notation "O" => reserved C G Q (base C G Q)

variable (W : K → Finset ↥(vertices C G N d))
    [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (Y₂ : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E))

local notation "D" => discard C G Q W Y₂

local notation "L" => Residual.left C G Q Y₂

open MultiTotal.Group Walk

theorem discard_count (i : I) (pair : P.opposite i ≠ i) :
    incidences M D ((P.part i).map v) = incidences M L ((P.part i).map v) := by
  rw [incidences,incidences,sum_map,sum_map]
  exact sum_congr rfl fun x hx => congrArg Finset.card (discard_paired C G Q W Y₂ i pair x hx)

abbrev Balance {V I U F : Type} (P : Parts I V)
    (H : Graph U F) (D₀ : Finset F) (v₀ : V ↪ U) (small : I → Prop) (p d : ℕ) (η : ℝ) :=
  ∀ i, small i → P.opposite i ≠ i →
    let s := ((P.part i).card:ℤ)-(P.part (P.opposite i)).card
    (s.natAbs:ℝ) ≤ 2*η*d ∧ 100 * |signedLate p
      (incidences H D₀ ((P.part i).map v₀))
      (incidences H D₀ ((P.part (P.opposite i)).map v₀)) s| ≤ p

variable {p μ : ℕ} {η θ θ₁ κ δ b γ : ℝ} {small : I → Prop}

theorem discard_balance (bal : Balance P M L v small p d η) : Balance P M D v small p d η := by
  intro i sm pair
  have pair' : P.opposite (P.opposite i) ≠ P.opposite i := by
    rw [P.inv]
    exact Ne.symm pair
  rw [discard_count C G Q W Y₂ i pair,discard_count C G Q W Y₂ _ pair']
  exact bal i sm pair

variable [DecidableEq V]

set_option maxHeartbeats 440000 in
theorem paired_balance (B : Packing C G μ d θ)
    (reg : ∀ x, (G.padHost C.pads Q).deg x = d)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (regular : ∀ x, G.deg x = d)
    (sub : ∀ c, Y₂ c ⊆ reserved C G Q univ) (hm : ∀ c, (M).Matching (Y₂ c))
    (sep : Pairwise fun i j => Disjoint (Y₂ i) (Y₂ j)) (pal : r+p = d+2)
    (bal : ∀ a, (Physical.B C G N d a).Nonempty →
      |∑ c, discrepancy M (Y₂ c) (Physical.A C G N d a) (Physical.B C G N d a)| ≤
        5*b*d + (κ+4*δ)*width (Physical.A C G N d a) (Physical.B C G N d a))
    (mass : 4*η ≤ b) (cost : κ+4*δ ≤ γ/10000) (tiny : b ≤ γ/10000)
    (gp : 0 < γ) (low : γ*d ≤ p) (geo : G.SmallBounds P small d θ₁ η)
    (nonempty : ∀ i, (P.part i).Nonempty) (dp : 0 < d) :
    Balance P M D v small p d η :=
  discard_balance C G Q W Y₂ (paired_signed B Q reg pads regular sub hm sep pal bal
    mass cost tiny gp low geo nonempty dp)

end
end MultiTotal.Contacts
