import MultiContacts.SignedScale
import MultiContacts.SignedGeometry
import MultiContacts.SignedTotal

/-! Payment of the signed branch test for either order of the
original parts. The disjoint classes are the final early colors
on the expanded graph. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical MultiTotal.Group Walk
open scoped Classical
noncomputable section

variable {V E F I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    {μ d N : ℕ} {θ : ℝ} {C : Grouping P J}

local notation "L" => Physical.A C G N d
local notation "R" => Physical.B C G N d

abbrev PartSmall [DecidableEq F] (C : Grouping P J) (G : Graph V E) (N d : ℕ)
    (H : Graph ↥(vertices C G N d) F) (D : Finset F) :=
  ∀ {r p : ℕ} {Y : Fin r → Finset F},
    (∀ c, Y c ⊆ D) → (∀ c, H.Matching (Y c)) →
    (Pairwise fun i j => Disjoint (Y i) (Y j)) → r+p = d+2 →
    ∀ {κ δ b η γ θ₁ : ℝ} {small : I → Prop},
    (∀ a, (Physical.B C G N d a).Nonempty →
      |∑ c, discrepancy H (Y c) (Physical.A C G N d a) (Physical.B C G N d a)| ≤
        5*b*d + (κ+4*δ)*width (Physical.A C G N d a) (Physical.B C G N d a)) →
    4*η ≤ b → κ+4*δ ≤ γ/10000 → b ≤ γ/10000 → 0 < γ → γ*d ≤ p →
    G.SmallBounds P small d θ₁ η → (∀ i, (P.part i).Nonempty) → 0 < d →
    ∀ i, small i → P.opposite i ≠ i →
      let s := ((P.part i).card:ℤ)-(P.part (P.opposite i)).card
      (s.natAbs:ℝ) ≤ 2*η*d ∧ 100 * |signedLate p
        (incidences H (D \ univ.biUnion Y) ((P.part i).map (orig C G N d)))
        (incidences H (D \ univ.biUnion Y) ((P.part (P.opposite i)).map (orig C G N d))) s| ≤ p

theorem paired_of_sign [DecidableEq F] {H : Graph ↥(vertices C G N d) F} {D : Finset F}
    (regular : ∀ x, G.deg x = d) (paid : Small H D (L) (R) d) :
    PartSmall C G N d H D := by
  intro r p Y sub hm sep pal κ δ b η γ θ₁ small balance mass cost tiny gp low geo nonempty dp
  exact signed_oriented C regular geo nonempty dp (incidences H (D \ univ.biUnion Y))
    (fun a hr gap wide => paid sub hm sep pal a hr (balance a hr) gap mass wide cost tiny gp low)

variable [DecidableEq V] [DecidableEq E] (B : Packing C G μ d θ)
    (Q : G.PadGraphs C.pads N d) [DecidableEq (G.padHost C.pads Q).EdgeType]
    (reg : ∀ x, (G.padHost C.pads Q).deg x = d)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (regular : ∀ x, G.deg x = d)

include B reg pads regular

theorem signed_small :
    Small (expanded C G Q) (reserved C G Q univ) (L) (R) d :=
  signed_small_of_total (signed_total B Q reg pads regular)

theorem paired_signed :
    PartSmall C G N d (expanded C G Q) (reserved C G Q univ) :=
  paired_of_sign regular (signed_small B Q reg pads regular)

end
end MultiTotal.Contacts
