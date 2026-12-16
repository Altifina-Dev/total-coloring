import MultiContacts.SignedBasic

/-! The estimates depend only on an equality for the full loads.
The same graph and matchings can be used with any family of shores
satisfying this equality. -/

namespace MultiTotal.Contacts

open Finset MultiTotal.Group Walk
open scoped Classical
noncomputable section

variable {V F I : Type} [DecidableEq F]

abbrev Full (H : Graph V F) (D : Finset F) (A B : I → Finset V) (d : ℕ) :=
  ∀ i, (B i).Nonempty →
    (incidences H D (A i):ℝ) - incidences H D (B i) =
      (d:ℝ)*(((A i).card:ℝ)-(B i).card)

abbrev Small (H : Graph V F) (D : Finset F) (A B : I → Finset V) (d : ℕ) :=
  ∀ {r p : ℕ} {Y : Fin r → Finset F},
    (∀ c, Y c ⊆ D) → (∀ c, H.Matching (Y c)) →
    (Pairwise fun i j => Disjoint (Y i) (Y j)) → r+p = d+2 →
    ∀ (i : I), (B i).Nonempty → ∀ {κ δ b η γ : ℝ},
      |∑ c, discrepancy H (Y c) (A i) (B i)| ≤ 5*b*d + (κ+4*δ)*width (A i) (B i) →
      |((A i).card:ℝ)-(B i).card| ≤ 2*η*d → 4*η ≤ b → width (A i) (B i) ≤ 1.06*d →
      κ+4*δ ≤ γ/10000 → b ≤ γ/10000 → 0 < γ → γ*d ≤ p →
      100 * |signedLate p (incidences H (D \ univ.biUnion Y) (A i))
        (incidences H (D \ univ.biUnion Y) (B i)) (((A i).card:ℤ)-(B i).card)| ≤ p

variable {H : Graph V F} {D : Finset F} {A B : I → Finset V} {d r p : ℕ} {κ δ b η : ℝ}
    (total : Full H D A B d)
    {Y : Fin r → Finset F} (sub : ∀ c, Y c ⊆ D) (matchings : ∀ c, H.Matching (Y c))
    (sep : Pairwise fun i j => Disjoint (Y i) (Y j)) (pal : r+p = d+2)
    (i : I) (hr : (B i).Nonempty)

include total

section

include sub matchings sep pal hr

theorem signed_left :
    (signedLate p (incidences H (D \ univ.biUnion Y) (A i))
        (incidences H (D \ univ.biUnion Y) (B i)) (((A i).card:ℤ)-(B i).card):ℝ) =
      -2*(((A i).card:ℝ)-(B i).card) - ∑ c, discrepancy H (Y c) (A i) (B i) :=
  signed_identity H sub matchings sep pal (A i) (B i) (total i hr)

theorem signed_bound
    (balance : |∑ c, discrepancy H (Y c) (A i) (B i)| ≤ 5*b*d + (κ+4*δ)*width (A i) (B i))
    (gap : |((A i).card:ℝ)-(B i).card| ≤ 2*η*d) (mass : 4*η ≤ b) :
    |(signedLate p (incidences H (D \ univ.biUnion Y) (A i))
        (incidences H (D \ univ.biUnion Y) (B i)) (((A i).card:ℤ)-(B i).card):ℝ)| ≤
      (κ+4*δ)*width (A i) (B i) + 6*b*d :=
  signed_estimate (signed_left total sub matchings sep pal i hr) balance gap mass

end

theorem signed_small_of_total : Small H D A B d := by
  intro r p Y sub matchings sep pal i hr κ δ b η γ balance gap mass wide cost tiny gp low
  exact signed_payment (signed_bound total sub matchings sep pal i hr balance gap mass)
    (le_max_of_le_left (Nat.cast_nonneg _)) wide cost tiny gp low

end
end MultiTotal.Contacts
