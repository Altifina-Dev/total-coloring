import TotalColoring.Prepared

/-! The two bounds on tight sets needed by the late painting. The
contact cap on an enlarged part is imposed on the final exterior. -/

namespace TotalColoring.Prepared

open Finset Extraction
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d K J : ℕ} {μ w L ρ ε : ℝ} {σ α : ℕ → ℝ} {A P : Finset (Finset V)}
    {parts : Finset V → Finset (Finset V)}
    (data : Prepared G d μ w L ρ ε σ α K J A P parts)

include data

theorem tight_size (hw : 100*w ≤ 1) (he : 3*ε ≤ 1/100) :
    ∀ U ∈ tightFamily G d μ ε A P parts, U.card ≤ 2*d := by
  intro U hu
  have dn := Nat.cast_nonneg (α := ℝ) d
  have bound : (U.card : ℝ) - d ≤ d := by
    rcases mem_union.mp hu with first | second
    · exact (abs_le.mp (data.data.pack.first.core U first).size).2.trans
        (mul_le_of_le_one_left dn hw)
    obtain ⟨_, _, _, _, _, _, _, _, tight⟩ := (mem_filter.mp second).2
    exact (abs_le.mp tight.size).2.trans (mul_le_of_le_one_left dn (by linarith only [he]))
  exact_mod_cast (show (U.card : ℝ) ≤ 2*d by linarith only [bound])

theorem tight_per :
    ∀ U ∈ tightFamily G d μ ε A P parts, ∀ x ∈ exteriorSet G d μ A P parts,
      degreeTo G U x ≤ (1-μ/4)*d := by
  intro U hu x hx
  have away := disjoint_left.mp (data.contacts.away U hu) hx
  rcases mem_union.mp hu with first | second
  · exact (data.data.pack.first.core U first).outside x away
  obtain ⟨_, _, _, _, _, _, _, _, tight⟩ := (mem_filter.mp second).2
  exact tight.outside x hx

end TotalColoring.Prepared
