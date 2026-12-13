import TotalColoring.StagesPreparedLoad
import TotalColoring.StagesTotals

/-! Section 5 on the actual extracted host. The density gap is
the one from the second extraction. The incidence exponent can
be chosen after the extraction parameters have been fixed. -/

namespace TotalColoring.Stages

open Extraction Host Reserve
open scoped Classical

variable {μ w L ε γ s : ℝ} {α : ℕ → ℝ} {j : ℕ}

theorem prepared (lp : 1 ≤ L) (hw : 0 < w) (scale : 160*w ≤ μ)
    (cap : μ ≤ 1/10000) (ep : 0 < ε) (small : 8*ε ≤ μ) (fine : 2*ε ≤ 100*w)
    (positive : ∀ i, 3 ≤ i → 0 < α i)
    (hj : 2 ≤ j) (share_eq : share j = γ / 4) (gp : 0 < γ) (gl : γ ≤ 1)
    (room : 8 ≤ L*γ) (sp : 0 < s) (low : 2*ε ≤ L/s)
    (tiny : ∀ i, 3 ≤ i → α i * (L+2) ≤ L/s) :
    ∃ (K J : ℕ) (σ : ℕ → ℝ) (r : ℝ), Scales L ε α σ K J r ∧
      ∀ p : ℕ, ∃ D : ℕ, ∀ (d : ℕ) (V : Type) [Fintype V]
        (G : SimpleGraph V) [DecidableRel G.Adj], D ≤ d → G.IsRegularOfDegree d →
          ∃ A P parts, ∃ data : Prepared G d μ w L r ε σ α K J A P parts,
            Supports data.f.family G data.rows p j γ s := by
  obtain ⟨K, J, σ, r, B, choice, get⟩ :=
    exists_prepared lp hw scale cap ep small fine positive
  refine ⟨K, J, σ, r, choice, ?_⟩
  intro p
  obtain ⟨C, run⟩ := on_host p j (r^2) γ L s hj share_eq
    (pow_pos choice.start _) gp gl lp sp room
  refine ⟨max B C, ?_⟩
  intro d V _ G _ hd reg
  obtain ⟨db, dc⟩ := max_le_iff.mp hd
  obtain ⟨A, P, parts, ⟨data⟩⟩ := get d V G db reg
  have load := data.paired_load reg lp sp low (fun i hi _ => tiny i hi) positive
  exact ⟨A, P, parts, data, run d dc data.f.family G data.rows reg data.f.bounds data.realized load⟩

end TotalColoring.Stages
