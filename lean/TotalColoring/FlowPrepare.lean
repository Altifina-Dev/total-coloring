import TotalColoring.FlowEarlyScaleBase
import TotalColoring.KernelPrepared
import TotalColoring.ReturnBegin

/-! Sections 5 to 7 on an arbitrary prepared extraction. The paired
side estimate supplies the boundary load for the stage construction.
The middle cut estimate uses the very same gap as the realized host. -/

namespace TotalColoring.Host.EarlyScale

open Finset Reserve Stages Parts
open scoped Classical

variable {γ τ₁ τ t κ w ν l z m e L s ε ρ b : ℝ} {α : ℕ → ℝ} {j : ℕ}
    (h : EarlyScale γ τ₁ τ t κ w ν l z m e L s ε)

/-- Keep the assignment family on the same vertex type as in the
selection and transfer laws, before substituting the extracted parts. -/
abbrev ReadyOn {I V : Type} [Fintype I] [Fintype V] (F : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (R : F.Rows G L d)
    (j r : ℕ) (γ s ε β m e b l z : ℝ) : Prop :=
  ∃ (Q : SimpleGraph (F.Vertex G L d)) (_ : DecidableRel Q.Adj)
    (U : Fin r → SimpleGraph (F.Vertex G L d))
    (B : Oriented.System.Classes (F.unionGraph G U) (Fin r)),
    F.WalkInput G R Q (window L d) j γ (L/s) ∧
    TestScale L γ (L/s) ε β m e b (window L d) d ∧
    F.Classes G R Q (F.assignments G Q z) U γ s ∧
    F.Early G R B (F.tests G Q γ m e b l z) γ s

include h

theorem prepare (a : Settings L γ s ε (ρ^2) m e b l z)
    (hj : 2 ≤ j) (eq : share j = γ/4) (positive : ∀ i, 3 ≤ i → 0 < α i)
    (tiny : ∀ i, 3 ≤ i → α i * (L+2) ≤ L/s) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ r ≤ d, d ≤ 2*r → (r:ℝ) + γ*d ≤ d+2 →
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree d → ∀ {μ : ℝ} {K J : ℕ} {σ : ℕ → ℝ}
          {A P : Finset (Finset V)} {parts : Finset V → Finset (Finset V)}
          (data : Prepared G d μ w L ρ ε σ α K J A P parts),
        ReadyOn data.f.family G data.rows j r γ s ε (ρ^2) m e b l z := by
  obtain ⟨D₁, run⟩ := on_host 0 j (ρ^2) γ L s hj eq a.base h.gp h.gl h.height h.sp h.room
  obtain ⟨D₂, ready⟩ := a.enough
  obtain ⟨D₃, select⟩ := a.select
  refine ⟨max D₁ (max D₂ D₃), ?_⟩
  intro d hd r rd half room V _ G _ reg μ K J σ A P parts data
  let F := data.f.family
  obtain ⟨first, last⟩ := max_le_iff.mp hd
  obtain ⟨second, third⟩ := max_le_iff.mp last
  have sides := data.pair_sizes reg h.height h.sp h.low (fun i hi _ => tiny i hi)
    positive h.few a.tiny (ready d second).2.2.2.1
  have supports := run d first F G data.rows reg data.f.bounds data.realized sides.load
  exact select d third F G data.rows j r reg data.f.bounds data.realized (data.mixed reg)
    sides eq rd half room supports

end TotalColoring.Host.EarlyScale
