import TotalColoring.FlowAvoid
import TotalColoring.FlowGuard

/-! Combine the endpoint test with the transfer loss on each real row. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)

variable (T : (D.menu h).Parameters R) (H : Transfers V C)

abbrev transferMass (v : V) :=
  ∑ p ∈ ((D.processData h T).graph.incident (.inl v)).filter (fun p => ¬H.safe p),
    (D.processData h T).weight p

theorem guard_transfer {starts : C → Finset V} {n₀ : ℕ}
    (x : Flow.Index starts → Flow.Pick V n₀)
    (ends : H.ends = D.protectEnds h (Flow.ends S x)) (guard : D.Guard h x)
    (v : V) (hv : v ∈ S) (outside : ∀ c, v ∉ Flow.ends S x c)
    {b : ℝ} (other : D.avoidMass h H v ≤ b) :
    D.transferMass h T H v ≤ (Fintype.card C : ℝ) * τ + b :=
  D.protect_transfer h T H (Flow.ends S x) (Flow.ends_sub S x) ends v hv outside
    (guard v hv) other

end
end TotalColoring.Oriented.System
