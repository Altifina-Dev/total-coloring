import TotalColoring.FlowAvoidRows
import TotalColoring.FlowAvoidStep
import TotalColoring.KernelSystem

/-! Section 8. The non-endpoint transfer loss at a real vertex before
multiplication by the selection rate. -/

namespace TotalColoring.Oriented.System

open Finset
open scoped Classical

noncomputable abbrev avoidMass {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)
    (H : Transfers V C) (x : V) :=
  ∑ p ∈ ((D.menu h).graph.incident (.inl x)).filter H.badRoute, full S D.weights p

end TotalColoring.Oriented.System

namespace TotalColoring.Host.Parts.WalkInput

open Finset StoppedWalk Oriented.System
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η s : ℝ} {d N j r : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    (h : P.WalkInput G R Q N j γ η)
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {w : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ}
    (early : P.Early G R B w γ s) (half : d ≤ 2*r)

variable {m b e β ε τ₁ τ w₀ θ : ℝ} {n : ℕ} (u : TestScale L γ η ε β m e b N d)
    (realized : P.Realized G R β) (mixed : P.Mixed G d L ε β)
    (z : Timing L γ m e b τ₁ τ n d)
    {X : Finset V} {A : Finset (Finset V)} {k : ℝ}
    (link : (h.system early half u realized mixed z).Link G X A
      (.inl : V ↪ P.Vertex G L d) w₀ θ k)
    (H : Transfers (P.Vertex G L d) (Fin r)) {a : ℝ}

theorem avoid_transfer (ap : 0 ≤ a)
    (physical : ∀ c y, y ∈ H.used c → ¬P.aux G L d y)
    (closed : ∀ c x y, B.edge c x y → y ∈ H.used c → x ∈ H.used c)
    (sites : ∀ x, ((univ.filter fun c => x ∈ H.used c).card : ℝ) ≤ a)
    (parts : ∀ c i, P.opposite i ≠ i → ((P.originalPart G L d i ∩ H.used c).card : ℝ) ≤ a)
    (nbrs : ∀ c x, (((P.host G R).neighborFinset x ∩ H.used c).card : ℝ) ≤ a)
    (degree : ∀ x, ((univ.filter (H.insertedAt x)).card : ℝ) ≤ 2*a)
    (x : P.Vertex G L d) (hx : x ∈ P.liveZone G L d) :
    (h.system early half u realized mixed z).avoidMass link H x ≤
      a + (r:ℝ) * (((n:ℝ)+2)*(a*(3/d)) + ((n:ℝ)+1)*(4*a*(5/(γ*d)))) := by
  have loss := (h.system early half u realized mixed z).avoid_rows link H ap
    (by positivity : 0 ≤ a*(3/(d:ℝ)))
    (h.avoid_first early half H ap physical parts closed)
    (fun c y _ => h.avoid_jump H ap physical parts nbrs c y) degree x hx
  have loss := loss (by
    convert sites x using 1
    congr 3)
  rw [Fintype.card_fin] at loss
  exact loss

end
end TotalColoring.Host.Parts.WalkInput
