import TotalColoring.KernelCut

/-! Realize the stopped-walk system on all colors at once.
The numerical conditions make the dependencies on the walk
length and the degree explicit. -/

namespace TotalColoring.Host

structure Timing (L γ m e b τ₁ τ : ℝ) (n d : ℕ) where
  σ : ℝ
  t : ℝ
  a : ℝ
  ℓ : ℝ
  loss : ℝ
  stop : 0 < σ
  stop_le : σ ≤ 1
  factor : 0 ≤ t
  factor_le : t ≤ 1
  positive : 0 < a
  order : 0 < m*d
  boundary : 0 < b*d
  size : 0 ≤ e*d
  scale : 2 ≤ a * (m*d)
  charge : 0 < ℓ
  small : m*d * (4*ℓ) < (a * (b*d)) ^ 2
  cap : 0 ≤ τ₁ / d
  base : 5 * σ * n * (2 * a) ≤ τ₁ / d
  budget : 5 * (σ * (5/(γ*d)) + ℓ * σ * n * (e*d) * (5/(γ*d))) ≤ 4 * ℓ * loss
  error : 1 - τ ≤ 1 - 2*σ - (1-σ*t) ^ (n+2) - (n+2:ℝ) *
    (2 * (58*(L+2)/(γ*d)) + (2*85^4 * (d:ℝ)^((1:ℝ)/3)) * (5/(γ*d)))
    - 4 * (5/(γ*d)) * ((n:ℝ)+2)^2 - loss

end TotalColoring.Host

namespace TotalColoring.Host.Parts.WalkInput

open Finset Reserve StoppedWalk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η s : ℝ} {d N j r : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    (h : P.WalkInput G R Q N j γ η)
variable {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {w : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ}
    (early : P.Early G R B w γ s) (half : d ≤ 2*r)

variable {m b e β ε τ₁ τ : ℝ} {n : ℕ} (u : TestScale L γ η ε β m e b N d)
    (realized : P.Realized G R β) (mixed : P.Mixed G d L ε β)
    (z : Timing L γ m e b τ₁ τ n d)

def system : Oriented.System (Fin r) (P.liveZone G L d) n (τ₁/d) τ where
  M := P.firstStep G B
  R _ := P.jumpMatrix G Q
  K _ := P.extraJump G Q
  W := P.targets G B
  good := P.goodAt G B
  σ := z.σ
  t := z.t
  δ := 58*(L+2)/(γ*d)
  b := 2*85^4 * (d:ℝ)^((1:ℝ)/3)
  p := 5/(γ*d)
  a := z.a
  N := m*d
  c := b*d
  k := e*d
  L := z.ℓ
  loss := z.loss
  kernels := h.data early half z.stop z.stop_le z.factor z.factor_le
  diag := P.first_diag G B
  missed := first_zero
  expand c :=
    ⟨z.positive, z.order, z.boundary, z.size, z.scale, z.charge, z.small,
      h.jump_cap, first_support c, h.targets_rich u realized mixed early half c⟩
  cap := z.cap
  base := z.base
  budget := z.budget
  error := z.error

end
end TotalColoring.Host.Parts.WalkInput
