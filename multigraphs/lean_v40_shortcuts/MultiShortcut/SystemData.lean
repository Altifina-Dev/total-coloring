import MultiShortcut.Jump
import TotalColoring.Routes

/-! The matching in each color uses the same reserve on the expanded
vertices. There are no protected names to delete. The stopping and
truncation parameters are common to all colors. -/

namespace MultiTotal.Shortcut

open Finset Matrix Walk TotalColoring.StoppedWalk TotalColoring.Oriented
open scoped Classical
noncomputable section

structure StopScale (d : ℝ) (μ m : ℕ) (γ L b₀ b σ z n k β a L₀ T τ loss : ℝ) : Prop where
  tiny : 2*b₀ ≤ 1/(10*(μ:ℝ))
  room : 1 ≤ (1/(10*(μ:ℝ)))*d
  neighbors : 0 ≤ b
  sp : 0 < σ
  sl : σ ≤ 1
  zn : 0 ≤ z
  zl : z ≤ 1
  ap : 0 < a
  np : 0 < n
  bp : 0 < β
  kp : 0 ≤ k
  scale : 2 ≤ a*(n*d)
  lp : 0 < L₀
  ls : n*d*(4*L₀) < (a*(β*d))^2
  cap : 0 ≤ T
  base : 5*σ*m*(2*a) ≤ T
  budget : let p := 100*(μ:ℝ)/(γ*d)
           5*(σ*p + L₀*σ*m*(k*d)*p) ≤ 4*L₀*loss
  error : let p := 100*(μ:ℝ)/(γ*d)
          let δ := Shortcut.error d γ L μ
          1-τ ≤ 1-2*σ - (1-σ*z)^(m+2) - (m+2:ℝ)*(2*δ + b*p) -
            4*p*((m:ℝ)+2)^2 - loss

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E} {U : C → Finset E}
    {A B : I → Finset V} {S : Finset V}
    {d γ u L b₀ b σ z n k β a L₀ T τ loss : ℝ} {μ m : ℕ}

structure PathInputs (G : Graph V E) (U : C → Finset E) (R : Finset E)
    (A B : I → Finset V) (S : Finset V) (u b₀ d b : ℝ) : Prop where
  matching : ∀ j, G.Matching (U j)
  occupied : ∀ j i, hits G (U j) (A i ∪ B i) ≤ 2*b₀*d
  gap : ∀ j i, (B i).Nonempty →
    |(∑ x ∈ A i, freeMass G (U j) x) - ∑ x ∈ B i, freeMass G (U j) x| ≤ 2
  few : ∀ j x, ∃ Z : Finset V, (Z.card:ℝ) ≤ b ∧
    ∀ y, ¬ matchGood G (U j) S y → y ∉ Z → actual G R u x y = 0

def BoundTo (G : Graph V E) (U : C → Finset E) (R : Finset E)
    (A B : I → Finset V) (S : Finset V) (u z γ d : ℝ) (μ : ℕ)
    (X : System C S m T τ) : Prop :=
  X.t = z ∧ X.p = 100*(μ:ℝ)/(γ*d) ∧
    ∀ j, X.M j = matching G (U j) A B ∧ X.R j = actual G R u ∧
      X.K j = extra A B (remain (actual G R u)) ∧ X.good j = matchGood G (U j) S

theorem PathInputs.law (inputs : PathInputs G U R A B S u b₀ d b)
    (h : Data G R A B S d γ u L μ)
    (sc : StopScale d μ m γ L b₀ b σ z n k β a L₀ T τ loss) (j : C) :
    MatchingLaw G (U j) A B S (Shortcut.error d γ L μ) :=
  h.match_law (inputs.matching j) (inputs.occupied j) (inputs.gap j) sc.tiny sc.room

theorem PathInputs.jump (inputs : PathInputs G U R A B S u b₀ d b)
    (h : Data G R A B S d γ u L μ)
    (sc : StopScale d μ m γ L b₀ b σ z n k β a L₀ T τ loss) (j : C) :
    JumpData S (Shortcut.matching G (U j) A B) (actual G R u) (extra A B (remain (actual G R u)))
      (matchGood G (U j) S) σ z (Shortcut.error d γ L μ) b (100*(μ:ℝ)/(γ*d)) :=
  h.jump_from_law (inputs.law h sc j) sc.sp sc.sl sc.zn sc.zl sc.neighbors (inputs.few j)

end
end MultiTotal.Shortcut
