import MultiPath.Expand
import TotalColoring.Routes

/-! The two damping factors, cutoff and errors for the weighted
stopped paths. The index m counts lengths from 2 through m+1.
Forbidding protected names costs f/u per row. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk TotalColoring.Oriented
open scoped Classical
noncomputable section

structure StopScale (d m : ℕ) (γ η u t l b f σ z n q β a L T τ loss : ℝ) : Prop where
  small : 1000 * η ≤ 1
  tiny : 2.5 * β ≤ 0.9 * n
  room : 40 * n * η < q / 4
  neighbors : 0 ≤ b
  protect : 0 ≤ f
  cost : n * d * (f / u) ≤ β * d / 2
  sp : 0 < σ
  sl : σ ≤ 1
  zn : 0 ≤ z
  zl : z ≤ 1
  core : 4 * η ≤ 0.49 * z
  ap : 0 < a
  np : 0 < n
  scale : 2 ≤ a * (n * d)
  lp : 0 < L
  ls : n * d * (4 * L) < (a * (β * d / 2)) ^ 2
  cap : 0 ≤ T
  base : 5 * σ * m * (2 * a) ≤ T
  budget : let p := 100 / (γ * d)
           5 * (σ * p + L * σ * m * (q*d) * p) ≤ 4 * L * loss
  error : let p := 100 / (γ * d)
          let δ := 400 * l / (t * γ^2 * d) + f / u
          1 - τ ≤ 1 - 2 * σ - (1 - σ * z) ^ (m + 2) - (m + 2 : ℝ) * (2 * δ + b * p)
            - 4 * p * ((m : ℝ) + 2) ^ 2 - loss

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {D : V → ℝ} {A B : I → Finset V} {S O : Finset V}
    {d m : ℕ} {N γ η u t l n q β α w a a₀ b b₀ L f σ z T τ loss : ℝ}
    (p : ReserveData G R D A B S d N γ η u t l)

local notation "K₀" => short A B (remain (actual G R u))

structure PathInputs (G : Graph V E) (U : C → Finset E) (R : Finset E)
    (A B : I → Finset V) (S : Finset V) (u η d b : ℝ) : Prop where
  matching : ∀ j, G.Matching (U j)
  occupied : ∀ j i, Occupied G (U j) (A i) (B i) η d
  few : ∀ j x, ∃ Z : Finset V, (Z.card : ℝ) ≤ b ∧
    ∀ y, ¬ matchGood G (U j) S y → y ∉ Z → actual G R u x y = 0

def BoundTo (G : Graph V E) (U : C → Finset E) (R F : Finset E)
    (A B : I → Finset V) (S : Finset V) (u z γ d : ℝ)
    (X : System C S m T τ) : Prop :=
  X.t = z ∧ X.p = 100 / (γ * d) ∧
    ∀ j, X.M j = matchMatrix G (U j) A B ∧ X.R j = actual G (R \ F) u ∧
      X.K j = short A B (remain (actual G R u)) ∧ X.good j = matchGood G (U j) S

variable {E' : Type} [Fintype E'] [DecidableEq E']
    {J : Graph V E'} {H Z Y W : Finset E'}

include p

set_option maxHeartbeats 1300000 in
theorem ReserveData.stopped {U : C → Finset E}
    (cd : CutData J H Z Y W S O (fun i => A i ∪ B i) (step A B (actual G R u))
      d n q β α u w a₀ b₀)
    (inputs : PathInputs G U R A B S u η d b)
    (fee : ∀ x, ((G.star F x).card : ℝ) ≤ f)
    (sc : StopScale d m γ η u t l b f σ z n q β a L T τ loss) :
    ∃ X : System C S m T τ, BoundTo G U R F A B S u z γ d X := by
  let X : System C S m T τ :=
    { M := fun j => matchMatrix G (U j) A B
      R := fun _ => actual G (R \ F) u
      K := fun _ => (K₀)
      W := fun j => matched G (U j)
      good := fun j => matchGood G (U j) S
      σ := σ
      t := z
      δ := 400 * l / (t * γ^2 * d) + f / u
      b := b
      p := 100 / (γ * d)
      a := a
      N := n*d
      c := β*d/2
      k := q*d
      L := L
      loss := loss
      kernels := fun j => delete G R F p.scale.up
        (p.jump (inputs.matching j) (inputs.occupied j) sc.sp sc.sl sc.zn sc.zl
          sc.neighbors (inputs.few j)) sc.protect fee
      diag := fun j => p.match_diag (inputs.matching j) (inputs.occupied j)
      missed := fun j => p.match_missed (inputs.matching j) (inputs.occupied j)
      expand := fun j => p.expand (inputs.matching j) (inputs.occupied j)
        sc.small cd sc.tiny sc.room sc.protect fee sc.cost sc.ap sc.np sc.scale sc.lp sc.ls
      cap := sc.cap
      base := sc.base
      budget := sc.budget
      error := sc.error }
  exact ⟨X,rfl,rfl,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩

end
end MultiTotal.Walk
