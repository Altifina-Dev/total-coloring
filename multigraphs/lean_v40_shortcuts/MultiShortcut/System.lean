import MultiShortcut.SystemData
import MultiShortcut.Expand

/-! All colors share the expanded reserve and the stopping parameters.
The occupied cut estimate supplies the expansion test separately for
the matched vertices of each color. -/

namespace MultiTotal.Shortcut.Data

open Finset Matrix Walk TotalColoring.StoppedWalk TotalColoring.Oriented
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R H Z K : Finset E} {U : C → Finset E}
    {A B : I → Finset V} {S O X : Finset V} {home : V → Option I}
    {γ u L N n k α β b₀ b σ z a L₀ T τ loss : ℝ} {μ d m : ℕ}
    (h : Data G R A B S d γ u L μ)
    (inputs : PathInputs G U R A B S u b₀ d b)
    (sc : StopScale d μ m γ L b₀ b σ z n k β a L₀ T τ loss)

local notation "Q" => reserve A B (actual G R u)
local notation "l₀" => (1/(10*(μ:ℝ)))
local notation "C₀" => (fun i => A i ∪ B i)

include h inputs sc

theorem stopped
    (cuts : ∀ j, ∀ Y : Finset V, (Y.card:ℝ) ≤ n*d →
      k*d ≤ ((Y ∩ matched G (U j)).card:ℝ) → β*d ≤ cut (Q) Y) :
    ∃ D : System C S m T τ, BoundTo G U R A B S u z γ d μ D := by
  let D : System C S m T τ :=
    { M := fun j => matching G (U j) A B
      R := fun _ => actual G R u
      K := fun _ => extra A B (remain (actual G R u))
      W := fun j => matched G (U j)
      good := fun j => matchGood G (U j) S
      σ := σ
      t := z
      δ := Shortcut.error d γ L μ
      b := b
      p := 100*(μ:ℝ)/(γ*d)
      a := a
      N := n*d
      c := β*d
      k := k*d
      L := L₀
      loss := loss
      kernels := inputs.jump h sc
      diag := fun j => (inputs.law h sc j).diag
      missed := fun j => (inputs.law h sc j).zero
      expand := fun j => h.expand (cuts j) sc.ap sc.np sc.bp sc.kp sc.scale sc.lp sc.ls
      cap := sc.cap
      base := sc.base
      budget := sc.budget
      error := sc.error }
  exact ⟨D,rfl,rfl,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩

theorem stopped_of_window (w : Window (C₀) (Q) S S X home d N n k μ l₀ β b₀)
    (tr : Transfer G H Z K R S O (C₀) (Q) d μ N k β α γ u)
    (p : Comparison G R H (C₀) X home d u N n l₀) :
    ∃ D : System C S m T τ, BoundTo G U R A B S u z γ d μ D :=
  h.stopped inputs sc (fun j => h.occupied_cut w tr p (inputs.occupied j))

end
end MultiTotal.Shortcut.Data
