import MultiStep.Jump
import MultiWalk.NamedFlow

/-! A choice of the two matrices gives the named-route allocation
without assuming a transition matrix or its stochasticity. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R U : Finset E}
    {D : V → ℝ} {A B : I → Finset V} {S : Finset V}
    {d h : ℕ} {N γ η u t l b f L g : ℝ}

def Routed (G : Graph V E) (R F U : Finset E) (S : Finset V)
    (A B : I → Finset V) (u : ℝ) (T : Finset V) (γ L g : ℝ) (h d : ℕ) : Prop :=
  let M₀ := matchMatrix G U A B
  let K₀ := short A B (remain (actual G R u))
  ∃ t, TotalColoring.Flow.Allocated T
    (fun x y (z : NamedRoute V E (flowLength γ L h)) =>
      namedWeight G R u M₀ K₀ x y z.1 z.2)
    t (2048 * g / (L * d)) ∧
    ∀ x y z, 0 < t x y z →
      Valid T (matchGood G U S) (actual G (R \ F) u + K₀) M₀ x y z.1 ∧
      ∀ i, match z.2 i with
      | none => 0 < K₀ (endpoints x z.1 i).1 (endpoints x z.1 i).2
      | some e => e ∈ R ∧ e ∉ F ∧ e ∈ G.bundle (endpoints x z.1 i).1 (endpoints x z.1 i).2

def SmallLoss (d h : ℕ) (γ L t l b f u : ℝ) : Prop :=
  let p := 100 / (γ * d)
  let δ := 400 * l / (t * γ^2 * d)
  (flowLength γ L h : ℝ) *
    (2 * (δ + f / u) + b * p + 4 * p * flowLength γ L h) ≤ 1 / 4

theorem ReserveData.route (p : ReserveData G R D A B S d N γ η u t l)
    (hm : G.Matching U) (o : ∀ i, Occupied G U (A i) (B i) η d)
    (bn : 0 ≤ b) (few : ∀ x, ∃ Z : Finset V, (Z.card : ℝ) ≤ b ∧
      ∀ y, ¬ matchGood G U S y → y ∉ Z → actual G R u x y = 0)
    (F : Finset E) (fn : 0 ≤ f) (fee : ∀ x, ((G.star F x).card : ℝ) ≤ f)
    (T : Finset V) (lp : 0 < L) (gn : 0 ≤ g) (hp : 0 < h)
    (loss : SmallLoss d h γ L t l b f u)
    (energy : Energy (step A B (actual G R u)) T h d g γ L) :
    Routed G R F U S A B u T γ L g h d := by
  have data := p.jump hm o zero_lt_one le_rfl (le_refl 0) zero_le_one bn few
  have good := p.matching hm o
  exact named_flow G R F p.scale.up data fn fee T (Nat.cast_pos.mp p.scale.dp)
    p.scale.gp lp gn hp p.cap good.diag good.zero loss energy

end
end MultiTotal.Walk
