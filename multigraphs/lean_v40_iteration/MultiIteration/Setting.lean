import MultiIteration.Regular
import MultiIteration.Shores
import MultiIteration.Scales
import MultiSwitch.Next
import MultiTransition.Lower
import MultiComparison.Initial

/-! The fixed assumptions and the changing data of one stage.
Only the number of selected matchings and the available edge names
enter the degree and error constraints. -/

namespace MultiTotal.Iteration

open Finset Division Division.Frame Layers TotalColoring.Split
open scoped Classical
noncomputable section

open Transition

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    [Fintype E] {l i : ℕ} {θ z : ℝ}
    {V₀ E₀ : Type} {G₀ : Graph V₀ E₀} [Fintype V₀] [Fintype E₀]
    [DecidableRel G₀.underlying.Adj] {n m : ℕ} {α : ℕ → ℝ} {β γ ρ ξ : ℝ}

structure Setting (T : Frame P C) (Y : G₀.Extraction T.D n N m α ρ ξ β γ)
    (Z₀ : Y.later.Tests) (L Z : I → Finset V) (w : I → ℝ) (H : Finset (Finset V))
    (j a l : ℕ) (b η θ z : ℝ) : Prop where
  lay : T.Layout Y Z₀ η θ
  v : T.Values N j b η β
  s : Parameters T.μ N j T.g b η θ z β γ
  sc : Scales p a T.μ N j T.D l T.g b η θ z β
  deg : G₀.delta = T.D
  reg : ∀ x, G₀.deg x = T.D
  odd : G₀.OddCuts
  exponent : 6*j*j+j+10 ≤ a
  groups : ∀ i, (((T.layer T.A T.D).B i).card:ℝ) ≤ numberBound T.μ T.D (2*η*T.D^2) θ
  shore : Shores T L Z w N
  tests : Regular P L Z H T.D N a

structure Working (T : Frame P C) (L Z : I → Finset V)
    (A O S : Finset E) (g i j l N : ℕ) (b η z : ℝ) : Prop where
  stock : Switch.Stock G O S L Z
  cover : A ⊆ O
  full : univ ⊆ O ∪ S
  ok : T.Legal (A ∪ S)
  mult : ∀ x ∈ P.X, ∀ y ∈ P.X, (G.bundle x y).card ≤ T.μ
  past : ∀ x, ((G.star (O \ T.A) x).card:ℝ) ≤ earlierCost T.D i
  tr : T.Track A g j (cellFee T.D (2^l) i b (drift T.μ N η (20*z))) (pointFee T.D i)
  even : Even g
  spent : 2^l*i + g ≤ T.D
  low : 10*z*T.D ≤ (g:ℝ)

variable {Y : G₀.Extraction T.D n N m α ρ ξ β γ} {Z₀ : Y.later.Tests}

theorem Setting.ground [Fintype C] (h : Setting T Y Z₀ L Z w H j a l b η θ z) :
    T.Ground j b η :=
  h.lay.ground h.v h.s (h.sc.stage.ok T rfl rfl rfl h.v).1

theorem Setting.copy {K F : Type} [Fintype K] [Fintype F] [DecidableEq K] [DecidableEq F]
    (h : Setting T Y Z₀ L Z w H j a l b η θ z)
    (M : Graph (K × V) F) (real : F → Prop) (lab : (K × V) → F → Fin p → Bool)
    (virt : Finset F) (layout : (frame T M real lab virt).Layout Y Z₀ η θ) :
    Setting (frame T M real lab virt) Y Z₀ (fun ki : K × I => (L ki.2).map (put ki.1))
      (fun ki => (Z ki.2).map (put ki.1)) (fun ki => w ki.2) (repeatTests K H)
      j a l b η θ z := by
  refine ⟨layout,frame_values T M real lab virt h.v,h.s,h.sc,h.deg,h.reg,h.odd,h.exponent,
    ?_,h.shore.copy M real lab virt,h.tests.copy M real lab⟩
  rintro ⟨k,u⟩
  rw [frame_B' T M real lab virt T.A,card_map]
  exact h.groups u

end
end MultiTotal.Iteration
