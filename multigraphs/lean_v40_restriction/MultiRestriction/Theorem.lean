import MultiProjection.Theorem
import MultiRestriction.Trace
import MultiRestriction.Bounds
import MultiRestriction.VirtualBound

/-! Restrict all matchings to one original copy, with one common
allowance for the first doubling. This statement takes the working
graph on the doubled host as input. -/

namespace MultiTotal.Restriction

open Finset Division Division.Frame Layers TotalColoring.Split Iteration Projection
open scoped Classical
noncomputable section

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    [Fintype E] [Fintype J] {l i : ℕ} {θ z : ℝ}
    {V₀ E₀ : Type} {G₀ : Graph V₀ E₀} [Fintype V₀] [Fintype E₀]
    [DecidableRel G₀.underlying.Adj] {n m : ℕ} {α : ℕ → ℝ} {β γ ρ ξ : ℝ}
    [DecidableEq J] [Fintype I]

variable {Y : G₀.Extraction T.D n N m α ρ ξ β γ} {Z₀ : Y.later.Tests}
variable [Fintype C] [DecidableEq C]

variable {W : Finset V} {U : Finset ((Bool × E) ⊕ V)}
    {idx : V → Option (Fin p)} {a₀ : ℝ}

local notation "T₁" => enlarge T (Entry.pair V) idx
local notation "G₁" => graph G (Entry.pair V)
local notation "P₁" => plan P (Entry.pair V) (fun _ => False) (artLab idx)

set_option maxHeartbeats 1700000 in
theorem restrict_all (t : ℕ) (h : Setting T Y Z₀ L Z w H j a l (3*a₀) η θ z)
    (lay : (T₁).Layout Y Z₀ η θ) (ok : (T₁).Legal U)
    (tr : (T₁).Track U g j (2*(3*a₀)/3) (5/((T.D-1:ℕ):ℝ)+(T.D:ℝ)^(-(1:ℝ)/8)/z))
    (up : g ≤ T.D) (even : Even g) (room : 10*z*T.D+(t:ℝ) ≤ g)
    (past : ∀ x, ((G₁).star (univ \ (T₁).A) x).card ≤ 1)
    (ends : ∀ x y, Switch.pair (fun ki : Bool × I => (L ki.2).map (put ki.1))
      (fun ki => (Z ki.2).map (put ki.1)) x y →
        x ∈ (T₁).pad ∧ y ∈ (T₁).pad ∧ (T₁).tag x = (T₁).tag y)
    (mult : ∀ x ∈ (P₁).X ∪ (P₁).W, ∀ y ∈ (P₁).X ∪ (P₁).W,
      ((G₁).bundle x y).card ≤ T.μ)
    (sub : U ⊆ active Bool univ W)
    (eps : T.ε = 1/Real.log T.D)
    (cost : ∀ s ≤ 2*stageCount T.D+1, Costs T.D N T.μ t s (20*z) η a₀)
    (small : ∀ i, w i ≤ η) (reg : W ⊆ P.X ∪ P.W)
    (left : ∀ i, ((W ∩ L i).card:ℝ) ≤ 2002*N*(T.D:ℝ)^((7:ℝ)/8))
    (right : ∀ i, ((W ∩ Z i).card:ℝ) ≤ 2002*N*(T.D:ℝ)^((7:ℝ)/8)) (k : Bool) :
    ∃ (M : Fin t → Finset E), ∃ D F,
      Family T L Z (edgeSlice U k) M D F ∧
      Bounds T L Z H W N (20*z) η a₀ M D F := by
  have setting := h.copy (Entry.pair V) (fun _ => False) (artLab idx) ∅ lay
  obtain ⟨ix,s,_,lim,res⟩ :=
    selections t setting ok tr up even room past ends mult
  obtain ⟨M,D,F,u,r⟩ :=
    @trace V E I J C G p P _ _ T L Z w H N (3*a₀) η t s (20*z) _ W U idx ix
      setting.shore.sep (_) sub res k
  exact ⟨M,D,F,r.family,r.bounds h.v.size eps h.lay.size (cost s lim) h.tests h.shore
    small reg left right⟩

end
end MultiTotal.Restriction
