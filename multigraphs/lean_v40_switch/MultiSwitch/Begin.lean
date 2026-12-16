import MultiSwitch.InitialMult
import MultiSwitch.Allocate

/-! Initial names for later exchanges, chosen once before the
first round of temporary divisions. -/

namespace MultiTotal.Switch

open Finset Division Layers
open scoped Classical
noncomputable section

variable {V E I J C U B : Type} {G : Graph V E} {p : ℕ}
    {P : Plan G J p} (T : Frame P C) [Fintype V] [dv : DecidableEq V]
    [Fintype E] [DecidableEq E]

variable {O : Graph U B} [Fintype U] [Fintype B] [DecidableRel O.underlying.Adj]
    {n N m : ℕ} {α : ℕ → ℝ} {β γ ρ a η θ : ℝ} {Y : O.Extraction T.D n N m α ρ a β γ}
    {F : Y.later.Tests} {A : Finset E}

set_option maxHeartbeats 600000 in
theorem begin_slots (h : T.Layout Y F η θ) (mp : 0 < T.μ) (ok : T.Legal A)
    (L Z : I → Finset V) (sep : ∀ i j, Disjoint (L i) (Z j))
    (ends : ∀ x y, pair L Z x y → x ∈ T.pad ∧ y ∈ T.pad ∧ T.tag x = T.tag y)
    (mult : ∀ x ∈ P.X ∪ P.W, ∀ y ∈ P.X ∪ P.W, (G.bundle x y).card ≤ T.μ) :
    let M := initial G univ L Z sep
    let H := Graph.simpleNames M
    let W := copies Unit (↥M.edgeSet) (univ : Finset E)
    let S := vertical (K := Unit) E (univ : Finset (↥M.edgeSet))
    Stock (graph G H) W S (fun i => (L i).map (put ())) (fun i => (Z i).map (put ())) ∧
    (∀ x : Unit × V, x.2 ∈ P.X ∪ P.W → ∀ y : Unit × V, y.2 ∈ P.X ∪ P.W →
      ((graph G H).bundle x y).card ≤ T.μ) ∧
    ∃ idx : V → Option (Fin p), (slotFrame T H idx).Layout Y F η θ ∧
      (slotFrame T H idx).Legal (copies Unit (↥M.edgeSet) A ∪ S) := by
  intro M H W S
  have cap := initial_mult G L Z sep (P.X ∪ P.W) mp mult
  refine ⟨?_,cap,allocate T H h mp ok ?_ cap⟩
  · have eq : dv = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
    subst dv
    exact initial_stock G univ L Z sep
  · intro f
    have adj := Graph.simpleNames_adj M f
    exact ends _ _ ((initial_adj G univ L Z sep _ _).mp adj).2

end
end MultiTotal.Switch
