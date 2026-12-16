import MultiPhysical.Beginning

/-! Proposition 14.3 chooses a reserve. Once its row bounds on
the actual graph hold, the exceptional tests are admissible and
the response gives all the initial live estimates. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host Inputs Restriction Walk
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N p t : ℕ} {θ : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}

variable [Fintype J] {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    {O : Finset ↥(G.activePad P C.K C.opp Q)}
    {γ b η ε u l a L : ℝ}

local notation "S" => live C G N d
local notation "f" => (fun x : ↥(vertices C G N d) => B.project (Subtype.val x))
local notation "H" => Support.graph (C.support G Q reg) B
local notation "K" => ground C G Q
local notation "T" => vertices C G N d
local notation "R₀" => reserved C G Q O
local notation "G₀" => expanded C G Q

open Accounting

local notation "A₀" => A C G N d
local notation "B₀" => Physical.B C G N d
local notation "E₀" => assign S (coreMass (G₀) (R₀) (A₀) (B₀) u) ε

def Chosen (O : Finset ↥(G.activePad P C.K C.opp Q)) (t : ℕ)
    (γ η b u L : ℝ) (e : ↥T → Option (Core C)) : Prop :=
  ∃ (M : Fin t → Finset ↥(G.activePad P C.K C.opp Q)), ∃ D F,
    ∃ h : Estimates R.frame (longSide B N) (shortSide B N) (left B N) (right B N)
      (tests S f e) R.neighborhoods O N γ η b M D F,
    Boundary C G Q M γ η ∧ Grouped B (C.support G Q reg) M D F b ∧
    ∃ P₀, Pairs B (C.Aux G N d) P₀ ∧
      Start (G₀) (reserved C G Q O) S f (surviving M D (K)) (embed (activeGraph C G Q) (T) E h.family)
        (H) (coloring h.family (K)) P₀ (sides B N) e d N u γ L

def After (O : Finset ↥(G.activePad P C.K C.opp Q)) (t : ℕ)
    (γ η b u l L ε : ℝ) : Prop :=
  Shortcut.Data (G₀) (reserved C G Q O) (A₀) (B₀) S d γ u l μ →
  (∀ i, ∑ y ∈ (A₀) i ∪ (B₀) i, (((G₀).star (reserved C G Q O) y).card:ℝ) / u ≤ 4*b*d) →
  Chosen R O t γ η b u L (assign S (coreMass (G₀) (reserved C G Q O) (A₀) (B₀) u) ε)

set_option maxHeartbeats 2300000 in
include pads in
theorem choose {j m : ℕ} {z : ℝ} (p₀ : Conclusion R t j m z η b)
    (ne : ∀ i, (P.part i).Nonempty) (ep : 0 < ε) (small : 4*b ≤ ε)
    (cap : 4*(4*b*d/ε)+Stage.allowance d ≤ L) :
    ∃ k O, Entry.Reserved R.frame O k N j z ∧ ReservedTotals B (C.support G Q reg) O k ∧
      ∀ u l, After R O t (20*z) η b u l L ε := by
  obtain ⟨k,O,h₁,h₂,run⟩ := p₀
  refine ⟨k,O,h₁,h₂,?_⟩
  intro u l p₁ total
  obtain ⟨sz,freq⟩ := eligible (m := m) p₁ total ep small (projected_inj B N) (live_regular R)
  obtain ⟨M,D,F,h,bnd,g⟩ := run _ sz freq
  obtain ⟨P₀,pair⟩ := pairs B (C.Aux G N d) ne
  refine ⟨M,D,F,h,bnd,g,P₀,pair,?_⟩
  exact beginning R pads h _ (Subset.refl _) (p₁.class_bound total ep) cap pair

end
end MultiTotal.Physical
