import MultiGroup.Extracted
import MultiGroup.Construction

/-! Local replacements can be chosen directly from the actual
boundary names of a small part. The degree equations for the
resulting graph use cardinalities of sets of edge names. -/

namespace MultiTotal.Group

open Finset Graph Graph.Selection
open scoped Classical
noncomputable section

variable {p : ℕ} {γ : ℝ}

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β g r a θ η : ℝ} (X : G.Extraction D n N J α r a β g)
    (c : Cutoffs N n)

local notation "P" => X.later.hostParts (X.later.tests c) X.bound X.positive X.first

variable {R : Finset E}

variable {θ₂ : ℝ}

theorem build_ordinary (all : X.Conclusions c θ) (reg : ∀ x, G.deg x = D)
    (cost : 3*rate N n ≤ η) (tiny : 400*c.θ < γ) (pal : γ*D ≤ p)
    (gp : 0 < γ) (gl : γ ≤ 1) (en : 0 ≤ η) (scale : η ≤ γ^4/10^12)
    (large : 200200 ≤ γ*D) {i : ↥X.A ⊕ X.later.idx} (small : X.smallPart c i)
    (sub : R ⊆ G.keptEdges (P))
    (even : Even p) (pos : 0 < θ₂) (low : θ₂ ≤ 1/100) :
    let A := (P).part i
    let b := incidences G R A
    ∃ f : V → Fin (count b p 0), Valid G R A p f ∧
      Ordinary p b θ₂ (fun x => (boundary G R A f x).card) := by
  obtain ⟨cap,f,ok⟩ := small_ordinary X c all reg cost tiny pal gp gl en scale large small sub
  refine ⟨f,ok,?_⟩
  simp only [boundary_card G R _ f ok.2]
  exact ordinary _ (weight_total G R _ f) ok.1 even cap pos low

theorem build_paired (all : X.Conclusions c θ) (reg : ∀ x, G.deg x = D)
    (cost : 3*rate N n ≤ η) (tiny : 400*c.θ < γ) (pal : γ*D ≤ p)
    (gp : 0 < γ) (gl : γ ≤ 1) (en : 0 ≤ η) (scale : η ≤ γ^4/10^12)
    (large : 200200 ≤ γ*D) {i : ↥X.A ⊕ X.later.idx} (small : X.smallPart c i)
    (sub : R ⊆ G.keptEdges (P)) {s : ℤ} (size : (s.natAbs:ℝ) ≤ η*D)
    (even : Even p) (pos : 0 < θ₂) (low : θ₂ ≤ 1/100)
    (signed : 100 * |signedLate p (incidences G R ((P).part i))
      (incidences G R ((P).part ((P).opposite i))) s| ≤ p) :
    let A := (P).part i
    let B := (P).part ((P).opposite i)
    let bA := incidences G R A
    let bB := incidences G R B
    ∃ (f : V → Fin (leftCount (bA + bB) p s)) (g : V → Fin (rightCount (bA + bB) p s)),
      Valid G R A p f ∧ Valid G R B p g ∧
        Paired p bA bB s θ₂ (fun x => (boundary G R A f x).card)
          (fun y => (boundary G R B g y).card) := by
  obtain ⟨cap,f,g,ok,ok'⟩ := small_paired X c all reg cost tiny pal gp gl en scale large small sub size
  refine ⟨f,g,ok,ok',?_⟩
  simp only [boundary_card G R _ f ok.2,boundary_card G R _ g ok'.2]
  exact paired _ _ (weight_total G R _ f) (weight_total G R _ g) ok.1 ok'.1 even cap signed pos low

end
end MultiTotal.Group
