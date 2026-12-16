import MultiHolder.MenuHost

/-! The contact hypotheses for this particular menu follow from the
same extraction that produced the active host and the transfer paths. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    [DecidableRel G.underlying.Adj] (P : Parts I V) (N d : ℕ)
    (O : Finset V) (W : Finset (Finset V)) (w scale : ℝ)

/-- The menu is available on each common system of paths obtained from
the transfer data. Thus its use preserves every other test on that system. -/
def MenuFor : Prop :=
  ∀ {K : Type} [Fintype K] {Q : G.PadGraphs P N d}
    {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {j k r h m : ℕ} {θ η γ t ε L z cap τ : ℝ}
    {R R' : Finset (G.padHost P Q).EdgeType} {F : Finset E}
    {U : Fin r → Finset (G.padHost P Q).EdgeType}
    {D : TotalColoring.Oriented.System (Fin r) S m (cap/d) τ},
    let H := G.padHost P Q
    let V₀ := active G P N d
    let H₀ := induced H V₀
    let Y := assign S (coreMass H₀ (narrow H V₀ R) A B (k:ℝ)) ε
    let U₀ := fun i => narrow H V₀ (U i)
    Common G P Q A B S R R' F θ η γ t ε j k r →
    Joint G P Q V₀ A B S Y (G.liftNames P Q F) R' r h k γ η L U →
    PathEstimates H₀ U₀ (narrow H V₀ R') (narrow H V₀ (G.liftNames P Q F)) A B S k z γ d D →
    MenuSize d w → 0 < scale → 0 ≤ w → 100*w ≤ scale^3/100 → w^2 ≤ scale → w^2 ≤ 1 →
    τ + 5*cap ≤ 1/2 → D.Multilink G.underlying O W (original G P N d) w scale (menuMiss d)

theorem menuFor_of_contacts (contacts : First.Contacts G.underlying d w O W)
    (away : ∀ x ∈ O, P.exterior x) : MenuFor G P N d O W w scale := by
  intro K inst Q A B S j k r h m θ η γ t ε L z cap τ R R' F U D H V₀ H₀ Y U₀ c ok spec
  exact c.multilink ok spec contacts away

end
end MultiTotal.Stage

namespace MultiTotal.Graph.Extraction

open Selection
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {d n N J : ℕ} {α : ℕ → ℝ} {β γ₀ w a : ℝ} (X : G.Extraction d n N J α w a β γ₀)
    (cutoffs : Cutoffs N n)

local notation "Z" => X.later.absorb (X.later.tests cutoffs)
local notation "P" => X.later.hostParts (X.later.tests cutoffs) X.bound X.positive X.first

theorem multilink (rate : 3 * Selection.rate N n ≤ 100*w) :
    Stage.MenuFor G (P) N d ((Z).exterior G d) ((Z).targets G d X.A) w (weightThreshold w) :=
  Stage.menuFor_of_contacts _ _ _ _ _ _ _ _ (X.exterior_contacts cutoffs rate).1
    (X.exterior_contacts cutoffs rate).2

end MultiTotal.Graph.Extraction
