import MultiContacts.Labels
import MultiGrouped.Built

/-! The shore labels needed by the contact estimate are present
in the setup returned by the extraction. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableRel G.underlying.Adj] {μ d N j : ℕ} {θ τ : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} [Fintype J] {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    {W M : Finset (G.padHost C.pads Q).EdgeType} {n m : ℕ} {α : ℕ → ℝ}
    {r a β γ g b η : ℝ} {X : G.Extraction d n N m α r a β γ} {L : X.later.Tests}

set_option maxHeartbeats 1500000 in
theorem built_labels (K : Built B (C.support G Q reg) X L W M j g b η τ) :
    ShoreLabels K.setup τ := by
  intro x hx i large
  obtain ⟨u,lab⟩ := K.classes.shore x hx i large
  refine ⟨u,fun e => ?_⟩
  rw [K.labels]
  exact lab e

end
end MultiTotal.Contacts
