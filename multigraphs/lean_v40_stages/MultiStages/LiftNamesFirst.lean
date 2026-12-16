import MultiStages.LiftNames

/-!
# The first protected choices on the padded host

The selected ordinary parts can be indexed separately from all host
parts. The lifted charges can be any extension of the original ones.
-/

namespace MultiTotal.Protect.FirstData.Protected

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J B K U : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
    [Fintype B] [Fintype K] {G : Graph V E} {d N p : ℕ} {θ θ₁ η : ℝ}
    {D : FirstData G I J B K d N p θ θ₁ η} {F : Finset E} {f : V → ℕ}
    (h : D.Protected F f) (P : Parts U V)

include h

theorem kept (ord : ∀ i, ∃ j, D.S i = P.part j ∧ P.opposite j = j) :
    F ⊆ G.keptEdges P := by
  apply G.ordinary_names_kept
  intro e he
  obtain ⟨i, cut⟩ := h.names e he
  obtain ⟨j, eq, hj⟩ := ord i
  exact ⟨j, hj, eq ▸ cut⟩

variable [Fintype U] (J' : G.PadGraphs P N d)

theorem lift_names (ord : ∀ i, ∃ j, D.S i = P.part j ∧ P.opposite j = j)
    (f' : G.PadVertex P N d → ℕ) (orig : ∀ x, f' (.inl x) = f x) :
    let ι := (Function.Embedding.inl : V ↪ G.PadVertex P N d)
    let L := G.liftNames P J' F
    F ⊆ G.keptEdges P ∧
    (∀ x, ((G.padHost P J').star L x).card ≤ f' x) ∧
    (∀ i, Graph.quota d ((D.S i).map ι) ≤
      (L ∩ (G.padHost P J').boundary ((D.S i).map ι)).card) ∧
    (∀ e ∈ L, G.hostReal P J' e ∧ ∃ i, e ∈ (G.padHost P J').boundary ((D.S i).map ι)) ∧
    (∀ i, ∀ x : G.PadShort P N d i,
      (G.padHost P J').star L (G.padEmbed P N d i (.inr x)) = ∅) := by
  have keep := h.kept P ord
  refine ⟨keep, G.liftNames_charge P J' keep h.charge f' orig,
    fun i => G.liftNames_quota P J' keep _ (h.quota i), ?_, G.liftNames_short P J' F⟩
  intro e he
  obtain ⟨z, hz, rfl⟩ := (G.mem_liftNames P J').mp he
  obtain ⟨i, cut⟩ := h.names z.val hz
  exact ⟨True.intro, i, (G.keptName_boundary P J' (D.S i) z).mpr cut⟩

end
end MultiTotal.Protect.FirstData.Protected
