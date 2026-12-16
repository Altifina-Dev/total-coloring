import MultiResidual.Virtual
import MultiPhysical.Start
import MultiPhysical.Paired

/-! At an original vertex of an ungrouped bipartite core, deleting
the short shore removes precisely the virtual incidences. This
identity applies to arbitrary active names, including a color class
or the entire reserve. -/

namespace MultiTotal.Residual

open Finset Graph TotalColoring.Host Physical Accounting
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p : ℕ} {θ : ℝ} {C : Grouping P J}
    (B : Packing C G μ d θ) (Q : G.PadGraphs C.pads N d)
    (reg : ∀ x, (G.padHost C.pads Q).deg x = d)

include B reg in
theorem paired_actual (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (U : Finset ↥(G.activePad P C.K C.opp Q)) (i : C.K) (pair : C.pads.opposite i ≠ i)
    (x : V) (hx : x ∈ P.part i.val) :
    (G.star (actualNames C G Q U) x).card =
      ((expanded C G Q).star (reserved C G Q U) (orig C G N d x)).card := by
  have off : ¬ C.inside (.inl x : V ⊕ C.Aux G N d) := part_off i hx
  have mem : B.project (.inl x) ∈ original B (C.Aux G N d) i.val :=
    mem_image.mpr ⟨x,hx,rfl⟩
  rw [projected_star B Q reg (fun _ : Fin 1 => U) i 0 x hx,
    star_card G (activeGraph C G Q) (vertices C G N d) (orig C G N d),orig_val]
  apply congrArg Finset.card
  ext e
  rw [Graph.mem_star,mem_cut,mem_cut,Graph.mem_star,mem_keepSet]
  constructor
  · rintro ⟨⟨⟨hit,kept⟩,_⟩,inc⟩
    exact ⟨⟨hit,kept⟩,inc.imp (B.isolated off _) (B.isolated off _)⟩
  · rintro ⟨⟨hit,kept⟩,inc⟩
    have raw := inc.imp (congrArg B.project) (congrArg B.project)
    exact ⟨⟨⟨hit,kept⟩,paired_base B Q reg pads i pair _ mem e kept raw⟩,raw⟩

variable {B Q reg} [Fintype J] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p)

theorem paired_nonvirtual (virt : R.W = G.virt C.pads Q)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (U : Finset ↥(G.activePad P C.K C.opp Q)) (i : C.K) (pair : C.pads.opposite i ≠ i)
    (x : V) (hx : x ∈ P.part i.val) :
    (((C.support G Q reg).graph B).star (U \ R.frame.virtual) (B.project (.inl x))).card =
      ((expanded C G Q).star (reserved C G Q U) (orig C G N d x)).card :=
  (nonvirtual_degree R virt U i x hx).trans (paired_actual B Q reg pads U i pair x hx)

end
end MultiTotal.Residual
