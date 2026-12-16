import MultiInputs.ShorePush
import MultiGrouped.Run

/-! Edges from the original padding graph cross the indicated shores.
All names at a short vertex still have distinct opposite endpoints
after projection, since the landing shore also has singleton fibers. -/

namespace MultiTotal.Inputs

open Finset Graph TotalColoring.Host Prepare
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p : ℕ} {θ : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}

omit [DecidableEq V] in
private theorem old_opp
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i)) (i : C.K) :
    Stage.Opposite (G.padHost C.pads Q) univ (univ.filter fun e => e.isLeft)
      (padSide (G.padEmbed C.pads N d) (i,true))
      (padSide (G.padEmbed C.pads N d) (i,false)) :=
  Stage.padded_opposite (G.padEmbed C.pads N d) (G.nonvirtual C.pads N d)
    Q (G.padEmbed_sep C.pads N d) pads i (fun _ he hl => mem_filter.mpr ⟨he,hl⟩)

omit [DecidableEq V] in
private theorem old_short
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i)) (i : C.K) :
    let H := G.padHost C.pads Q
    let L := padSide (G.padEmbed C.pads N d) (i,true)
    let Z := padSide (G.padEmbed C.pads N d) (i,false)
    (∀ z ∈ Z, ∀ e ∈ H.star univ z, H.other z e ∈ L) ∧
    (∀ z ∈ Z, Set.InjOn (H.other z) ↑(H.star univ z)) := by
  refine Stage.short_incidences (G.nonvirtual C.pads N d)
    (TotalColoring.Host.join (G.padEmbed C.pads N d) Q) _ _ ?_ (old_opp pads i)
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
  rcases u with x | w
  · cases (mem_filter.mp hu).2
  · exact G.nonvirtual_short C.pads i w

variable [Fintype J] {degree : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q degree) p)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))

theorem opp (virt : R.W = G.virt C.pads Q)
    (spec : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i)) (i : C.K) :
    Stage.Opposite ((C.support G Q degree).graph B) R.frame.A (R.frame.A \ R.frame.virtual)
      (left B N i) (right B N i) := by
  intro e he out
  have v : e ∈ R.frame.virtual := by
    by_contra hn
    exact out (mem_sdiff.mpr ⟨he,hn⟩)
  change e ∈ Padding.virtual (G.activePad P C.K C.opp Q) R.W at v
  have old : e.val ∈ R.W := (mem_filter.mp v).2
  rw [virt] at old
  have off : e.val ∉ univ.filter (fun t : (G.padHost C.pads Q).EdgeType => t.isLeft) := by
    have right : e.val.isRight := (mem_filter.mp old).2
    intro hit
    have both : ∀ t : (G.padHost C.pads Q).EdgeType, t.isRight → t.isLeft → False := by
      rintro (_|_) <;> simp
    exact both _ right (mem_filter.mp hit).2
  have h := old_opp spec i e.val (mem_univ _) off
  exact ⟨(project_side B N i true _).trans (h.1.trans (project_side B N i false _).symm),
    (project_side B N i false _).trans (h.2.trans (project_side B N i true _).symm)⟩

omit [Fintype J] [DecidableEq (G.padHost C.pads Q).EdgeType] in
include pads in
theorem short (i : C.K) (D : Finset ↥(G.activePad P C.K C.opp Q)) :
    (∀ z ∈ right B N i, ∀ e ∈ ((C.support G Q degree).graph B).star D z,
      ((C.support G Q degree).graph B).other z e ∈ left B N i) ∧
    (∀ z ∈ right B N i, Set.InjOn (((C.support G Q degree).graph B).other z)
      ↑(((C.support G Q degree).graph B).star D z)) := by
  have h := old_short pads i
  exact push_shore (G.padHost C.pads Q) _ B.project ((C.support G Q degree).no_loop B)
    _ _ _ _ (project_side B N i true) (side_preimage B N i false)
    (side_isolated B N i true) (side_isolated B N i false) h.1 h.2 D

include pads in
theorem cross (i : C.K) :
    ∀ z ∈ right B N i, ∀ e ∈ ((C.support G Q degree).graph B).star (R.frame.A ∩ R.frame.virtual) z,
      ((C.support G Q degree).graph B).other z e ∈ left B N i :=
  (short (B := B) (degree := degree) pads i (R.frame.A ∩ R.frame.virtual)).1

include pads in
theorem simple (i : C.K) :
    ∀ z ∈ right B N i, Set.InjOn (((C.support G Q degree).graph B).other z)
      ↑(((C.support G Q degree).graph B).star (R.frame.A ∩ R.frame.virtual) z) :=
  (short (B := B) (degree := degree) pads i (R.frame.A ∩ R.frame.virtual)).2

end
end MultiTotal.Inputs
