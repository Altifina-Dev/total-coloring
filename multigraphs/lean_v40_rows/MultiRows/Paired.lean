import MultiPhysical.Start
import MultiPhysical.Paired
import MultiAccounting.Labels

/-! At an ungrouped paired vertex deletion of the padding leaves
exactly the original kept names. These are precisely the incidences
marked by the boundary label, both before and after the reserve split. -/

namespace MultiTotal.Rows

open Finset Graph TotalColoring.Host Physical Division
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p k j : ℕ} {θ z : ℝ} {C : Grouping P J}
    (B : Packing C G μ d θ) (Q : G.PadGraphs C.pads N d)
    (reg : ∀ x, (G.padHost C.pads Q).deg x = d)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))

local notation "T" => vertices C G N d
local notation "H" => activeGraph C G Q
local notation "v" => orig C G N d

include B reg pads in
private theorem paired_kept (i : C.K) (pair : C.pads.opposite i ≠ i)
    (x : V) (hx : x ∈ P.part i.val) (e : ↥(G.activePad P C.K C.opp Q))
    (inc : (H).Inc (.inl x) e) : e ∈ ground C G Q ↔ e ∈ base C G Q := by
  refine ⟨fun he => ?_,fun he => base_sub C G Q he⟩
  have mem : B.project (.inl x) ∈ original B (C.Aux G N d) i.val :=
    mem_image.mpr ⟨x,hx,rfl⟩
  exact paired_base B Q reg pads i pair _ mem e he
    (inc.imp (congrArg B.project) (congrArg B.project))

include B reg pads in
theorem paired_degree (i : C.K) (pair : C.pads.opposite i ≠ i) (x : V)
    (hx : x ∈ P.part i.val) :
    ((expanded C G Q).star (reserved C G Q univ) (v x)).card =
      (G.star (G.keptEdges P) x).card := by
  rw [star_card G H T v,orig_val]
  have eq : (H).star (keepSet H T univ) (.inl x) =
      ((G.spanning (G.keptEdges P)).star univ x).map (G.activeOriginal P C.K C.opp Q) := by
    ext e
    rw [Graph.mem_star,mem_keepSet,and_iff_right (mem_univ _)]
    constructor
    · rintro ⟨he,inc⟩
      obtain ⟨q,_,rfl⟩ := mem_map.mp ((paired_kept B Q reg pads i pair x hx e inc).mp he)
      exact mem_map.mpr ⟨q,(Graph.mem_star _).mpr ⟨mem_univ _,
        (G.activeOriginal_inc P C.K C.opp Q x q).mp inc⟩,rfl⟩
    · intro he
      obtain ⟨q,hq,rfl⟩ := mem_map.mp he
      exact ⟨base_sub C G Q (mem_map.mpr ⟨q,mem_univ _,rfl⟩),
        (G.activeOriginal_inc P C.K C.opp Q x q).mpr ((Graph.mem_star _).mp hq).2⟩
  rw [eq,card_map]
  exact G.spanning_deg _ x

variable {B Q reg} [Fintype J] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

set_option maxHeartbeats 1500000 in
theorem paired_class (labels : R.ExactLabels)
    (spec : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (i : C.K) (pair : C.pads.opposite i ≠ i) (x : V) (hx : x ∈ P.part i.val) :
    ∃ a : Fin p, ∀ U, ((expanded C G Q).star (reserved C G Q U) (v x)).card =
      R.plan.cl U (B.project (.inl x)) a := by
  obtain ⟨a,lab⟩ := labels.boundary (B.project (.inl x))
  refine ⟨a,fun U => ?_⟩
  rw [star_card G H T v,orig_val,Plan.cl]
  apply congrArg Finset.card
  ext e
  rw [Graph.mem_star,mem_keepSet,mem_filter,Graph.mem_star,lab]
  constructor
  · rintro ⟨⟨he,hk⟩,inc⟩
    refine ⟨⟨he,inc.imp (congrArg B.project) (congrArg B.project)⟩,?_⟩
    obtain ⟨q,_,rfl⟩ := mem_map.mp ((paired_kept B Q reg spec i pair x hx e inc).mp hk)
    refine ⟨q,rfl,?_⟩
    rcases (G.activeOriginal_inc P C.K C.opp Q x q).mp inc with hit | hit
    · exact .inl fun ext => ext i.val (hit.symm ▸ hx)
    · exact .inr fun ext => ext i.val (hit.symm ▸ hx)
  · rintro ⟨⟨he,inc⟩,q,rfl,_⟩
    have off : ¬ C.inside (.inl x : V ⊕ C.Aux G N d) := part_off i hx
    exact ⟨⟨he,base_sub C G Q (mem_map.mpr ⟨q,mem_univ _,rfl⟩)⟩,
      inc.imp (B.isolated off _) (B.isolated off _)⟩

theorem paired_split (h : Entry.Reserved R.frame O k N j z) (labels : R.ExactLabels)
    (spec : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (i : C.K) (pair : C.pads.opposite i ≠ i) (x : V) (hx : x ∈ P.part i.val) :
    |(((expanded C G Q).star (reserved C G Q O) (v x)).card:ℝ) -
        (k:ℝ)/d*(G.star (G.keptEdges P) x).card| ≤ a₁ p z+5 := by
  obtain ⟨a,counts⟩ := paired_class R labels spec i pair x hx
  rw [← paired_degree B Q reg spec i pair x hx,counts O,counts univ]
  apply h.classes _ _ a
  simpa only [Setup.regularSet,mem_union] using
    (R.regular_iff _).mpr (original_ix B (C.Aux G N d) i (mem_image.mpr ⟨x,hx,rfl⟩))

end
end MultiTotal.Rows
