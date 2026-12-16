import MultiPrepare.Pad
import MultiGrouped.Run

/-! On a paired part there are fewer than Δ auxiliary ports.
All nonvirtual incidences in its padding block consist of the
boundary incidences and these ports. -/

namespace MultiTotal.Inputs

open Finset Graph TotalColoring.Host Prepare
open scoped Classical
noncomputable section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}

theorem projected_star [Fintype F] [DecidableEq F] (B : Packing C G μ d θ)
    (S : Support C G H A d) (W : Finset F) (x : V ⊕ U) (out : ¬ C.inside x) :
    ((S.graph B).star (univ \ Padding.virtual A W) (B.project x)).card ≤
      (H.star (univ \ W) x).card := by
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro e he
  obtain ⟨hit,inc⟩ := (S.graph B).mem_star.mp he
  exact H.mem_star.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun hw =>
    (mem_sdiff.mp hit).2 (mem_filter.mpr ⟨mem_univ _,hw⟩)⟩,
    (H.push_inc_iff A _ (S.no_loop B) (B.isolated out) e).mp inc⟩

variable [Fintype V] {N : ℕ}

omit [DecidableEq V] in
theorem block_load (G : Graph V E) (C : Grouping P J) (Q : G.PadGraphs C.pads N d)
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (reg : ∀ x, G.deg x = d) (i : C.K) :
    (∑ u, ((G.padHost C.pads Q).star (univ \ G.virt C.pads Q)
        (G.padEmbed C.pads N d i u)).card) =
      G.partLoad C.pads i + Fintype.card (G.PadPort C.pads d i) := by
  have old (u : G.PadBlock C.pads N d i) :
      ((G.padHost C.pads Q).star (univ \ G.virt C.pads Q)
        (G.padEmbed C.pads N d i u)).card =
        (G.nonvirtual C.pads N d).deg (G.padEmbed C.pads N d i u) := by
    refine Eq.trans ?_ (G.virt_compl_card C.pads Q _)
    apply congrArg Finset.card
    ext e
    simp only [Graph.mem_star,mem_sdiff]
  simp_rw [old]
  rw [Fintype.sum_sum_type]
  simp only [G.nonvirtual_long,G.nonvirtual_short,sum_const_zero,add_zero]
  rw [G.padDemand_total C.pads reg,G.load_ports C.pads reg]

omit [DecidableEq V] [Fintype V] in
theorem paired_ports (G : Graph V E) (C : Grouping P J) (dp : 0 < d)
    (i : C.K) (paired : C.pads.opposite i ≠ i) :
    Fintype.card (G.PadPort C.pads d i) < d := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have fact : C.pads.factor i = 1 := by simp [Parts.factor,paired]
  rw [fact,one_mul]
  exact Nat.mod_lt _ dp

variable [Fintype J] {p : ℕ} {B : Packing C G μ d θ}

set_option maxHeartbeats 800000 in
theorem volume {Q : G.PadGraphs C.pads N d} {degree : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q degree) p)
    (virt : R.W = G.virt C.pads Q) (dp : 0 < d) (reg : ∀ x, G.deg x = d)
    (i : C.K) (paired : C.pads.opposite i ≠ i) :
    ((∑ x ∈ padSet (padMap B N) i,
      (((C.support G Q degree).graph B).star (R.frame.A \ R.frame.virtual) x).card:ℕ):ℝ) ≤
      (G.partLoad C.pads i:ℝ)/(d:ℝ)^2 * (d:ℝ)^2+d := by
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr dp
  rw [div_mul_cancel₀ _ (by positivity),← Nat.cast_add,Nat.cast_le]
  have load : (∑ u, ((G.padHost C.pads Q).star (univ \ G.virt C.pads Q)
        (G.padEmbed C.pads N d i u)).card) ≤ G.partLoad C.pads i + d := by
    rw [block_load G C Q reg i]
    exact Nat.add_le_add_left (paired_ports G C dp i paired).le _
  refine le_trans ?_ load
  rw [padSet,sum_map]
  refine sum_le_sum fun u _ => ?_
  have out := ((C.pad_inner G _).mp ((inner_univ_iff _ _).mpr ⟨i,u,rfl⟩)).1
  have eq := projected_star B (C.support G Q degree) R.W (G.padEmbed C.pads N d i u) out
  rw [virt] at eq
  have eqv : R.frame.virtual = Padding.virtual _ (G.virt C.pads Q) :=
    congrArg (Padding.virtual _) virt
  rw [eqv]
  exact eq

end
end MultiTotal.Inputs
