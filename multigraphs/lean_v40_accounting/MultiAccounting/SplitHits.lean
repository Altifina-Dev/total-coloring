import MultiAccounting.SplitHitsNames
import MultiAccounting.Ports

/-! The nonvirtual incidences of a long shore split between vertices
of the original part and the ports. The blank vertices contribute zero. -/

namespace MultiTotal.Accounting

open Finset Graph TotalColoring.Host Restriction Inputs Prepare
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    {μ d N p t : ℕ} {θ : ℝ} {C : Grouping P J} {Q : G.PadGraphs C.pads N d}

theorem blank_empty [DecidableEq (G.padHost C.pads Q).EdgeType]
    (M : Finset (G.padHost C.pads Q).EdgeType) (i : C.K) (b : G.PadBlank C.pads N d i) :
    ((G.padHost C.pads Q).star (M \ G.virt C.pads Q)
      (G.padEmbed C.pads N d i (.inl (.inr (.inr b))))).card = 0 := by
  apply Nat.eq_zero_of_le_zero
  have zero := G.nonvirtual_long C.pads i (.inr (.inr b) : G.PadLong C.pads N d i)
  refine le_trans (card_le_card ?_) ((G.virt_compl_card C.pads Q
    (G.padEmbed C.pads N d i (.inl (.inr (.inr b))))).trans zero).le
  intro e he
  simp only [Graph.mem_star,mem_sdiff] at he ⊢
  exact ⟨⟨mem_univ _,he.1.2⟩,he.2⟩

omit [Fintype V] in
private theorem sum_long (C : Grouping P J) (G : Graph V E) (N d : ℕ) (i : C.K)
    (w : G.PadVertex C.pads N d → ℝ)
    (zero : ∀ b : G.PadBlank C.pads N d i,
      w (G.padEmbed C.pads N d i (.inl (.inr (.inr b)))) = 0) :
    (∑ u : G.PadLong C.pads N d i, w (G.padEmbed C.pads N d i (.inl u))) =
      (∑ x ∈ P.part i.val, w (.inl x)) + ∑ x ∈ Stage.ports G C.pads N d i, w x := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Stage.ports,sum_map]
  simp only [zero,sum_const_zero,add_zero]
  exact congrArg (· + ∑ x, w (Stage.portMap G C.pads N d i x))
    (sum_attach (P.part i.val) (fun x => w (.inl x)))

variable [DecidableEq V] {B : Packing C G μ d θ}

private theorem sum_left (B : Packing C G μ d θ) (N : ℕ) (i : C.K)
    (w : B.Point (C.Aux G N d) → ℝ) :
    (∑ x ∈ left B N i, w x) = ∑ u : G.PadLong C.pads N d i, w (padMap B N i (.inl u)) := by
  rw [left,padSide,sum_map,sum_filter,Fintype.sum_sum_type]
  simp

variable [Fintype J] {degree : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType] (R : Setup B (C.support G Q degree) p)
    (virt : R.W = G.virt C.pads Q) (M : Fin t → Finset ↥(G.activePad P C.K C.opp Q))

include virt in
theorem long_star (c : Fin t) (i : C.K) (u : G.PadLong C.pads N d i) :
    (((C.support G Q degree).graph B).star (M c \ R.frame.virtual) (padMap B N i (.inl u))).card =
      ((G.padHost C.pads Q).star (lifts M c \ G.virt C.pads Q)
        (G.padEmbed C.pads N d i (.inl u))).card := by
  have out := ((C.pad_inner G (G.padEmbed C.pads N d i (.inl u))).mp ((inner_univ_iff _ _).mpr ⟨i,.inl u,rfl⟩)).1
  have eq := push_star (G.padHost C.pads Q) _ B.project ((C.support G Q degree).no_loop B)
    M R.W (G.padEmbed C.pads N d i (.inl u)) (B.isolated out) c
  rw [← virt]
  exact eq

include virt in
theorem split_hits (i : C.K) :
    hits ((C.support G Q degree).graph B) (fun c => M c \ R.frame.virtual) (left B N i) =
      boundaryHits C G Q M i + portHits C G Q (lifts M) i := by
  unfold boundaryHits portHits hits
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_left]
  simp_rw [long_star R virt M c i]
  let w := fun x => (((G.padHost C.pads Q).star (lifts M c \ G.virt C.pads Q) x).card:ℝ)
  have zero (b : G.PadBlank C.pads N d i) :
      w (G.padEmbed C.pads N d i (.inl (.inr (.inr b)))) = 0 :=
    Nat.cast_eq_zero.mpr (blank_empty (Q := Q) (lifts M c) i b)
  rw [sum_long C G N d i w zero]
  apply congrArg (· + ∑ x ∈ Stage.ports G C.pads N d i, w x)
  exact sum_congr rfl fun x _ => congrArg Nat.cast (original_star C G Q M c x)

end
end MultiTotal.Accounting
