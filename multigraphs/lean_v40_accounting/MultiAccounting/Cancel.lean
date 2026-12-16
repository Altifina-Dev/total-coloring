import MultiInputs.Paired
import MultiRestriction.Padding

/-! Every exchange on a paired block contributes one hit on each of
its two shores and none on any other block. This lets the cancellation
formula apply also to ordinary blocks. -/

namespace MultiTotal.Accounting

open Finset Graph TotalColoring.Host Inputs Restriction
open scoped Classical
noncomputable section

private theorem shore_pair {V I : Type} {L Z : I → Finset V}
    (ll : Pairwise fun i j => Disjoint (L i) (L j))
    (zz : Pairwise fun i j => Disjoint (Z i) (Z j))
    (lz : ∀ i j, Disjoint (L i) (Z j)) (i j : I) (x y : V)
    (hx : x ∈ L j) (hy : y ∈ Z j) :
    (x ∈ L i ↔ y ∈ Z i) ∧ (x ∈ Z i ↔ y ∈ L i) := by
  refine ⟨?_,iff_of_false (disjoint_left.mp (lz j i) hx) (disjoint_right.mp (lz i j) hy)⟩
  by_cases eq : j = i
  · subst j
    exact iff_of_true hx hy
  exact iff_of_false (disjoint_left.mp (ll eq) hx) (disjoint_left.mp (zz eq) hy)

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p t : ℕ} {θ : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}

theorem fresh (B : Packing C G μ d θ) (N : ℕ) (i : C.K)
    (x y : B.Point (C.Aux G N d)) (h : Switch.pair (longSide B N) (shortSide B N) x y) :
    (x ∈ left B N i ↔ y ∈ right B N i) ∧ (x ∈ right B N i ↔ y ∈ left B N i) := by
  obtain ⟨j,h⟩ := h
  have h' := shore_pair (sepL B N) (sepZ B N) (sep B N) i j.val
  rcases h with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · exact h' x y hx hy
  · obtain ⟨a,b⟩ := h' y x hy hx
    exact ⟨b.symm,a.symm⟩

variable [Fintype J] {degree : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q degree) p)
    {A : Finset ↥(G.activePad P C.K C.opp Q)}

theorem short_empty (virt : R.W = G.virt C.pads Q) (i : C.K)
    (x : B.Point (C.Aux G N d)) (hx : x ∈ right B N i) :
    ((C.support G Q degree).graph B).star (A \ R.frame.virtual) x = ∅ := by
  obtain ⟨v,hv,rfl⟩ := side_preimage B N i false x hx
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
  rcases u with u | z
  · cases (mem_filter.mp hu).2
  have out := ((C.pad_inner G (G.padEmbed C.pads N d i (.inr z))).mp
    ((inner_univ_iff _ _).mpr ⟨i,.inr z,rfl⟩)).1
  have ub := projected_star B (C.support G Q degree) R.W
    (G.padEmbed C.pads N d i (.inr z)) out
  have zero : ((G.padHost C.pads Q).star (univ \ R.W)
      (G.padEmbed C.pads N d i (.inr z))).card = 0 := by
    rw [virt,← G.nonvirtual_short C.pads i z]
    refine Eq.trans ?_ (G.virt_compl_card C.pads Q _)
    apply congrArg Finset.card
    ext e
    simp only [Graph.mem_star,mem_sdiff]
  apply card_eq_zero.mp
  refine Nat.eq_zero_of_le_zero (le_trans (card_le_card ?_) (ub.trans_eq zero))
  exact filter_subset_filter _ (sdiff_subset_sdiff (subset_univ A) (Subset.refl _))

variable {M : Fin t → Finset ↥(G.activePad P C.K C.opp Q)}
    {D F : Fin t → Finset (B.Point (C.Aux G N d) × B.Point (C.Aux G N d))}

theorem cancel (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (virt : R.W = G.virt C.pads Q)
    (fam : Family R.frame (longSide B N) (shortSide B N) A M D F) (i : C.K) :
    hits ((C.support G Q degree).graph B) (fun c => M c \ R.frame.virtual) (left B N i) =
      t*(((left B N i).card:ℝ)-(right B N i).card) -
        (misses ((C.support G Q degree).graph B) M D F (left B N i) -
          misses ((C.support G Q degree).graph B) M D F (right B N i)) := by
  have reg : R.frame.pad ⊆ R.plan.X ∪ R.plan.W := R.pad_sub.trans subset_union_left
  refine pad_tally fam (left B N i) (right B N i)
    ((left_pad B N i).trans reg) ((right_pad B N i).trans reg) ?_
    (short_empty R virt i) (fun j k => sep B N j.val k.val) (fresh B N i)
  intro e he off
  refine opp R virt pads i e (mem_univ _) ?_
  exact fun h => off (mem_sdiff.mpr ⟨he,(mem_sdiff.mp h).2⟩)

end
end MultiTotal.Accounting
