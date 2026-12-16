import MultiBalance.StripData
import MultiTotalNext.PadShore

/-!
## Boundary totals and the paired family for balancing

The old names used at any original vertex are distinct across the colors.
Their total is bounded by the degree left after deleting the retained edges.
To form a family indexed by sets, check that opposite parts agree whenever
the original sets agree. The only possible duplicate is the empty set.
-/

namespace MultiTotal.Stage

open Finset Graph Protect TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {N d r : ℕ} (Q : G.PadGraphs P N d)
    (C : Finset (G.padHost P Q).EdgeType) (J : SimpleGraph (G.PadVertex P N d))
    [DecidableRel J.Adj] (U : Fin r → Finset (↥C ⊕ J.edgeSet))

theorem total_boundary_le (dis : Pairwise fun i j => Disjoint (U i) (U j)) (i : I) :
    (∑ j, boundaryCount G P Q C J U i j) ≤ G.partLoad P i := by
  let H := onHost G P Q C J
  unfold boundaryCount
  rw [sum_comm]
  refine le_trans ?_ (sum_attach (P.part i) (fun x => (G.star (G.keptEdges P) x).card)).le
  apply sum_le_sum
  intro x _
  let S := fun j => H.star (usedBase G P Q C J U j) (.inl x.val)
  have sub (j) : S j ⊆ U j := (filter_subset _ _).trans inter_subset_left
  have pair : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint S :=
    fun j _ k _ ne => (dis ne).mono (sub j) (sub k)
  change (∑ j, (S j).card) ≤ _
  rw [← card_biUnion pair]
  have inBase : univ.biUnion S ⊆ H.star (baseNames G P Q C J) (.inl x.val) := by
    intro e he
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
    obtain ⟨old,hit⟩ := H.mem_star.mp hj
    exact H.mem_star.mpr ⟨(mem_inter.mp old).2,hit⟩
  have bound := base_degree G P Q C J (baseNames G P Q C J)
    (fun _ he => (base_mem G P Q C J).mp he) (.inl x.val)
  exact ((card_le_card inBase).trans bound).trans_eq
    (G.nonvirtual_long P (N := N) (d := d) i (.inl x))

private theorem paired_family {W K : Type} [Fintype K] (T : Parts K W) (L : Finset W)
    (empty : ∀ i, T.part i = ∅ → T.part (T.opposite i) = ∅)
    (outside : ∀ i, T.opposite i ≠ i → ∀ x ∈ L, x ∉ T.part i) :
    ∃ F : PairedParts W,
      (∀ i, T.opposite i ≠ i → T.part i ∈ F.parts ∧ F.mate (T.part i) = T.part (T.opposite i)) ∧
      ∀ x ∈ L, ∀ S ∈ F.blocks, x ∉ S := by
  have respect {i j} (eq : T.part i = T.part j) :
      T.part (T.opposite i) = T.part (T.opposite j) := by
    by_cases h : i = j
    · rw [h]
    have hi : T.part i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact disjoint_left.mp (T.disjoint i j h) hx (eq ▸ hx)
    rw [empty i hi, empty j (eq.symm.trans hi)]
  let A := (univ.filter fun i => T.opposite i ≠ i).image T.part
  have mem (S) : S ∈ A ↔ ∃ i, T.opposite i ≠ i ∧ T.part i = S := by simp [A]
  let mate := fun S => if h : S ∈ A then T.part (T.opposite ((mem S).mp h).choose) else ∅
  have act (i) (hi : T.opposite i ≠ i) :
      T.part i ∈ A ∧ mate (T.part i) = T.part (T.opposite i) := by
    have h := (mem (T.part i)).mpr ⟨i,hi,rfl⟩
    refine ⟨h,?_⟩
    dsimp only [mate]
    rw [dite_eq_left h]
    exact respect ((mem (T.part i)).mp h).choose_spec.2
  have flip (i) (hi : T.opposite i ≠ i) : T.opposite (T.opposite i) ≠ T.opposite i := by
    rw [T.inv]
    exact hi.symm
  have disjoint : ∀ S ∈ A, ∀ R ∈ A, S ≠ R → Disjoint S R := by
    intro S hs R hr ne
    obtain ⟨i,_,rfl⟩ := (mem S).mp hs
    obtain ⟨j,_,rfl⟩ := (mem R).mp hr
    exact T.disjoint i j (fun eq => ne (congrArg T.part eq))
  have closed : ∀ S ∈ A, mate S ∈ A := by
    intro S hs
    obtain ⟨i,hi,rfl⟩ := (mem S).mp hs
    rw [(act i hi).2]
    exact (act _ (flip i hi)).1
  have inv : ∀ S ∈ A, mate (mate S) = S := by
    intro S hs
    obtain ⟨i,hi,rfl⟩ := (mem S).mp hs
    rw [(act i hi).2,(act _ (flip i hi)).2,T.inv]
  refine ⟨⟨A,disjoint,mate,closed,inv⟩,act,?_⟩
  intro x hx S hs
  obtain ⟨R,hr,rfl⟩ := mem_image.mp hs
  have out (B) (hb : B ∈ A) : x ∉ B := by
    obtain ⟨i,hi,rfl⟩ := (mem B).mp hb
    exact outside i hi x hx
  exact fun h => (mem_union.mp h).elim (out R hr) (out _ (closed R hr))

theorem parts_family (N d : ℕ) (bounds : G.PadBounds P N d) :
    ∃ F : PairedParts (G.PadVertex P N d),
      (∀ i, P.opposite i ≠ i → (P.part i).map Function.Embedding.inl ∈ F.parts ∧
        F.mate ((P.part i).map Function.Embedding.inl) =
          (P.part (P.opposite i)).map Function.Embedding.inl) ∧
      ∀ x ∈ live G P N d, ∀ S ∈ F.blocks, x ∉ S := by
  apply paired_family (G.hostSides P (N := N) (d := d)) (live G P N d)
  · intro i hi
    simp only [hostSides,map_eq_empty] at hi ⊢
    apply eq_empty_of_forall_notMem
    intro x hx
    have pos : 0 < d := by
      by_contra! h
      have size := bounds.size (P.opposite i)
      rw [show d = 0 by omega,mul_zero] at size
      exact (card_pos.mpr ⟨x,hx⟩).not_ge size
    have none : G.retainedPart P (P.opposite i) = ∅ := by
      rw [G.retained_opposite]
      simp [retainedPart, hi]
    have deg := bounds.degree _ x hx
    rw [none,Graph.star,filter_empty,card_empty,Nat.cast_zero] at deg
    have dp : 0 < (d : ℝ) := Nat.cast_pos.mpr pos
    linarith only [deg, dp]
  · intro i hi x hx hit
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hit
    exact hi ((mem_live G P).mp hx i ((block_pad G P _ _).mpr (block_original G P N d hv)))

end
end MultiTotal.Stage
