import MultiTransition.Connected
import MultiRounding.Usage

/-! Test the actual edge names on cuts of short joined cell sets.
A reader sees an incident edge and a cell at one of its endpoints.
The polynomial count of joined sets through one cell thus bounds
the number of tests read at any vertex. -/

namespace MultiTotal.Transition

open Finset Division
open scoped Classical
noncomputable section

variable {V E J : Type} {G : Graph V E} {p : ℕ} [Fintype J] [DecidableEq J]
  (P : Plan G J p) [DecidableEq E] (A : Finset E) (j : ℕ) {d : ℕ}

private def shortSets : Finset (Finset J) :=
  univ.filter fun I : Finset J => I.Nonempty ∧ I.card ≤ j ∧ Joined P I

def cutTests : Finset (Finset E) :=
  (shortSets P j).image (boundary P A)

theorem cutTests_mem (I : Finset J) (ne : I.Nonempty) (short : I.card ≤ j)
    (joined : Joined P I) : boundary P A I ∈ cutTests P A j :=
  mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,ne,short,joined⟩)

omit [Fintype J] [DecidableEq J] [DecidableEq E] in
private theorem touches {I : Finset J} {e : E} (he : e ∈ boundary P A I) :
    e ∈ A ∧ (meets P I (G.a e) ∨ meets P I (G.b e)) := by
  obtain ⟨ha,_,cross⟩ := mem_filter.mp he
  exact ⟨ha,by tauto⟩

variable [Fintype V]

theorem cutTests_limit (big : 2 ≤ d)
    (size : ∀ i, (univ.filter fun x => P.cell x = some i).card ≤ d^3)
    (cap : ∀ x, (G.star A x).card ≤ d) (jd : j ≤ d)
    (R : Finset E) (hr : R ∈ cutTests P A j) : R.card ≤ d^(6*j*j+j+10) := by
  obtain ⟨I,hI,rfl⟩ := mem_image.mp hr
  have short : I.card ≤ j := (mem_filter.mp hI).2.2.1
  let names (i : J) := (univ.filter fun x => P.cell x = some i).biUnion (G.star A)
  have incl : boundary P A I ⊆ I.biUnion names := by
    intro e he
    obtain ⟨ha,ends⟩ := touches P A he
    have put (y : V) (hy : meets P I y) (inc : G.Inc y e) : e ∈ I.biUnion names := by
      obtain ⟨i,hi,cell⟩ := hy
      exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr
        ⟨y,mem_filter.mpr ⟨mem_univ _,cell⟩,G.mem_star.mpr ⟨ha,inc⟩⟩⟩
    exact ends.elim (fun h => put _ h (Or.inl rfl)) (fun h => put _ h (Or.inr rfl))
  have one (i : J) : (names i).card ≤ d^4 := by
    refine card_biUnion_le.trans ((sum_le_sum (fun x _ => cap x)).trans ?_)
    rw [sum_const,smul_eq_mul,pow_succ d 3]
    exact Nat.mul_le_mul_right _ (size i)
  refine (card_le_card incl).trans (card_biUnion_le.trans
    ((sum_le_sum (fun i _ => one i)).trans ?_))
  rw [sum_const,smul_eq_mul,mul_comm]
  exact (Nat.mul_le_mul_left (d^4) (short.trans jd)).trans
    ((pow_succ d 4).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))

private def byVertex (x : V) : Finset (Finset E) :=
  ((shortSets P j).filter fun I => meets P I x).image (boundary P A)

variable [Fintype E]

private theorem byVertex_card (big : 2 ≤ d)
    (size : ∀ i, (univ.filter fun x => P.cell x = some i).card ≤ d^3)
    (deg : ∀ i x, P.cell x = some i → G.deg x ≤ 2*d) (x : V) :
    (byVertex P A j x).card ≤ d^(6*j*j+j) := by
  unfold byVertex
  apply card_image_le.trans
  cases eq : P.cell x with
  | none => simp [meets,eq]
  | some i =>
    have ok : ∀ I ∈ shortSets P j, I.card ≤ j ∧ Joined P I :=
      fun I hI => (mem_filter.mp hI).2.2
    refine (card_le_card ?_).trans (joined_load P big size deg j _ ok i)
    intro I hI
    obtain ⟨hit,l,hl,el⟩ := mem_filter.mp hI
    exact mem_filter.mpr ⟨hit,Option.some.inj (el.symm.trans eq) ▸ hl⟩

variable [DecidableEq V]

theorem cutTests_more (big : 2 ≤ d)
    (size : ∀ i, (univ.filter fun x => P.cell x = some i).card ≤ d^3)
    (deg : ∀ i x, P.cell x = some i → G.deg x ≤ 2*d)
    (cap : ∀ x, (G.star A x).card ≤ d) (x : V) :
    ((cutTests P A j).filter fun R => x ∈ Rounding.scope G R).card ≤ d^(6*j*j+j+10) := by
  let seen (e : E) := byVertex P A j (G.a e) ∪ byVertex P A j (G.b e)
  have incl : ((cutTests P A j).filter fun R => x ∈ Rounding.scope G R) ⊆
      (G.star A x).biUnion seen := by
    intro R hr
    obtain ⟨hit,read⟩ := mem_filter.mp hr
    obtain ⟨I,hI,rfl⟩ := mem_image.mp hit
    obtain ⟨e,he,hx⟩ := mem_image.mp read
    obtain ⟨ha,ends⟩ := touches P A he
    have found (y : V) (h : meets P I y) : boundary P A I ∈ byVertex P A j y :=
      mem_image_of_mem _ (mem_filter.mpr ⟨hI,h⟩)
    exact mem_biUnion.mpr ⟨e,G.mem_star.mpr ⟨ha,Or.inl hx⟩,
      mem_union.mpr (ends.imp (found _) (found _))⟩
  have one (e : E) : (seen e).card ≤ d^(6*j*j+j+1) := by
    have each := byVertex_card P A j big size deg
    refine (card_union_le _ _).trans ((Nat.add_le_add (each _) (each _)).trans ?_)
    rw [pow_succ d (6*j*j+j),← mul_two]
    exact Nat.mul_le_mul_left _ big
  refine (card_le_card incl).trans (card_biUnion_le.trans
    ((sum_le_sum (fun e _ => one e)).trans ?_))
  rw [sum_const,smul_eq_mul,mul_comm]
  exact (Nat.mul_le_mul_left _ (cap x)).trans
    ((pow_succ d (6*j*j+j+1)).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))

theorem cutTests_bounds (big : 2 ≤ d)
    (size : ∀ i, (univ.filter fun x => P.cell x = some i).card ≤ d^3)
    (deg : ∀ i x, P.cell x = some i → G.deg x ≤ 2*d)
    (cap : ∀ x, (G.star A x).card ≤ d) (jd : j ≤ d) :
    (∀ x, ((cutTests P A j).filter fun R => x ∈ Rounding.scope G R).card ≤ d^(6*j*j+j+10)) ∧
    ∀ R ∈ cutTests P A j, R.card ≤ d^(6*j*j+j+10) :=
  ⟨cutTests_more P A j big size deg cap,cutTests_limit P A j big size cap jd⟩

end
end MultiTotal.Transition
