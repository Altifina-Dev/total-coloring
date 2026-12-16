import MultiComparison.Trace

/-! Expanding the representatives of whole groups preserves parity.
The exterior fibers are singletons and a whole representative set
has an original fiber of its prescribed size. -/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer
open scoped Classical
noncomputable section

variable {V E J C U B : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    [Fintype U] (H : Graph U B)


variable {T H} {c : C} {I : Finset J} {X : Finset V}

theorem out_region (r : Region (T.copies T.A T.D) I X) : X ⊆ (P.X ∪ P.W) \ T.pad :=
  fun _ hx => mem_sdiff.mpr ⟨r.regular hx,disjoint_left.mp r.outside hx⟩

theorem apart (r : Region (T.copies T.A T.D) I X) :
    Disjoint ((T.layer T.A T.D).reps I) X := by
  apply disjoint_left.mpr
  intro x hx ex
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact ((T.groups (F := T.A) (k := T.D)).regular x).mp (r.regular ex) i hi

omit [DecidableEq E] in
theorem distinct (T : Frame P C) (I : Finset J) :
    (↑I : Set J).PairwiseDisjoint (T.layer T.A T.D).B := by
  intro i _ j _ ne
  exact disjoint_left.mpr fun x a b =>
    ne ((T.groups (F := T.A) (k := T.D)).unique i j x a b)

namespace Trace

variable (Z : T.Trace H c)

def Same (T : Frame P C) (I : Finset J) (X : Finset V) (c : C) : Prop :=
  ∀ x ∈ (T.layer T.A T.D).reps I ∪ X, T.tag x = c

theorem exterior_card (r : Region (T.copies T.A T.D) I X) (same : Same T I X c) :
    (originalSet Z.vertex X).card = X.card := by
  apply card_bij (fun u _ => Z.vertex u)
  · exact fun _ h => mem_originalSet.mp h
  · intro a ha b _ e
    have ax := mem_originalSet.mp ha
    obtain ⟨u,_,uniq⟩ := Z.exterior _ (out_region r ax) (same _ (mem_union_right _ ax))
    exact (uniq a rfl).trans (uniq b e.symm).symm
  · intro x hx
    obtain ⟨u,hu,_⟩ := Z.exterior x (out_region r hx) (same _ (mem_union_right _ hx))
    exact ⟨u,mem_originalSet.mpr (hu.symm ▸ hx),hu⟩

variable [DecidableEq U]

omit [DecidableEq E] in
theorem body_card (same : Same T I X c) :
    (originalSet Z.vertex ((T.layer T.A T.D).reps I)).card = ∑ i ∈ I, T.size i := by
  let f (i : J) := originalSet Z.vertex ((T.layer T.A T.D).B i)
  have eq : originalSet Z.vertex ((T.layer T.A T.D).reps I) = I.biUnion f := by
    ext x
    simp [reps,f]
  have dis : (I : Set J).PairwiseDisjoint f := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x a b
    exact disjoint_left.mp (distinct T I hi hj ne) (mem_originalSet.mp a) (mem_originalSet.mp b)
  rw [eq,card_biUnion dis]
  refine sum_congr rfl fun i hi => Z.body i ?_
  exact fun x hx => same _ (mem_union_left _ (mem_biUnion.mpr ⟨i,hi,hx⟩))

omit [DecidableEq E] in
theorem split (I : Finset J) (X : Finset V) :
    Z.expand I X =
      originalSet Z.vertex ((T.layer T.A T.D).reps I) ∪ originalSet Z.vertex X := by
  ext u
  simp only [expand,mem_originalSet,mem_union]

theorem card (r : Region (T.copies T.A T.D) I X) (same : Same T I X c) :
    (Z.expand I X).card = X.card + ∑ i ∈ I, T.size i := by
  have dis : Disjoint (originalSet Z.vertex ((T.layer T.A T.D).reps I))
      (originalSet Z.vertex X) := disjoint_left.mpr fun _ a b =>
    disjoint_left.mp (apart r) (mem_originalSet.mp a) (mem_originalSet.mp b)
  rw [Z.split,card_union_of_disjoint dis,Z.exterior_card r same,Z.body_card same,add_comm]

private theorem sums (f g : J → ℕ) (h : ∀ i, f i % 2 = g i % 2) (I : Finset J) :
    (∑ i ∈ I, f i) % 2 = (∑ i ∈ I, g i) % 2 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi,Nat.add_mod,Nat.add_mod (g i),h,ih]

theorem odd (r : Region (T.copies T.A T.D) I X) (same : Same T I X c)
    (parity : ∀ i, ((T.layer T.A T.D).B i).card % 2 = T.size i % 2)
    (h : Odd ((T.layer T.A T.D).reps I ∪ X).card) : Odd (Z.expand I X).card := by
  rw [card_union_of_disjoint (apart r),reps,card_biUnion (distinct T I)] at h
  have eq := sums (fun i => ((T.layer T.A T.D).B i).card) T.size parity I
  rw [Z.card r same,Nat.odd_iff]
  rw [Nat.odd_iff] at h
  omega

end Trace

end
end MultiTotal.Division.Frame
