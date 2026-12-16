import MultiProjection.Raw
import MultiProjection.Splice
import MultiProjection.Tail

/-! Prepend a batch to the projected tail. The batch uses no
available slots, and the tail excludes all names in the batch.
The two discrepancy estimates account for the restoration once. -/

namespace MultiTotal.Projection

open Finset Division Division.Frame TotalColoring.Split Iteration
open scoped Classical

variable {q t s : ℕ}

private theorem centered_add (sub : q ≤ t) {a b c u v : ℝ}
    (first : |a-q*c| ≤ u) (last : |b-((t-q:ℕ):ℝ)*c| ≤ v) :
    |a+b-t*c| ≤ u+v := by
  rw [Nat.cast_sub sub] at last
  rw [show a+b-(t:ℝ)*c = (a-q*c)+(b-((t:ℝ)-q)*c) by ring]
  exact (abs_add_le _ _).trans (add_le_add first last)

private theorem sides_add (sub : q ≤ t) {a b c d m n u v : ℝ}
    (first : |(a-q*m)-(c-q*n)| ≤ u)
    (last : |(b-((t-q:ℕ):ℝ)*m)-(d-((t-q:ℕ):ℝ)*n)| ≤ v) :
    |(a+b-t*m)-(c+d-t*n)| ≤ u+v := by
  rw [Nat.cast_sub sub] at last
  rw [show (a+b-(t:ℝ)*m)-(c+d-t*n) =
    ((a-q*m)-(c-q*n))+((b-((t:ℝ)-q)*m)-(d-((t:ℝ)-q)*n)) by ring]
  exact (abs_add_le _ _).trans (add_le_add first last)

private theorem gap_add (sub : q ≤ t) {a b c d m u : ℝ}
    (first : |a-c| ≤ q*m+u) (last : |b-d| ≤ ((t-q:ℕ):ℝ)*m+s*u) :
    |a+b-(c+d)| ≤ t*m+((s+1:ℕ):ℝ)*u := by
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add first last).trans_eq (by
    rw [Nat.cast_sub sub,Nat.cast_add,Nat.cast_one]
    ring))

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}

theorem splice_missing [DecidableEq V] (G : Graph V E) (sub : q ≤ t) (f : Fin q → Finset E)
    (m : Fin (t-q) → Finset E) (u : Fin q → Finset (V × V))
    (v : Fin (t-q) → Finset (V × V)) (Y : Finset V) :
    missing G (splice sub f m) (splice sub u v) Y = missing G f u Y + missing G m v Y :=
  splice_sum sub f m u v (fun F D => ∑ y ∈ Y,
    (1 - ((G.star F y).card:ℝ) - (pairStar D y).card))

theorem splice_used [DecidableEq E] (G : Graph V E) (sub : q ≤ t) (f : Fin q → Finset E)
    (m : Fin (t-q) → Finset E) (S : Finset E) (y : V) :
    used G (splice sub f m) S y = used G f S y + used G m S y :=
  splice_sum sub f m f m (fun F _ => ((G.star (F ∩ S) y).card:ℝ))

variable [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A S : Finset E}
    {N j k a : ℕ} {b η δ : ℝ} [Fintype E] [Fintype J] [DecidableEq J] [Fintype I]

private theorem pack_join (sub : q ≤ t) (x : Batch T A L Z H N j q k b)
    (dis : Disjoint A S) {M : Fin (t-q) → Finset E} {D : Fin (t-q) → Finset (V × V)}
    (tail : Pack T (A \ univ.biUnion x.sel.kept) S M D) :
    Pack T A S (splice sub x.sel.kept M) (splice sub (pairs x.sel) D) := by
  have first := first_pack x S
  refine ⟨?_,splice_dis sub first.disjoint tail.disjoint ?_,?_,?_⟩
  · intro c
    obtain ⟨i | i,rfl⟩ := (joinIndex sub).surjective c
    · rw [splice_left]
      exact first.subset i
    · rw [splice_right]
      exact (tail.subset i).trans (union_subset_union sdiff_subset (Subset.refl _))
  · intro i j
    refine disjoint_left.mpr fun e hi hj => ?_
    rcases mem_union.mp (tail.subset j hj) with old | slot
    · exact (mem_sdiff.mp old).2 (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)
    · exact disjoint_left.mp dis (x.supply.sub i ((x.sel.good i).1 hi)) slot
  · exact splice_all sub x.sel.kept M (pairs x.sel) D
      (P := fun B Y => ∀ y, (G.star B y).card + (pairStar Y y).card ≤ 1) first.degree tail.degree
  · exact splice_all sub x.sel.kept M (pairs x.sel) D
      (P := fun _ Y => ∀ y z, (y,z) ∈ Y → ValidPair T y z) first.pairs tail.pairs

theorem combine (sub : q ≤ t) (x : Batch T A L Z H N j q k b)
    (gr : T.Ground j b η) (h : Regular P L Z H T.D N a) (dis : Disjoint A S)
    {M : Fin (t-q) → Finset E} {D : Fin (t-q) → Finset (V × V)}
    (tail : Tail T L Z w H (A \ univ.biUnion x.sel.kept) S N s q b η δ M D) :
    Result T L Z w H A S N (s+1) b η δ (splice sub x.sel.kept M) (splice sub (pairs x.sel) D) := by
  refine ⟨pack_join sub x dis tail.pack,?_,?_,?_,?_,?_⟩
  · intro y
    rw [splice_used,first_slots x dis,zero_add]
    exact tail.slots y
  · intro Y hy
    rw [splice_missing]
    exact (centered_add sub (first_regular x h Y hy) (tail.regular Y hy)).trans_eq
      ((add_assoc _ _ _).symm.trans (regular_add sub))
  · intro i
    rw [splice_missing,splice_missing]
    exact (sides_add sub (first_side x h i) (tail.side i)).trans_eq
      ((add_assoc _ _ _).symm.trans (side_add sub))
  · intro i
    rw [splice_missing,splice_missing,add_add_add_comm]
    exact mass_add sub (first_total x i) (tail.total i)
  · intro i ne
    rw [splice_missing,splice_missing]
    exact gap_add sub (first_gap x gr i ne) (tail.gap i ne)

end MultiTotal.Projection
