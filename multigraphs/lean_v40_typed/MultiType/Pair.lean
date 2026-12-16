import MultiType.PairSide

/-!
# Vertex coloring on a bipartite core of prescribed type

The only common colors of the two sides are assigned to the given
nonedges. The multiplicities record one copy on each side per pair,
in addition to the designated and extra slots.
-/

namespace MultiTotal.Typed

open Finset
open scoped Classical

variable {V C : Type} [DecidableEq V] [DecidableEq C] [Fintype C]
    {d t g N : ℕ} {α : ℝ} {s : C → ℤ} {F H : Finset C} {X Y : C → ℕ}

omit [DecidableEq V] in
private theorem separate {G : SimpleGraph V} {bad : V → Finset C} {A B : Finset V}
    {a : Fin t ↪ ↥A} {b : Fin t ↪ ↥B} {w : Fin t → C}
    {T U : Finset C} {f k : V → C} {u v : C → ℕ}
    (l : Pair.Side G bad A a w X T N f u) (r : Pair.Side G bad B b w Y U N k v)
    (apart : ∀ c, X c = 0 ∨ Y c = 0)
    (nonedge : ∀ i, ¬ G.Adj (a i).val (b i).val)
    (inj : Function.Injective w) (zero : ∀ i, X (w i) = 0 ∧ Y (w i) = 0)
    (dis : Disjoint T U) (fresh : ∀ c ∈ T ∪ U, X c = 0 ∧ Y c = 0)
    (unused : ∀ i, w i ∉ T ∪ U) :
    ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → f x ≠ k y := by
  intro x hx y hy adj same
  have right := r.source y hy
  rw [← same] at right
  rcases l.source x hx with left | ⟨i,hi,eq⟩ | left
  · rcases right with positive | ⟨i,_,eq⟩ | mem
    · exact (apart _).elim left.ne' positive.ne'
    · exact left.ne' (eq.symm ▸ (zero i).1)
    · exact left.ne' (fresh _ (mem_union_right _ mem)).1
  · rw [eq] at right
    rcases right with positive | ⟨j,hj,e⟩ | mem
    · exact positive.ne' (zero i).2
    · have ij := inj e
      subst j
      exact nonedge i (by rwa [hi,hj])
    · exact unused i (mem_union_right _ mem)
  · rcases right with positive | ⟨i,_,eq⟩ | mem
    · exact positive.ne' (fresh _ (mem_union_left _ left)).2
    · exact unused i (mem_union_left _ (eq ▸ left))
    · exact disjoint_left.mp dis left mem

set_option maxHeartbeats 1500000 in
theorem pair_labels (G : SimpleGraph V) [DecidableRel G.Adj]
    (bad : V → Finset C) (A B : Finset V)
    (sel : Designation s F H A.card B.card g X Y t)
    (cap : ∀ c, (s c).natAbs ≤ g)
    (left : PairInput G bad A X d t g N α) (right : PairInput G bad B Y d t g N α)
    (apart : Disjoint A B) (a : Fin t ↪ ↥A) (b : Fin t ↪ ↥B)
    (nonedge : ∀ i, ¬ G.Adj (a i).val (b i).val)
    (card : Fintype.card C = d+2) (an : 0 ≤ α)
    (pairRoom : (Fintype.card C:ℝ)/2 + 1 + t + 4*α*d < Fintype.card C)
    (palette : (Fintype.card C:ℝ)/2 + 1 + t + 2*((d/6:ℕ):ℝ) ≤ Fintype.card C)
    (fillRoom : 2*α*d + α*d + (d:ℝ)/40 < ((d/6:ℕ):ℝ)) :
    ∃ (f : V → C) (W u v : C → ℕ), PairLabels G bad A B X Y t N f W u v := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w,inj,diff,freeA,freeB⟩ := Pair.pair_colors left right a b sel.colors pairRoom
  obtain ⟨T,U,ct,cu,dis,clear,unused⟩ := Pair.palettes w sel.colors palette
  have zero (c : C) (off : c ∉ selected X Y) : X c = 0 ∧ Y c = 0 := by
    simp only [selected,mem_filter,mem_univ,true_and] at off
    omega
  have ca (c) : X c ≤ g := by have := cap c; have := sel.left c; omega
  have cb (c) : Y c ≤ g := by have := cap c; have := sel.right c; omega
  obtain ⟨f,u,l⟩ := Pair.side left an ca a w inj freeA
    (fun i => (zero _ (diff i)).1) T ct (fun c hc => (zero _ (clear c (mem_union_left _ hc))).1)
    (fun i mem => unused i (mem_union_left _ mem)) fillRoom
  obtain ⟨k,v,r⟩ := Pair.side right an cb b w inj freeB
    (fun i => (zero _ (diff i)).2) U cu (fun c hc => (zero _ (clear c (mem_union_right _ hc))).2)
    (fun i mem => unused i (mem_union_right _ mem)) fillRoom
  have cross := separate l r sel.apart nonedge inj (fun i => zero _ (diff i)) dis
    (fun c hc => zero _ (clear c hc)) unused
  obtain ⟨q,ok,qa,qb⟩ := l.all.glue r.all apart cross
  refine ⟨q,Pair.copies w,u,v,ok.allowed,ok.proper,
    (l.all.same qa).count,(r.all.same qb).count,?_,Pair.copies_le inj,
    l.total,r.total,l.cap,r.cap⟩
  simpa [Pair.copies] using sum_card_fiberwise_eq_card_filter univ univ w

end MultiTotal.Typed
