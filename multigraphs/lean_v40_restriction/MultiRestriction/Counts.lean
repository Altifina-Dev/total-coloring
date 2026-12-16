import MultiRestriction.Tests
import MultiRestriction.FirstLoss
import MultiEntry.Pair
import MultiCopies.Join

/-! First remove the unused names of the outer layer. The virtual
incidences in the chosen copy are retained, and only the joining
edges between the two initial copies are discarded. -/

namespace MultiTotal.Restriction

open Finset Division Division.Frame Layers TotalColoring.Split Iteration Projection
open scoped Classical
noncomputable section

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    {t s : ℕ} {δ : ℝ}
    {B : Type} {J' : Graph (Unit × Bool × V) B} {idx : V → Option (Fin p)}
    {real : B → Prop} {lab : (Unit × Bool × V) → B → Fin p → Bool} {virt : Finset B}
    {U : Finset ((Bool × E) ⊕ V)} {W : Finset V}
    {R : Fin t → Finset ((Unit × ((Bool × E) ⊕ V)) ⊕ B)}
    {D : Fin t → Finset ((Unit × Bool × V) × (Unit × Bool × V))}
    {F : Fin t → Finset (V × V)}

def old {X B : Type} (M : Fin t → Finset ((Unit × ((Bool × X) ⊕ V)) ⊕ B))
    (k : Bool) (c : Fin t) := edgeSlice (edgeSlice (M c) ()) k

def privatePairs (D : Fin t → Finset ((Unit × Bool × V) × (Unit × Bool × V)))
    (k : Bool) (c : Fin t) := pairSlice (pairSlice (D c) ()) k

omit [Fintype V] [DecidableEq V] in
theorem right_dis (d : Pairwise fun i j => Disjoint (R i) (R j)) :
    Pairwise fun i j => Disjoint (R i).toRight (R j).toRight :=
  fun _ _ ne => disjoint_left.mpr fun _ x y =>
    disjoint_left.mp (d ne) (mem_toRight.mp x) (mem_toRight.mp y)

theorem slice_dis {X Y K : Type} {M : Fin t → Finset ((K × X) ⊕ Y)}
    (d : Pairwise fun i j => Disjoint (M i) (M j)) (k : K) :
    Pairwise fun i j => Disjoint (edgeSlice (M i) k) (edgeSlice (M j) k) :=
  fun _ _ ne => disjoint_left.mpr fun _ x y =>
    disjoint_left.mp (d ne) ((mem_edgeSlice _ _ _).mp x) ((mem_edgeSlice _ _ _).mp y)

variable [Fintype B] [DecidableEq ((Unit × ((Bool × E) ⊕ V)) ⊕ B)]
    (h : Pack (frame (enlarge T (Entry.pair V) idx) J' real lab virt)
      (copies Unit B U) (vertical _ univ) R D)
    (k : Bool)
    (keep : ∀ c x, (pairStar (F c) x).card = (J'.star (R c).toRight ((),k,x)).card)

include h

theorem outer_subset (c : Fin t) : edgeSlice (R c) () ⊆ U := by
  intro e he
  have hit := h.subset c ((mem_edgeSlice _ _ _).mp he)
  simpa only [mem_union,inl_mem_copies,inl_notMem_vertical,or_false] using hit

theorem private_valid (c : Fin t) (x y : V) (hxy : (x,y) ∈ privatePairs D k c) :
    ValidPair T x y :=
  pairSlice_valid (pairSlice_valid (h.pairs c) ()) k x y hxy

include keep

theorem count_degrees (c : Fin t) (x : V) :
    (G.star (old R k c) x).card + (pairStar (privatePairs D k c) x).card +
      (pairStar (F c) x).card ≤ 1 := by
  have lim := h.degree c ((),k,x)
  rw [star_slice_eq] at lim
  unfold privatePairs old
  rw [pairSlice_star (pairSlice_valid (h.pairs c) ()),pairSlice_star (h.pairs c),keep]
  have low := join_degree G (edgeSlice (R c) ()) k x
  omega

theorem change [Fintype E] (sub : U ⊆ active Bool univ W) (Y : Finset V) :
    let u := missing (graph (graph G (Entry.pair V)) J') R D ((Y.map (put k)).map (put ()))
    0 ≤ misses G (old R k) (privatePairs D k) F Y - u ∧
      misses G (old R k) (privatePairs D k) F Y - u ≤ (W ∩ Y).card := by
  intro u
  have eq : misses G (old R k) (privatePairs D k) F Y - u =
      ∑ c, ∑ x ∈ Y, ((((graph G (Entry.pair V)).star (edgeSlice (R c) ()) (k,x)).card:ℝ) -
        (G.star (old R k c) x).card) := by
    simp only [u,misses,missing,sum_map,put_apply]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold privatePairs
    rw [pairSlice_star (pairSlice_valid (h.pairs c) ()),pairSlice_star (h.pairs c),keep,
      star_slice_eq (graph G (Entry.pair V)) J',Nat.cast_add]
    ring
  rw [eq]
  exact join_loss G _ (slice_dis h.disjoint ()) (fun c => (outer_subset h c).trans sub) k Y

end
end MultiTotal.Restriction
