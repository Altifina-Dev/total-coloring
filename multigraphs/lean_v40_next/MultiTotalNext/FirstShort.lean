import MultiTotalNext.FirstAbsorb
import MultiTotalNext.FirstWalks

/-!
# Three-step walks after absorption

For tight and small cores the two intermediate vertices can both be required
to lie in the original parts. Every new endpoint qualified against an original
part, so it has enough choices even with this restriction.
-/

namespace MultiTotal

open Finset SimpleGraph TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] {G : Graph V E} {q d : ℕ}

namespace Graph

/-- Missing ordered pairs from A to B. The diagonal is omitted, so for A = B
this counts each missing unordered pair twice. -/
def gaps (G : Graph V E) [DecidableRel G.underlying.Adj] (A B : Finset V) : Finset (V × V) :=
  (A ×ˢ B).filter fun z => z.1 ≠ z.2 ∧ ¬ G.underlying.Adj z.1 z.2

end Graph

namespace RetainedCore

private theorem mem_across_bundle {x y : V} {e : E} :
    e ∈ G.bundle x y ↔ x ≠ y ∧ G.Inc x e ∧ G.Inc y e := by
  rw [Graph.bundle, mem_filter, and_iff_right (mem_univ _)]

variable (C : RetainedCore G q) {S T A B : Finset V}

private theorem across_adj (keep : C.edges = G.across S T) {x y : ↥C.vertices}
    (hx : x.val ∈ S) (hy : y.val ∈ T) (adj : G.underlying.Adj x.val y.val) :
    C.graph.support.Adj x y := by
  obtain ⟨ne, e, ex, ey⟩ := adj
  have he : e ∈ C.edges := by
    rw [keep]
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    grind [Graph.Inc]
  exact ⟨⟨e, he⟩, mem_across_bundle.mpr ⟨fun h => ne (congrArg Subtype.val h),
    (C.inc_iff _ _).mpr ex, (C.inc_iff _ _).mpr ey⟩⟩

private theorem product_bound {Z : Type} {U W : Finset V} {L : Finset Z} {k : ℕ}
    {D : Finset (V × V)} {m : Z → V × V} {f : V → V × V}
    (sub : U ×ˢ W ⊆ L.image m ∪ U.image f ∪ D) (lifted : L.card ≤ k) :
    U.card * W.card ≤ k + U.card + D.card := by
  rw [← card_product]
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans lifted) card_image_le)

private theorem support_lifts [Fintype V] [i : DecidableEq V] (L : ℕ) (u v : V) :
    (G.support.finsetWalkLength L u v).card ≤ G.namedWalkCount L u v := by
  have eq : i = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst i
  exact G.support_walks_le L u v

variable [DecidableRel G.underlying.Adj]

/-- Each ordered pair of middle vertices contributes a walk unless it is
a diagonal or a missing pair in the original parts. -/
theorem middle_pairs (vertices : C.vertices = S ∪ T) (keep : C.edges = G.across S T)
    (left : A ⊆ S) (right : B ⊆ T) {x y : ↥C.vertices} (hx : x.val ∈ S) (hy : y.val ∈ T) :
    degreeTo G.underlying A y.val * degreeTo G.underlying B x.val ≤
      C.graph.namedWalkCount 3 x y + degreeTo G.underlying A y.val + (G.gaps A B).card := by
  let U := A.filter (G.underlying.Adj y.val)
  let W := B.filter (G.underlying.Adj x.val)
  let walks := C.graph.support.finsetWalkLength 3 x y
  let middle (p : C.graph.support.Walk x y) : V × V :=
    ((p.getVert 2).val, (p.getVert 1).val)
  let diag (a : V) := (a, a)
  have sub : U ×ˢ W ⊆ walks.image middle ∪ U.image diag ∪ G.gaps A B := by
    rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := mem_product.mp h
    obtain ⟨ina, ya⟩ := mem_filter.mp ha
    obtain ⟨inb, xb⟩ := mem_filter.mp hb
    by_cases ne : a = b
    · subst b
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨a, ha, rfl⟩))
    by_cases edge : G.underlying.Adj a b
    · have va : a ∈ C.vertices := vertices.symm ▸ mem_union_left T (left ina)
      have vb : b ∈ C.vertices := vertices.symm ▸ mem_union_right S (right inb)
      let u : ↥C.vertices := ⟨a, va⟩
      let w : ↥C.vertices := ⟨b, vb⟩
      have xw : C.graph.support.Adj x w := C.across_adj keep hx (right inb) xb
      have uw : C.graph.support.Adj u w := C.across_adj keep (left ina) (right inb) edge
      have uy : C.graph.support.Adj u y := C.across_adj keep (left ina) hy ya.symm
      let p : C.graph.support.Walk x y := .cons xw (.cons uw.symm (.cons uy .nil))
      exact mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨p, mem_finsetWalkLength_iff.mpr rfl, rfl⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨ina, inb⟩, ne, edge⟩)
  have lifts : walks.card ≤ C.graph.namedWalkCount 3 x y := support_lifts 3 x y
  have count := product_bound sub lifts
  change (U.card : ℝ) * W.card ≤ (C.graph.namedWalkCount 3 x y : ℝ) + U.card + (G.gaps A B).card
  exact_mod_cast count

variable [Fintype V]

theorem three_steps (vertices : C.vertices = S ∪ T) (keep : C.edges = G.across S T)
    (left : A ⊆ S) (right : B ⊆ T) {x y : ↥C.vertices} (hx : x.val ∈ S) (hy : y.val ∈ T)
    (hG : G.delta ≤ d) (hm : G.mu ≤ 2) (hd : 100 ≤ d)
    (start : (98 / 100 : ℝ) * d ≤ G.edgeTo B x.val)
    (finish : (98 / 100 : ℝ) * d ≤ G.edgeTo A y.val)
    (few : ((G.gaps A B).card : ℝ) ≤ 2 / 100 * d ^ 2)
    (size : (C.shape.size : ℝ) ≤ 6 / 5 * d) :
    (1 / 10 : ℝ) * (C.shape.size : ℝ) ^ 2 ≤ C.graph.namedWalkCount 3 x y := by
  have count := C.middle_pairs vertices keep left right hx hy
  have lx := start.trans (G.edgeTo_le_multiple hm B x.val)
  have ly := finish.trans (G.edgeTo_le_multiple hm A y.val)
  norm_num at lx ly
  have cap := (G.degreeTo_le_edges A y.val).trans ((G.edgeTo_le_deg A y.val).trans
    (Nat.cast_le.mpr ((G.deg_le y.val).trans hG)))
  have product := mul_le_mul ly lx (by positivity)
    (mul_nonneg (by positivity) (degreeTo_nonneg _ _ _))
  have large : (100 : ℝ) ≤ d := by exact_mod_cast hd
  have size_sq := pow_le_pow_left₀ (Nat.cast_nonneg _) size 2
  nlinarith only [count, product, cap, few, size_sq, mul_le_mul_of_nonneg_right large (Nat.cast_nonneg d)]

end RetainedCore

namespace Absorption

variable [Fintype V] [DecidableRel G.underlying.Adj] (P : Absorption V I)

/-- Tight and small cores outside the first family satisfy the common
length-three walk condition after absorption, in either core shape. -/
theorem short_walks (C : RetainedCore G q) {i : I}
    (vertices : C.vertices = P.enlarged G d i ∪ P.enlarged G d (P.paired i))
    (keep : C.edges = P.retained G d i)
    (hG : G.delta ≤ d) (hm : G.mu ≤ 2) (hd : 100 ≤ d)
    (initial : ∀ j, ∀ x ∈ P.part j, (1 - 2 / 100 : ℝ) * d ≤ G.edgeTo (P.part (P.paired j)) x)
    (scale : ∀ j, P.tested j → 2 * P.threshold j ≤ 2 / 100)
    (few : ((G.gaps (P.part i) (P.part (P.paired i))).card : ℝ) ≤ 2 / 100 * d ^ 2)
    (size : (C.shape.size : ℝ) ≤ 6 / 5 * d)
    (x y : ↥C.vertices) (hx : x.val ∈ P.enlarged G d i)
    (hy : y.val ∈ P.enlarged G d (P.paired i)) :
    (1 / 10 : ℝ) * (C.shape.size : ℝ) ^ 2 ≤ C.graph.namedWalkCount 3 x y := by
  apply C.three_steps vertices keep (P.old_sub G d i) (P.old_sub G d (P.paired i))
    hx hy hG hm hd _ _ few size
  · convert P.degree_original (initial i) (scale _) x.val hx using 1
    ring
  · have last := P.degree_original (initial (P.paired i)) (scale _) y.val hy
    rw [P.back i] at last
    convert last using 1
    ring

end Absorption

end
end MultiTotal
