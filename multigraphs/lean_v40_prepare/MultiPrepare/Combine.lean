import MultiPrepare.Sampled
import MultiPrepare.Allocate

/-! The two matchings and the remaining directed choices are
edge-disjoint. The partners in the sample are precisely the regular
vertices that lose two incidences. -/

namespace MultiTotal.Prepare

open Finset TotalColoring TotalColoring.EvenHost
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (R : Finset V) {d N μ : ℕ}

variable {G R} {J : Type} {cell : V → Option J} {X Z : Finset V}
    {M B F : Finset E} {T : Finset (Finset V)}

structure Repair (G : Graph V E) (R : Finset V) (cell : V → Option J)
    (M : Finset E) (X : Finset V) (T : Finset (Finset V)) (N μ d : ℕ)
    (B F : Finset E) (Z : Finset V) : Prop where
  thin : G.Matching M
  sub : X ⊆ R
  miss : ∀ x ∈ R, x ∈ X ↔ G.star M x = ∅
  second : Second G R M X T N d B Z
  extra : Allocation G R cell X μ d F

namespace Repair

variable [DecidableEq E] (h : Repair G R cell M X T N μ d B F Z)

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem star_add (G : Graph V E) {Q A : Finset E} (dis : Disjoint Q A) (x : V) :
    (G.star (Q ∪ A) x).card = (G.star Q x).card + (G.star A x).card := by
  unfold Graph.star
  rw [filter_union,card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))]

include h

omit [Fintype V] in
theorem dis : Disjoint (M ∪ B) F := by
  refine disjoint_left.mpr fun e he hf => ?_
  have sub : X \ many G R d X ⊆ R := sdiff_subset.trans h.sub
  obtain ⟨hit,_,join⟩ := orient G R sub (h.extra.sub hf)
  let x := src G R e
  have xi : G.Inc x e := join.elim (fun a => Or.inl a.1) (fun a => Or.inr a.2)
  have no : x ∉ many G R d X ∪ Z := by
    intro hx
    rcases mem_union.mp hx with a | b
    · exact (mem_sdiff.mp hit).2 a
    · exact (mem_sdiff.mp (h.second.sub b)).2 (mem_sdiff.mp hit).1
  rcases mem_union.mp he with m | b
  · have eq := (h.miss x (sub hit)).mp (mem_sdiff.mp hit).1
    exact notMem_empty e (eq ▸ G.mem_star.mpr ⟨m,xi⟩)
  · have empty := h.second.deg x
    simp only [no,↓reduceIte,card_eq_zero] at empty
    exact notMem_empty e (empty ▸ G.mem_star.mpr ⟨b,xi⟩)

omit [Fintype V] in
theorem loss (x : V) :
    (G.star (M ∪ B ∪ F) x).card =
      (G.star M x).card + (G.star B x).card + (G.star F x).card := by
  rw [star_add G h.dis,star_add G h.second.dis]

omit [Fintype V] in
theorem regular (x : V) (hx : x ∈ R) :
    (G.star (M ∪ B ∪ F) x).card = if x ∈ Z then 2 else 1 := by
  have first : (G.star M x).card = if x ∈ X then 0 else 1 := by
    split
    · rename_i h'
      exact card_eq_zero.mpr ((h.miss x hx).mp h')
    · rename_i h'
      exact le_antisymm (h.thin x) (Nat.one_le_iff_ne_zero.mpr fun e =>
        h' ((h.miss x hx).mpr (card_eq_zero.mp e)))
  have a : x ∈ many G R d X → x ∈ X := fun hm => (mem_filter.mp hm).1
  have b : x ∈ Z → x ∉ X := fun hz => (mem_sdiff.mp (h.second.sub hz)).2
  rw [h.loss,first,h.second.deg,h.extra.regular x hx]
  simp only [mem_union,mem_sdiff]
  split_ifs <;> grind

omit [Fintype V] in
theorem rep (x : V) (hx : x ∉ R) :
    (G.star (M ∪ B ∪ F) x).card ≤ 4 := by
  have a : x ∉ many G R d X ∪ Z := by
    intro h'
    rcases mem_union.mp h' with y | z
    · exact hx (h.sub (mem_filter.mp y).1)
    · exact hx (mem_sdiff.mp (h.second.sub z)).1
  rw [h.loss,h.second.deg]
  simp only [a,↓reduceIte,add_zero]
  exact Nat.add_le_add (h.thin x) (h.extra.rep x hx)

end Repair
end
end MultiTotal.Prepare
