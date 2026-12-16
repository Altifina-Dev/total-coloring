import MultiPrepare.Neighbors
import MultiTotalNext.RoundOrient

/-! Edges from the remaining missed vertices to representatives.
There is just one possible orientation of each such name. -/

namespace MultiTotal.Prepare

open Finset TotalColoring TotalColoring.EvenHost
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (R : Finset V) {d N μ : ℕ}

open Factor

def src (e : E) := if G.a e ∈ R then G.a e else G.b e
def dst (e : E) := if G.a e ∈ R then G.b e else G.a e

def options (L : Finset V) := univ.filter fun e =>
  (G.a e ∈ L ∧ G.b e ∉ R) ∨ (G.b e ∈ L ∧ G.a e ∉ R)

variable {L : Finset V} {A : Finset E}

omit [Fintype V] in
theorem orient (sub : L ⊆ R) {e : E} (he : e ∈ options G R L) :
    src G R e ∈ L ∧ dst G R e ∉ R ∧ G.Joins e (src G R e) (dst G R e) := by
  rcases (mem_filter.mp he).2 with ⟨a,b⟩ | ⟨b,a⟩
  · simp [src,dst,sub a,a,b,Graph.Joins]
  · simp [src,dst,a,b,Graph.Joins]

omit [Fintype V] in
theorem outgoing (sub : L ⊆ R) (inc : A ⊆ options G R L)
    {x : V} (hx : x ∈ R) : G.star A x = row (src G R) A x := by
  ext e
  simp only [Graph.star,row,mem_filter]
  refine and_congr_right fun he => ?_
  obtain ⟨_,out,join⟩ := orient G R sub (inc he)
  have ne : dst G R e ≠ x := fun eq => out (eq.symm ▸ hx)
  unfold Graph.Inc
  rcases join with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> simp [ne]

omit [Fintype V] in
theorem incoming (sub : L ⊆ R) (inc : A ⊆ options G R L)
    {x : V} (hx : x ∉ R) : G.star A x = row (dst G R) A x := by
  ext e
  simp only [Graph.star,row,mem_filter]
  refine and_congr_right fun he => ?_
  obtain ⟨hit,_,join⟩ := orient G R sub (inc he)
  have ne : src G R e ≠ x := fun eq => hx (eq ▸ sub hit)
  unfold Graph.Inc
  rcases join with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> simp [ne]

omit [Fintype V] in
theorem left_count (reg : ∀ x ∈ R, G.deg x = d) {X : Finset V} (sub : X ⊆ R)
    {x : V} (hx : x ∈ X \ many G R d X) :
    d ≤ 2*(row (src G R) (options G R (X \ many G R d X)) x).card := by
  have xr := sub (mem_sdiff.mp hx).1
  have lt : 2*(toReg G R x).card < d := lt_of_not_ge fun h =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  let L := X \ many G R d X
  have cover : G.star univ x ⊆ toReg G R x ∪ G.star (options G R L) x := by
    intro e he
    by_cases h : G.other x e ∈ R
    · exact mem_union_left _ (mem_filter.mpr ⟨he,h⟩)
    have inc := (G.mem_star.mp he).2
    refine mem_union_right _ (G.mem_star.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,inc⟩)
    rcases inc with a | b
    · have off : G.b e ∉ R := by simpa [Graph.other,a] using h
      exact Or.inl ⟨a.symm ▸ hx,off⟩
    · have ne : G.a e ≠ x := fun a => G.ne e (a.trans b.symm)
      have off : G.a e ∉ R := by simpa [Graph.other,ne] using h
      exact Or.inr ⟨b.symm ▸ hx,off⟩
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have degree : (G.star univ x).card = d := reg x xr
  rw [degree] at bound
  rw [outgoing G R (show L ⊆ R from sdiff_subset.trans sub) (Subset.refl _) xr] at bound
  unfold L at bound
  omega

end
end MultiTotal.Prepare
