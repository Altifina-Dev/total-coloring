import MultiRecolor.Result
import MultiSelected.Parts
import TotalColoring.SwitchCounts

/-! Compare the named matchings before the transfers and after the
interchanges. A path with at most m + 1 jumps visits at most 2m + 4
sites, including its initial and terminal vertices. -/

namespace MultiTotal.Walk

open Finset TotalColoring.Flow TotalColoring.Oriented TotalColoring.Oriented.System
open scoped Classical
noncomputable section

variable {V E C J : Type} [Fintype C] [DecidableEq E]

structure SiteCounts (G : Graph V E) (U Y' : C → Finset E)
    (part : J → Finset V) (m d : ℕ) : Prop where
  sites : ∀ i c, (((part i).filter fun v => G.star (Y' c) v ≠ G.star (U c) v).card : ℝ) ≤
    (d:ℝ)^((7:ℝ)/8) + (2*(m:ℝ)+4)*(Real.log d)^2
  colors : ∀ v, ((univ.filter fun c => G.star (Y' c) v ≠ G.star (U c) v).card : ℝ) ≤
    (d:ℝ)^((7:ℝ)/8) + (Real.log d)^2

private theorem split_support {T : Type} [DecidableEq T] {P A B : Finset T}
    {a b : ℝ} (sub : P ⊆ A ∪ B) (left : (A.card : ℝ) ≤ a) (right : (B.card : ℝ) ≤ b) :
    (P.card : ℝ) ≤ a + b := by
  refine (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le A B))).trans ?_
  rw [Nat.cast_add]
  exact add_le_add left right

variable {I Z : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq C]
    [Fintype E] {G : Graph V E} {R F : Finset E}
    {U Y Y' : C → Finset E} {S : Finset V} {A B : I → Finset V}
    {m d n : ℕ} {u κ g θ δ ε ν : ℝ} {x : Index (misses G U S) → Pick V n}
    {H : SimpleGraph Z} [DecidableRel H.Adj] {O : Finset Z} {L : Finset (Finset Z)}
    {j : Z ↪ V} {part : J → Finset V} {K : Trial V C m → Prop} {paint : V → Option C}
    {W : Finset (Finset V)}

theorem Painted.site_counts (p : Painted G R F U Y Y' S A B u H O L j part d θ δ ε ν K paint)
    (swaps : Swaps G R F U S A B u x Y d κ g)
    (watch : ∀ c, ∀ Z ∈ W, ((Z ∩ used x c).card : ℝ) ≤ (d:ℝ)^((7:ℝ)/8))
    (cols : ∀ v, ((univ.filter fun c => v ∈ used x c).card : ℝ) ≤ (d:ℝ)^((7:ℝ)/8))
    (sub : ∀ i, ∃ Z ∈ W, part i ⊆ Z) :
    SiteCounts G U Y' part m d := by
  constructor
  · intro i c
    obtain ⟨Z,hZ,hsub⟩ := sub i
    have count : (((part i).filter (changed K c)).card : ℝ) ≤
        (2*(m:ℝ)+4)*(Real.log d)^2 := by
      refine (Nat.cast_le.mpr (changed_vertices K c (part i))).trans ?_
      push_cast
      exact mul_le_mul_of_nonneg_left (p.visits i c) (by positivity)
    refine split_support ?_ (watch c Z hZ) count
    intro v hv
    obtain ⟨mem,ne⟩ := mem_filter.mp hv
    by_cases hit : v ∈ used x c
    · exact mem_union_left _ (mem_inter.mpr ⟨hsub mem,hit⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨mem,?_⟩)
    by_contra miss
    exact ne ((p.outside c v miss).trans (swaps.outside c v hit))
  · intro v
    refine split_support ?_ (cols v) (p.changes v)
    intro c hc
    obtain ⟨mem,ne⟩ := mem_filter.mp hc
    by_cases hit : v ∈ used x c
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,hit⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem,fun eq => ne (eq.trans (swaps.outside c v hit))⟩)

end
end MultiTotal.Walk

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical

theorem testPart_watched {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    (G : Graph V E) (P : Parts I V) {d N : ℕ} (Q : G.PadGraphs P N d) (i : I) :
    ∃ Z ∈ visitFamily G P Q, testPart G P N d i ⊆ Z :=
  ⟨_, visit_union G P Q i, fun _ hv =>
    mem_visitClip.mpr (mem_union_left _ (mem_visitClip.mp hv))⟩

end MultiTotal.Stage
