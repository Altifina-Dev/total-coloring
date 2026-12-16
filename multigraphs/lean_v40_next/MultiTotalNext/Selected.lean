import MultiTotalNext.Selection

/-! The simultaneous tests are made on the original parts. Both sides
of a bipartite core carry the same choice of threshold. -/

namespace MultiTotal.Graph.Selection

open Finset TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] {G : Graph V E}
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ : ℝ} {Y : Finset V}
    (P : G.Selection D n N J α β γ Y)

structure Tests where
  test : P.cores → Prop
  tight : P.cores → Prop
  threshold : P.cores → ℝ
  low : ∀ s, test s → threshold s < 1/4

variable (T : P.Tests)

def absorb : Absorption V P.idx where
  part := P.part
  paired := P.pair
  back := P.invol
  separate := P.sep
  available := Y \ covered P.cores
  away i := disjoint_left.mpr fun x hx hi =>
    (mem_sdiff.mp hx).2 ((P.cover_iff x).mpr ⟨i,hi⟩)
  tested i := T.test i.val.1
  tight i := T.tight i.val.1
  threshold i := T.threshold i.val.1
  small i := T.low i.val.1

theorem initial_degree (i : P.idx) (x : V) (hx : x ∈ P.part i) :
    (1 - 1/(n:ℝ))*D ≤ G.edgeTo (P.part (P.pair i)) x := by
  rw [P.pair_part]
  exact (P.data i.val.1).original i.val.2 x hx

theorem budget : (P.absorb T).Budget G D ((N:ℝ)*(1/(n:ℝ))) :=
  (P.absorb T).initial_budget (by positivity)
    (fun i => by exact_mod_cast (P.data i.val.1).size_bound i.val.2) P.initial_degree

variable [DecidableRel G.underlying.Adj]

theorem enlarged_sub (i : P.idx) : (P.absorb T).enlarged G D i ⊆ Y := by
  intro x hx
  rcases mem_union.mp hx with old | new
  · exact P.inside i old
  · exact (mem_sdiff.mp ((P.absorb T).added_sub G D i new)).1

theorem exterior_sub : (P.absorb T).exterior G D ⊆ Y \ covered P.cores :=
  fun x hx => ((P.absorb T).partition G D x).mpr (.inl hx)

theorem coverage (x : V) : x ∈ Y ↔
    x ∈ (P.absorb T).exterior G D ∨ ∃ i, x ∈ (P.absorb T).enlarged G D i := by
  constructor
  · intro hx
    by_cases h : x ∈ covered P.cores
    · obtain ⟨i,hi⟩ := (P.cover_iff x).mp h
      exact Or.inr ⟨i, (P.absorb T).old_sub G D i hi⟩
    · rcases ((P.absorb T).partition G D x).mp (mem_sdiff.mpr ⟨hx,h⟩) with out | ⟨i,hi⟩
      · exact Or.inl out
      · exact Or.inr ⟨i,mem_union_right _ hi⟩
  · rintro (out | ⟨i,hi⟩)
    · exact (mem_sdiff.mp (P.exterior_sub T out)).1
    · exact P.enlarged_sub T i hi

theorem outside_gap (U : Finset V) (sub : U ⊆ (P.absorb T).exterior G D)
    (small : U.card ≤ N*D) :
    2*((G.inside U).card : ℝ) ≤ (1-β)*D*U.card := by
  rcases U.eq_empty_or_nonempty with h|h
  · subst U
    simp [MultiTotal.Graph.inside]
  · exact DensityGaps.exterior G P.gaps (P.exterior_sub T) U sub h small

/-- R is any selection of whole cores, including both indices whenever
the two sides are distinct. -/
def enlarged_union (R : Finset (Finset V)) :=
  (univ.filter fun i : P.idx => i.val.1.val ∈ R).biUnion ((P.absorb T).enlarged G D)

theorem union_sub (R : Finset (Finset V)) : P.enlarged_union T R ⊆ Y := by
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact P.enlarged_sub T i hi

theorem union_whole (R : Finset (Finset V)) : Whole P.cores (P.enlarged_union T R) := by
  intro S hs
  by_cases h : S ∈ R
  · right
    intro x hx
    obtain ⟨i,hi⟩ := (P.cover_iff x).mp (mem_covered.mpr ⟨S,hs,hx⟩)
    have eq : i.val.1.val = S := by
      by_contra e
      exact disjoint_left.mp (P.best.1.disjoint i.val.1.property hs e) (P.part_sub i hi) hx
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,eq.symm ▸ h⟩,(P.absorb T).old_sub G D i hi⟩
  · left
    refine disjoint_left.mpr fun x hx hsx => ?_
    obtain ⟨i,hr,hi⟩ := mem_biUnion.mp hx
    rcases mem_union.mp hi with old | new
    · have diff : i.val.1.val ≠ S := fun eq => h (eq ▸ (mem_filter.mp hr).2)
      exact disjoint_left.mp (P.best.1.disjoint i.val.1.property hs diff) (P.part_sub i old) hsx
    · exact (mem_sdiff.mp ((P.absorb T).added_sub G D i new)).2 (mem_covered.mpr ⟨S,hs,hsx⟩)

theorem union_gap (R : Finset (Finset V)) {X : Finset V}
    (out : X ⊆ (P.absorb T).exterior G D) (many : γ*D/4 ≤ (X.card : ℝ))
    (ne : (P.enlarged_union T R ∪ X).Nonempty) (sm : (P.enlarged_union T R ∪ X).card ≤ N*D) :
    2*((G.inside (P.enlarged_union T R ∪ X)).card : ℝ) ≤ (1-β)*D*(P.enlarged_union T R ∪ X).card :=
  DensityGaps.enlarged G P.gaps (out.trans (P.exterior_sub T)) (P.union_sub T R) (P.union_whole T R) many ne sm

end
end MultiTotal.Graph.Selection
