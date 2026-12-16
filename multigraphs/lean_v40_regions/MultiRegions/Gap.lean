import MultiPhysical.Zones
import MultiGrouped.Extract

/-! The mixed cores include the grouped ordinary parts as well as
the paired parts. An admissible set contains each old selected core
in full or misses it. Its exterior vertices contribute to the count
of vertices outside the original packing. -/

namespace MultiTotal.Regions

open Finset Graph TotalColoring.Host Physical TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype E]

def Gap [DecidableEq V] (C : Grouping P J) (G : Graph V E) (N d : ℕ) (k α : ℝ) : Prop :=
  ∀ U : Finset V, (∀ i ∈ (mixed C).K, Disjoint U (P.part i)) →
    (∀ i, (mixed C).body i ⊆ U ∨ Disjoint ((mixed C).body i) U) →
    U.card ≤ N*d → k/4*d ≤ ((U.filter P.exterior).card:ℝ) →
    2*((G.inside U).card:ℝ) ≤ (1-α)*d*U.card

private theorem pair_choice [DecidableEq V] (C : Grouping P J) (U : Finset V)
    (off : ∀ i ∈ (mixed C).K, Disjoint U (P.part i))
    (whole : ∀ i, (mixed C).body i ⊆ U ∨ Disjoint ((mixed C).body i) U) (i : I) :
    Disjoint U (P.part i ∪ P.part (P.opposite i)) ∨ P.part i ∪ P.part (P.opposite i) ⊆ U := by
  by_cases mem : i ∈ (mixed C).K
  · exact .inl (disjoint_union_right.mpr ⟨off i mem,off _ ((mixed C).opp i mem)⟩)
  obtain ⟨j,hj⟩ := (mixed C).cover i mem
  have eq : P.part i ∪ P.part (P.opposite i) = (mixed C).body j := by
    ext x
    rw [mem_union,Grouping.mem_body]
    rcases hj with rfl | rfl
    · rfl
    rw [P.inv,or_comm]
  rw [eq]
  exact (whole j).symm.imp_left fun h => h.symm

private theorem mixed_mem (C : Grouping P J) (i : I) (hi : i ∈ C.K)
    (fixed : P.opposite i = i) : i ∈ (mixed C).K := mem_filter.mpr ⟨hi,fixed⟩

variable [Fintype V] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {d n N m : ℕ} {a : ℕ → ℝ} {β γ r b : ℝ} (X : G.Extraction d n N m a r b β γ)
    (L : X.later.Tests)

local notation "hostP" => X.later.hostParts L X.bound X.positive X.first

private theorem in_selection (s : X.later.cores) (x : V) (hx : x ∈ s.val) :
    x ∈ X.later.L L s ∨ x ∈ X.later.R L s :=
  (mem_union.mp ((X.later.data s).total.ge hx)).imp
    (fun h => X.later.left_sub L s h) (fun h => X.later.right_sub L s h)

private theorem old_gap (U : Finset V) (first : ∀ s : X.A, Disjoint U s.val)
    (whole : Whole X.later.cores U) (size : U.card ≤ N*d)
    (many : γ/4*d ≤ ((U.filter (hostP).exterior).card:ℝ)) :
    2*((G.inside U).card:ℝ) ≤ (1-β)*d*U.card := by
  rcases U.eq_empty_or_nonempty with rfl | ne
  · simp [Graph.inside]
  refine X.later.gaps U ?_ ne size (.inr ⟨whole,?_⟩)
  · intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hit
    obtain ⟨S,hS,mem⟩ := mem_covered.mp hit
    exact disjoint_left.mp (first ⟨S,hS⟩) hx mem
  rw [← div_mul_eq_mul_div]
  refine many.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro x hx
  obtain ⟨mem,out⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨mem,?_⟩
  intro hit
  obtain ⟨i,hi⟩ := (X.later.cover_iff x).mp hit
  exact out (.inr i) ((X.later.absorb L).old_sub G d i hi)

theorem extraction_gap [DecidableEq V] : Gap (X.grouping L) G N d γ β := by
  intro U off whole size many
  refine old_gap X L U (fun s =>
    off (.inl s) (mixed_mem (X.grouping L) _ (X.group_first L s) rfl)) ?_ size many
  intro S hs
  let s : X.later.cores := ⟨S,hs⟩
  let i : ↥X.A ⊕ X.later.idx := .inr (X.later.left s)
  have sub : S ⊆ (hostP).part i ∪ (hostP).part ((hostP).opposite i) :=
    fun x hx => mem_union.mpr (in_selection X L s x hx)
  exact (pair_choice (X.grouping L) U off whole i).imp
    (fun dis => dis.mono_right sub) (fun incl => sub.trans incl)

end
end MultiTotal.Regions
