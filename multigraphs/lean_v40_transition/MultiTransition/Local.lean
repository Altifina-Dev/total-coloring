import MultiFactors.Estimates
import MultiEntry.Point

/-! A local test records exactly the selected names in a fixed set.
After subtracting the selection, its count is the difference of the
two counts computed with the same predicate. -/

namespace MultiTotal.Transition

open Finset Division Rounding TotalColoring.Split
open scoped Classical

variable {V E I : Type} {G : Graph V E} [DecidableEq E]

theorem usage_card_of_disjoint [Fintype I] (M : I → Finset E) (D : Finset E)
    (dis : Pairwise fun i j => Disjoint (M i) (M j)) :
    usage M D = ((D ∩ univ.biUnion M).card:ℝ) := by
  have pair : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i => D ∩ M i) :=
    fun _ _ _ _ ne => (dis ne).mono inter_subset_right inter_subset_right
  rw [usage,inter_biUnion,card_biUnion pair,Nat.cast_sum]
  exact sum_congr rfl fun i _ => by rw [inter_comm]

theorem local_sub {A M : Finset E} {x : V} {f : Finset E → ℕ}
    (loc : Entry.AtVertex G x f) (sub : M ⊆ A) :
    (f (A \ M):ℝ) = f A - (f M:ℝ) := by
  obtain ⟨pred,h⟩ := loc
  have inside : (G.star M x).filter pred ⊆ (G.star A x).filter pred := by
    intro e he
    obtain ⟨hit,hp⟩ := mem_filter.mp he
    obtain ⟨hm,hx⟩ := G.mem_star.mp hit
    exact mem_filter.mpr ⟨G.mem_star.mpr ⟨sub hm,hx⟩,hp⟩
  have eq : (G.star (A \ M) x).filter pred =
      (G.star A x).filter pred \ (G.star M x).filter pred := by
    ext e
    simp only [mem_sdiff,mem_filter,Graph.mem_star]
    tauto
  rw [h,h,h,eq,card_sdiff_of_subset inside,Nat.cast_sub (card_le_card inside)]

variable {J C : Type} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [Fintype E] {T : Frame P C}
    {k q N : ℕ} {A : Finset E} {F : Fin q → Finset E}
    {H : Finset (Finset V)} {W U : Finset (Finset E)}
    (s : T.Selection F k N H W U)

theorem usage_card (D : Finset E) :
    usage s.kept D = ((D ∩ univ.biUnion s.kept).card:ℝ) :=
  usage_card_of_disjoint s.kept D s.separate

theorem local_selection (h : T.Supply A F k) (f : Finset E → ℕ)
    (test : ∃ D ∈ W, ∀ B ⊆ A, f B = (D ∩ B).card) :
    |(f (univ.biUnion s.kept):ℝ) - (1-1/(T.n:ℝ))/k * f (univ.biUnion F)| ≤
      17 * err T.D := by
  obtain ⟨D,hd,read⟩ := test
  have total : univ.biUnion F ⊆ A := biUnion_subset.mpr fun i _ => h.sub i
  have keep : univ.biUnion s.kept ⊆ A :=
    biUnion_subset.mpr fun i _ => (s.good i).1.trans (h.sub i)
  rw [read _ keep,read _ total,← usage_card]
  exact s.usage_bound h hd

end MultiTotal.Transition
