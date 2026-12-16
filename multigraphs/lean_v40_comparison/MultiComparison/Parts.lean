import MultiComparison.Sizes
import MultiTotalNext.FirstProposition

/-! Compatibility of a copy with the extraction in Proposition 14.1.
Each group represents one whole later core, including both parts
of a bipartite core. -/

namespace MultiTotal.Division.Frame.Trace

open Finset Distribution Distribution.Layer
open scoped Classical
noncomputable section

variable {V E J C U B : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    [Fintype U] (H : Graph U B)

variable {T H} {c : C} {I : Finset J} {X : Finset V}
    [Fintype B] [DecidableRel H.underlying.Adj]
    {d n N m : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ}
    (Z : T.Trace H c) (Y : H.Extraction d n N m α r a β γ) (L : Y.later.Tests)


structure Parts : Prop where
  exterior : ∀ u, Z.vertex u ∈ (P.X ∪ P.W) \ T.pad →
    u ∈ (Y.later.absorb L).exterior H d
  whole : ∀ i, (∀ x ∈ (T.layer T.A T.D).B i, T.tag x = c) →
    ∃ R : Finset U, originalSet Z.vertex ((T.layer T.A T.D).B i) =
      Y.later.enlarged_union L {R}

variable {Y L Z}

omit [DecidableEq E] in
theorem Parts.complete (s : Z.Parts Y L) (same : Same T I X c) :
    ∃ R, originalSet Z.vertex ((T.layer T.A T.D).reps I) =
      Y.later.enlarged_union L R := by
  have one (i) (hi : i ∈ I) := s.whole i fun x hx =>
    same x (mem_union_left _ (mem_biUnion.mpr ⟨i,hi,hx⟩))
  choose! f hf using one
  refine ⟨I.image f,?_⟩
  have eq : originalSet Z.vertex ((T.layer T.A T.D).reps I) =
      I.biUnion fun i => originalSet Z.vertex ((T.layer T.A T.D).B i) := by
    ext x
    simp [reps]
  rw [eq,biUnion_congr rfl hf]
  ext x
  simp only [Graph.Selection.enlarged_union,mem_biUnion,mem_filter,mem_univ,true_and,
    mem_singleton,mem_image]
  grind

theorem Parts.density (s : Z.Parts Y L) (reg : Region (T.copies T.A T.D) I X)
    (same : Same T I X c) (sm : T.n ≤ N*d) (many : γ*d/4 ≤ (X.card:ℝ))
    (large : 0 < X.card) :
    2 * ((H.inside (Z.expand I X)).card:ℝ) ≤
      (1-β)*d*(Z.expand I X).card := by
  have out : originalSet Z.vertex X ⊆ (Y.later.absorb L).exterior H d :=
    fun u hu => s.exterior u (out_region reg (mem_originalSet.mp hu))
  have small : (Z.expand I X).card ≤ N*d := by
    rw [Z.card reg same]
    exact reg.small.trans sm
  have ne : (Z.expand I X).Nonempty := by
    rw [← card_pos,Z.card reg same]
    exact large.trans_le (Nat.le_add_right _ _)
  have size : γ*d/4 ≤ ((originalSet Z.vertex X).card:ℝ) := by
    rw [Z.exterior_card reg same]
    exact many
  obtain ⟨R,he⟩ := s.complete same
  rw [Z.split,he] at ne small ⊢
  exact Y.later.union_gap L R out size ne small

end
end MultiTotal.Division.Frame.Trace
