import MultiTotalNext.Dense
import MultiTotalNext.FirstBounds

/-! Recover the original vertices of a selected core and its two sides.
A fixed cell uses the same side twice. The named-edge degree estimate
applies simultaneously with both tolerances from Lemma 6.2. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Extraction Overfull.Partition Overfull.DoubleCover
open Overfull.V64.WidePartition
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E)

/-- The data retained when passing from oriented cells to vertex sets. -/
structure Piece (D n N J : ℕ) (α : ℕ → ℝ) (S : Finset V) where
  U : Finset V
  W : Finset (U × Bool)
  H : SimpleGraph U
  L : ℕ
  j : ℕ
  size : U.card ≤ N*D
  index : j ≤ J
  typed : G.Typed D n j α U W H L
  eq : S = (footprint W).map (Function.Embedding.subtype (fun x => x ∈ U))

variable {G} {D n N J : ℕ} {α : ℕ → ℝ} {S : Finset V}

def Competitor.piece (h : G.Competitor D n N J α S) : G.Piece D n N J α S :=
  Classical.choice (by
    obtain ⟨U,W,H,L,j,u,i,t,e⟩ := h
    exact ⟨⟨U,W,H,L,j,u,i,t,e⟩⟩)

namespace Piece

variable (C : G.Piece D n N J α S)

def side (b : Bool) : Finset V :=
  (baseSide C.W b).map (Function.Embedding.subtype (fun x => x ∈ C.U))

theorem total : C.side false ∪ C.side true = S := by
  unfold side
  rw [← map_union]
  exact C.eq.symm

theorem sub (b : Bool) : C.side b ⊆ S := by
  apply Subset.trans _ (show C.side false ∪ C.side true ⊆ S from C.total.le)
  cases b
  · exact subset_union_left
  · exact subset_union_right

theorem positive (b : Bool) : 0 < (C.side b).card := by
  rw [side,card_map]
  exact C.typed.both b

theorem size_bound (b : Bool) : (C.side b).card ≤ N*D := by
  rw [side,card_map]
  have h := card_le_univ (baseSide C.W b)
  rw [Fintype.card_coe] at h
  exact h.trans C.size

theorem shape : C.side false = C.side true ∨ Disjoint (C.side false) (C.side true) := by
  rcases C.typed.shape with fixed | apart
  · left
    unfold side
    congr 1
    ext x
    simp only [baseSide,mem_filter,mem_univ,true_and]
    exact (Set.ext_iff.mp fixed (x,false)).symm
  · right
    apply disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨u,hu,rfl⟩ := mem_map.mp h₁
    obtain ⟨v,hv,eq⟩ := mem_map.mp h₂
    have e : v = u := Subtype.ext eq
    subst v
    have h : (u,false) ∈ (C.W : Set (C.U × Bool)) := (mem_filter.mp hu).2
    exact Set.disjoint_left.mp apart h (mem_filter.mp hv).2

theorem degree (b : Bool) (x : V) (hx : x ∈ C.side b) :
    (1 - min (1/(n:ℝ)) (α C.j))*D ≤ G.edgeTo (C.side (!b)) x := by
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
  rw [edgeTo,side,sum_map]
  exact C.typed.degree b u hu

theorem original (b : Bool) (x : V) (hx : x ∈ C.side b) :
    (1 - 1/(n:ℝ))*D ≤ G.edgeTo (C.side (!b)) x :=
  (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) _) (Nat.cast_nonneg _)).trans
    (C.degree b x hx)

def m := max (C.side false).card (C.side true).card

theorem m_le (b : Bool) : (C.side b).card ≤ C.m := by
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem type_size : C.m ≤ C.U.card := by
  have bound (b : Bool) : (C.side b).card ≤ C.U.card := by
    rw [side,card_map]
    simpa only [Fintype.card_coe] using card_le_univ (baseSide C.W b)
  exact max_le (bound _) (bound _)

theorem walk_scale :
    (C.m:ℝ)^(C.L-1)/C.j ≤ (C.U.card:ℝ)^(C.L-1)/C.j :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr C.type_size) _) (by positivity)

end Piece

end
end MultiTotal.Graph
