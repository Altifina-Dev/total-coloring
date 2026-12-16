import MultiBalance.StripData
import MultiBalance.Weights

/-! Tests for distributing misses. At each live vertex the distinct
neighborhood tests number at most the host degree, and at most one
ordinary padding side contains the vertex. -/

namespace MultiTotal.Stage

open Finset Graph Protect TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {N d : ℕ} (Q : G.PadGraphs P N d)

def watch : Finset (Finset (G.PadVertex P N d)) :=
  univ.image (regionNeighbors G P Q) ∪
    (univ.filter fun p : I × Bool => P.opposite p.1 = p.1).image (padSide (G.padEmbed P N d))

theorem watch_neighbors (y) : regionNeighbors G P Q y ∈ watch G P Q :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ y))

theorem watch_side {i : I} (hi : P.opposite i = i) (b : Bool) :
    padSide (G.padEmbed P N d) (i,b) ∈ watch G P Q :=
  mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hi⟩))

theorem watch_sub : ∀ S ∈ watch G P Q, S ⊆ live G P N d := by
  intro S hs
  rcases mem_union.mp hs with neigh | side
  · obtain ⟨y,_,rfl⟩ := mem_image.mp neigh
    exact live_neighbors G P Q y
  · obtain ⟨⟨i,b⟩,hi,rfl⟩ := mem_image.mp side
    exact live_side G P N d (mem_filter.mp hi).2 b

theorem watch_few (host : ∀ x, (G.padHost P Q).deg x = d) :
    ∀ x, ((watch G P Q).filter fun S => x ∈ S).card ≤ d+1 := by
  intro x
  let H := G.padHost P Q
  have neigh : ((univ.image (regionNeighbors G P Q)).filter fun U => x ∈ U).card ≤ d := by
    have sub : (univ.image (regionNeighbors G P Q)).filter (fun U => x ∈ U) ⊆
        ((H.view univ).neighborFinset x).image (regionNeighbors G P Q) := by
      intro U hu
      obtain ⟨hit,hx⟩ := mem_filter.mp hu
      obtain ⟨y,_,rfl⟩ := mem_image.mp hit
      exact mem_image_of_mem _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_filter.mp hx).1).symm)
    exact (card_le_card sub).trans (card_image_le.trans ((Nat.le_add_right _ _).trans
      ((H.neighbor_load x).trans_eq (host x))))
  rw [watch,filter_union]
  refine (card_union_le _ _).trans (Nat.add_le_add neigh (card_le_one.mpr ?_))
  intro S hs T ht
  obtain ⟨s,a⟩ := mem_filter.mp hs
  obtain ⟨t,b⟩ := mem_filter.mp ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp s
  obtain ⟨j,_,rfl⟩ := mem_image.mp t
  by_cases eq : i = j
  · rw [eq]
  · exact (disjoint_left.mp (padSides_disjoint _ (G.padEmbed_sep P N d) eq) a b).elim

theorem watch_extra {W : Type} {H : Graph (G.PadVertex P N d) W} {r : ℕ}
    {m : G.PadVertex P N d → ℕ} {γ η : ℝ} (A : H.Painting (Fin r))
    (tot : Totals G P Q m γ η) (free : ∀ x ∈ live G P N d, A.freeCount x = m x)
    (dp : 0 < d) (np : 0 < N) (gp : 0 < γ)
    (room : (7*(N:ℝ)+20000/γ)+(20+30/γ)/N ≤ (d:ℝ)^((1:ℝ)/3)) :
    ∀ S ∈ watch G P Q, (∑ x ∈ S, (A.freeCount x : ℝ)) * (1 / (d:ℝ)^((1:ℝ)/3)) ≤ 3*d := by
  intro S hs
  have eq : (∑ x ∈ S, (A.freeCount x : ℝ)) = ∑ x ∈ S, (m x : ℝ) :=
    sum_congr rfl fun x hx => Nat.cast_inj.mpr (free x (watch_sub G P Q S hs hx))
  have cap : (∑ x ∈ S, (m x : ℝ)) ≤ (d:ℝ)^((1:ℝ)/3)*d := by
    have x : 0 ≤ 7*(N:ℝ)+20000/γ := by positivity
    have y : 0 ≤ (20+30/γ)/(N:ℝ) := by positivity
    rcases mem_union.mp hs with neigh | side
    · obtain ⟨v,_,rfl⟩ := mem_image.mp neigh
      have up := tot.neighbors v
      rw [mul_div_right_comm] at up
      exact up.trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left x).trans room) (Nat.cast_nonneg _))
    · obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp side
      exact (tot.sides i b).trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right y).trans room) (Nat.cast_nonneg _))
  rw [eq,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  have nonneg : 0 ≤ (d:ℝ)^((1:ℝ)/3)*d := by positivity
  linarith only [cap,nonneg]

end
end MultiTotal.Stage
