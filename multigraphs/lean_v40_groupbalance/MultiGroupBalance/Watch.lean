import MultiBalance.Regional
import MultiBalance.StripPainting
import MultiTotalNext.PadTests

/-! For Lemma 14.6, the neighborhood tests use the host before
recoloring. A live vertex occurs in at most its degree many such
tests and belongs to at most one ordinary padding side. -/

namespace MultiTotal.GroupBalance

open Finset Graph
open scoped Classical
noncomputable section

variable {V E D : Type} [Fintype V] [Fintype E] (H : Graph V E)
    (U : Finset V) (L : Finset (Finset V)) {d N r : ℕ} {γ : ℝ} {G : Graph V D}

def neighbors (x : V) := ((H.view univ).neighborFinset x).filter fun z => z ∈ U

def watch := univ.image (neighbors H U) ∪ L

theorem watch_neighbors (x : V) : neighbors H U x ∈ watch H U L :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ x))

theorem watch_side {S : Finset V} (hs : S ∈ L) : S ∈ watch H U L := mem_union_right _ hs

theorem watch_sub (inside : ∀ S ∈ L, S ⊆ U) : ∀ S ∈ watch H U L, S ⊆ U := by
  intro S hs
  rcases mem_union.mp hs with neigh | side
  · obtain ⟨y,_,rfl⟩ := mem_image.mp neigh
    exact fun _ hx => (mem_filter.mp hx).2
  · exact inside S side

theorem watch_few (host : ∀ x ∈ U, H.deg x ≤ d)
    (sep : (L : Set (Finset V)).PairwiseDisjoint id) :
    ∀ x, ((watch H U L).filter fun S => x ∈ S).card ≤ d+1 := by
  intro x
  have neigh : ((univ.image (neighbors H U)).filter fun S => x ∈ S).card ≤ d := by
    by_cases live : x ∈ U
    · have sub : (univ.image (neighbors H U)).filter (fun S => x ∈ S) ⊆
          ((H.view univ).neighborFinset x).image (neighbors H U) := by
        intro S hs
        obtain ⟨hit,hx⟩ := mem_filter.mp hs
        obtain ⟨y,_,rfl⟩ := mem_image.mp hit
        exact mem_image_of_mem _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_filter.mp hx).1).symm)
      exact (card_le_card sub).trans (card_image_le.trans ((Nat.le_add_right _ _).trans
        ((H.neighbor_load x).trans (host x live))))
    · have empty : (univ.image (neighbors H U)).filter (fun S => x ∈ S) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro S hs
        obtain ⟨hit,hx⟩ := mem_filter.mp hs
        obtain ⟨y,_,rfl⟩ := mem_image.mp hit
        exact live (mem_filter.mp hx).2
      rw [empty,card_empty]
      exact Nat.zero_le _
  rw [watch,filter_union]
  refine (card_union_le _ _).trans (Nat.add_le_add neigh (card_le_one.mpr ?_))
  intro S hs T ht
  obtain ⟨s,a⟩ := mem_filter.mp hs
  obtain ⟨t,b⟩ := mem_filter.mp ht
  by_contra ne
  exact disjoint_left.mp (sep s t ne) a b

theorem watch_extra (A : G.Painting (Fin r))
    (sides : ∀ S ∈ L, (∑ x ∈ S, (A.freeCount x : ℝ)) ≤ (1100+4100/γ)*d)
    (near : ∀ y, (∑ x ∈ neighbors H U y, (A.freeCount x : ℝ)) ≤ (100+100/γ)*d/N)
    (hd : 1 ≤ d) (np : 0 < N) (gp : 0 < γ)
    (room : (1100+4100/γ)+(100+100/γ)/N ≤ (d:ℝ)^((1:ℝ)/3)) :
    ∀ S ∈ watch H U L, (∑ x ∈ S, (A.freeCount x : ℝ)) * (1 / (d:ℝ)^((1:ℝ)/3)) ≤ 3*d := by
  intro S hs
  have cap : (∑ x ∈ S, (A.freeCount x : ℝ)) ≤ (d:ℝ)^((1:ℝ)/3)*d := by
    have a : 0 ≤ 1100+4100/γ := by positivity
    have b : 0 ≤ (100+100/γ)/(N:ℝ) := by positivity
    rcases mem_union.mp hs with neigh | side
    · obtain ⟨v,_,rfl⟩ := mem_image.mp neigh
      have up := near v
      rw [mul_div_right_comm] at up
      exact up.trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left a).trans room) (Nat.cast_nonneg _))
    · exact (sides S side).trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right b).trans room) (Nat.cast_nonneg _))
  have dp : 0 < d := hd
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  have nonneg : 0 ≤ (d:ℝ)^((1:ℝ)/3)*d := by positivity
  linarith only [cap,nonneg]

theorem regional [Fintype D] (A : G.Painting (Fin r)) (F : PairedParts V) (w : V → V → ℝ)
    (out : ∀ x ∈ U, ∀ S ∈ F.blocks, x ∉ S)
    (hd : 1 ≤ d) (half : d ≤ 2*r) (inside : ∀ S ∈ L, S ⊆ U)
    (host : ∀ x ∈ U, H.deg x ≤ d) (sep : (L : Set (Finset V)).PairwiseDisjoint id)
    (sides : ∀ S ∈ L, (∑ x ∈ S, (A.freeCount x : ℝ)) ≤ (1100+4100/γ)*d)
    (near : ∀ y, (∑ x ∈ neighbors H U y, (A.freeCount x : ℝ)) ≤ (100+100/γ)*d/N)
    (np : 0 < N) (gp : 0 < γ)
    (room : (1100+4100/γ)+(100+100/γ)/N ≤ (d:ℝ)^((1:ℝ)/3))
    (weight : WeightTest U w A.freeCount d) :
    ∃ B : G.Painting (Fin r), F.Balanced B ∧ B.Distributed U w (watch H U L) d :=
  A.regional F U w (watch H U L) out hd half (watch_sub H U L inside)
    (watch_few H U L host sep) (watch_extra H U L A sides near hd np gp room)
    (fun _ _ => rfl) weight

end
end MultiTotal.GroupBalance
