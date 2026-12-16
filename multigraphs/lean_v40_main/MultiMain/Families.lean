import MultiMain.Blocks
import MultiMain.ActualPads

/-! Initial tests on the original host. Both sides are included even
for an ordinary core. A whole padding block is used only for the
initial protection bound and does not have to fit in a stage test. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N p : ℕ} (Q : G.PadGraphs P N d)
    (X : K → Finset (G.PadVertex P N d))

def families :=
  (univ.image X ∪ univ.image (Protect.regionNeighbors G P Q)) ∪
    univ.image (padSide (G.padEmbed P N d))

theorem family_side (i : I) (b : Bool) :
    padSide (G.padEmbed P N d) (i,b) ∈ families G P Q X :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ _))

theorem family_x (k : K) : X k ∈ families G P Q X :=
  mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))

theorem family_neighbors (y) : Protect.regionNeighbors G P Q y ∈ families G P Q X :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))

private theorem family_budget (hd : 2 ≤ d) (p : ℕ) :
    d^p + d + 2*d ≤ d^(p+3) := by
  have one : 1 ≤ d^p := Nat.one_le_pow p d (by omega)
  have sq : 4 ≤ d^2 := by nlinarith
  have cube : 1 + 3*d ≤ d^3 := by nlinarith [Nat.mul_le_mul_right d sq]
  rw [pow_add]
  nlinarith [Nat.mul_le_mul_left (d^p) cube]

theorem family_few (hd : 2 ≤ d) (host : ∀ v, (G.padHost P Q).deg v = d)
    (few : ∀ x, (univ.filter fun k => x ∈ X k).card ≤ d^p) (x) :
    ((families G P Q X).filter fun U => x ∈ U).card ≤ d^(p+3) := by
  have occurrences {A : Type} [Fintype A] (Y : A → Finset (G.PadVertex P N d)) :
    ((univ.image Y).filter fun U => x ∈ U).card ≤ (univ.filter fun i => x ∈ Y i).card := by
    apply le_trans _ (card_image_le (s := univ.filter fun i => x ∈ Y i) (f := Y))
    apply card_le_card
    intro U hu
    obtain ⟨hit,hx⟩ := mem_filter.mp hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hit
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hx⟩)
  let J := G.padHost P Q
  have n : ((univ.image (Protect.regionNeighbors G P Q)).filter fun U => x ∈ U).card ≤ d := by
    refine (occurrences (Protect.regionNeighbors G P Q)).trans ?_
    have row : (univ.filter fun y => x ∈ Protect.regionNeighbors G P Q y) ⊆
        (J.view univ).neighborFinset x := by
      intro y hy
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_filter.mp (mem_filter.mp hy).2).1).symm
    exact (card_le_card row).trans ((Nat.le_add_right _ _).trans
      ((J.neighbor_load x).trans_eq (host x)))
  have side : univ.image (padSide (G.padEmbed P N d)) ⊆ J.padTests (G.padEmbed P N d) := by
    intro U hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact J.padTests_side _ i
  rw [families,filter_union,filter_union]
  refine (card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add ((occurrences X).trans (few x)) n)) ?_).trans (family_budget hd p))
  refine (card_le_card (filter_subset_filter _ side)).trans
    (le_trans (le_of_eq ?_) (J.padTests_load _ (G.padEmbed_sep P N d) host hd x))
  apply congrArg Finset.card
  ext S
  simp only [mem_filter]

theorem family_size (r : Ready N d) (bounds : G.PadBounds P N d)
    (host : ∀ v, (G.padHost P Q).deg v = d) (size : ∀ k, (X k).card ≤ d)
    (U) (hu : U ∈ families G P Q X) : U.card ≤ 1001*(N*d) := by
  have np : 1 ≤ N := by exact_mod_cast r.scale
  have small : d ≤ 1001*(N*d) := by
    rw [← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  rcases mem_union.mp hu with left | right
  · rcases mem_union.mp left with a | b
    · obtain ⟨k,_,rfl⟩ := mem_image.mp a
      exact (size k).trans small
    · obtain ⟨y,_,rfl⟩ := mem_image.mp b
      exact (card_filter_le _ _).trans ((Nat.le_add_right _ _).trans
        (((G.padHost P Q).neighbor_load y).trans ((host y).le.trans small)))
  obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp right
  have cut : 1000*N*d ≤ 1001*(N*d) := by rw [Nat.mul_assoc]; omega
  cases b
  · rw [(side_sizes (G.padEmbed P N d) i).2,Fintype.card_fin]
    exact (Nat.sub_le _ _).trans cut
  · rw [(side_sizes (G.padEmbed P N d) i).1,G.padLong_size P r bounds]
    exact cut

end
end MultiTotal.Stage
