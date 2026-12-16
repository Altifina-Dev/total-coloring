import MultiTotal.Balance
import MultiTotalNext.RoundSpanning

/-! A union of disjoint matchings gives a proper coloring of every
subset of its edge names. Every proper recoloring with the same palette
preserves the number of misses at each vertex and the total coverage of
each vertex set. -/

namespace MultiTotal.Graph

open Finset
open scoped Classical
noncomputable section

variable {V E D : Type} {G : Graph V E}

theorem paint_subset {U : D → Finset E} {S : Finset E}
    (thin : ∀ i, G.Matching (U i)) (dis : Pairwise fun i j => Disjoint (U i) (U j))
    (sub : ∀ e ∈ S, ∃ i, e ∈ U i) :
    ∃ A : (G.spanning S).Painting D, ∀ e i, A.color e = i ↔ e.val ∈ U i := by
  choose c hit using fun e : ↥S => sub e.val e.property
  have proper : ∀ {v} {e f : ↥S}, (G.spanning S).Inc v e → (G.spanning S).Inc v f →
      c e = c f → e = f := by
    intro v e f a b same
    exact Subtype.ext (card_le_one.mp (thin (c f) v) e.val
      (G.mem_star.mpr ⟨same ▸ hit e,a⟩) f.val (G.mem_star.mpr ⟨hit f,b⟩))
  refine ⟨⟨c,proper⟩,?_⟩
  intro e i
  change c e = i ↔ _
  constructor
  · rintro rfl
    exact hit e
  · exact fun h => by_contra fun ne => disjoint_left.mp (dis ne) (hit e) h

namespace Painting

theorem hit_subset {U : D → Finset E} {S : Finset E}
    (A : (G.spanning S).Painting D) (color : ∀ e j, A.color e = j ↔ e.val ∈ U j)
    (x : V) (i : D) (R : Finset E)
    (local_eq : ∀ e, G.Inc x e → (e ∈ S ∧ e ∈ U i ↔ e ∈ R)) :
    A.hit i x ↔ (G.star R x).Nonempty := by
  constructor
  · rintro ⟨e,inc,eq⟩
    exact ⟨e.val,G.mem_star.mpr ⟨(local_eq e.val inc).mp ⟨e.property,(color e i).mp eq⟩,inc⟩⟩
  · rintro ⟨e,he⟩
    obtain ⟨mem,inc⟩ := G.mem_star.mp he
    obtain ⟨sub,eq⟩ := (local_eq e inc).mpr mem
    exact ⟨⟨e,sub⟩,inc,(color _ i).mpr eq⟩

variable [Fintype E] [Fintype D] (A B : G.Painting D)

theorem hit_card (x : V) : (univ.filter fun i => A.hit i x).card = G.deg x := by
  symm
  apply card_bij (fun e _ => A.color e)
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _,e,(G.mem_star.mp he).2,rfl⟩
  · intro e he f hf eq
    exact A.proper (G.mem_star.mp he).2 (G.mem_star.mp hf).2 eq
  · intro i hi
    obtain ⟨e,inc,eq⟩ := (mem_filter.mp hi).2
    exact ⟨e,G.mem_star.mpr ⟨mem_univ _,inc⟩,eq⟩

theorem miss_total_eq (x : V) :
    (univ.filter fun i => ¬ A.hit i x).card = (univ.filter fun i => ¬ B.hit i x).card := by
  have a := card_filter_add_card_filter_not (s := univ) (fun i => A.hit i x)
  have b := card_filter_add_card_filter_not (s := univ) (fun i => B.hit i x)
  rw [A.hit_card] at a
  rw [B.hit_card] at b
  exact Nat.add_left_cancel (a.trans b.symm)

theorem coverage_total (S : Finset V) :
    (∑ i, A.coverage S i) = ∑ x ∈ S, G.deg x := by
  simp only [coverage,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simpa only [card_filter] using A.hit_card x

theorem coverage_total_eq (S : Finset V) :
    (∑ i, A.coverage S i) = ∑ i, B.coverage S i :=
  (A.coverage_total S).trans (B.coverage_total S).symm

end Painting
end
end MultiTotal.Graph
