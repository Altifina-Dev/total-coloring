import MultiRestore.Family

/-! The representative groups receive one request each. On the
union of the two shores of a padding graph, both directed requests
use the same exceptional names. A vertex belongs to at most three
requests even if the two families overlap. -/

namespace MultiTotal.Iteration

open Finset Restore
open scoped Classical
noncomputable section

variable {V E I J : Type} [Fintype I] [Fintype J] [DecidableEq V]
    (G : Graph V E) (D : Finset E) (B : J → Finset V)
    (L Z : I → Finset V) (X : I → Finset E)

def extras : Finset (Request V E) :=
  (univ.image fun j => recv D (B j)) ∪
  (univ.image fun i => (⟨L i ∪ Z i,X i,true⟩ : Request V E)) ∪
  (univ.image fun i => (⟨L i ∪ Z i,X i,false⟩ : Request V E))

theorem extras_recv (j : J) : recv D (B j) ∈ extras D B L Z X :=
  mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩))

theorem extras_out (i : I) : ⟨L i ∪ Z i,X i,true⟩ ∈ extras D B L Z X :=
  mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

theorem extras_into (i : I) : ⟨L i ∪ Z i,X i,false⟩ ∈ extras D B L Z X :=
  mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

theorem extras_valid {d p : ℕ} (big : 2 ≤ d) (pp : 2 ≤ p)
    (sb : ∀ j, (B j).card ≤ d^2) (sl : ∀ i, (L i ∪ Z i).card ≤ d^2)
    (sub : ∀ i, X i ⊆ D)
    (vb : ∀ j, ((recv D (B j)).volume G:ℝ) ≤ (d:ℝ)^2+d)
    (vl : ∀ i, ((recv (X i) (L i ∪ Z i)).volume G:ℝ) ≤ (d:ℝ)^2+d) :
    ∀ R ∈ extras D B L Z X,
      R.names ⊆ D ∧ R.Y.card ≤ d^p ∧ (R.volume G:ℝ) ≤ (d:ℝ)^2+d := by
  have room : d^2 ≤ d^p := pow_le_pow_right₀ (by omega : 1 ≤ d) pp
  intro R hR
  rcases mem_union.mp hR with first | into
  · rcases mem_union.mp first with reps | out
    · obtain ⟨j,_,rfl⟩ := mem_image.mp reps
      exact ⟨Subset.rfl,(sb j).trans room,vb j⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp out
      exact ⟨sub i,(sl i).trans room,vl i⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp into
    exact ⟨sub i,(sl i).trans room,vl i⟩

private theorem single_load (A : I → Request V E)
    (sep : Pairwise fun i j => Disjoint (A i).Y (A j).Y) (x : V) :
    ((univ.image A).filter fun R => x ∈ R.Y).card ≤ 1 := by
  apply card_le_one.mpr
  intro R hR S hS
  obtain ⟨a,hx⟩ := mem_filter.mp hR
  obtain ⟨b,hy⟩ := mem_filter.mp hS
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  obtain ⟨j,_,rfl⟩ := mem_image.mp b
  have eq : i = j := by
    by_contra ne
    exact disjoint_left.mp (sep ne) hx hy
  exact congrArg A eq

theorem extras_load (sepB : Pairwise fun i j => Disjoint (B i) (B j))
    (sepLZ : Pairwise fun i j => Disjoint (L i ∪ Z i) (L j ∪ Z j)) (x : V) :
    ((extras D B L Z X).filter fun R => x ∈ R.Y).card ≤ 3 := by
  have reps := single_load (fun j => recv D (B j)) sepB x
  have out := single_load (fun i => (⟨L i ∪ Z i,X i,true⟩ : Request V E)) sepLZ x
  have into := single_load (fun i => (⟨L i ∪ Z i,X i,false⟩ : Request V E)) sepLZ x
  rw [extras,filter_union,filter_union]
  exact (card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add reps out)) into)

theorem extras_few {d p : ℕ} (big : 2 ≤ d) (pp : 2 ≤ p)
    (sepB : Pairwise fun i j => Disjoint (B i) (B j))
    (sepLZ : Pairwise fun i j => Disjoint (L i ∪ Z i) (L j ∪ Z j)) :
    ∀ x, ((extras D B L Z X).filter fun R => x ∈ R.Y).card ≤ d^p := by
  have three : 3 ≤ d^2 := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left big 2)
  exact fun x => (extras_load D B L Z X sepB sepLZ x).trans
    (three.trans (pow_le_pow_right₀ (by omega : 1 ≤ d) pp))

end
end MultiTotal.Iteration
