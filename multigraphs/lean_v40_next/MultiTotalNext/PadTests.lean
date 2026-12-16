import MultiTotalNext.PadHost
import MultiTotalNext.RoundTrace

/-!
## Simultaneous tests before doubling

Count a neighbor once in a full neighborhood and once more for a
parallel pair. A vertex therefore occurs in at most its degree many
neighborhood tests. It also belongs to at most one padding graph and
to at most one of the tested sides.
-/

namespace MultiTotal.Graph

open Finset SimpleGraph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] (G : Graph V E)

def twinNeighbors (x : V) := univ.filter fun y => (G.bundle x y).card = 2

theorem twinNeighbors_symm {x y : V} (h : x ∈ G.twinNeighbors y) : y ∈ G.twinNeighbors x := by
  have eq : G.bundle x y = G.bundle y x := by
    ext e
    simp only [bundle, mem_filter]
    grind
  exact mem_filter.mpr ⟨mem_univ _, eq ▸ (mem_filter.mp h).2⟩

theorem neighbor_load (x : V) :
    ((G.view univ).neighborFinset x).card + (G.twinNeighbors x).card ≤ G.deg x := by
  have row : (G.view univ).neighborFinset x = univ.filter ((G.view univ).Adj x) := by
    ext y
    rw [mem_neighborFinset, mem_filter]
    simp
  have deg : G.deg x = ∑ y, (G.bundle x y).card := by
    have h := G.star_inside (mem_univ x)
    have full : G.inside univ = univ := by ext; simp [inside]
    rw [full] at h
    have none : G.bundle x x = ∅ := by ext; simp [bundle]
    rw [deg, h, ← sum_erase_add univ (fun y => (G.bundle x y).card) (mem_univ x), none,
      card_empty, Nat.add_zero]
  rw [row, twinNeighbors, deg, card_filter, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have lower (adj : (G.view univ).Adj x y) : 0 < (G.bundle x y).card := by
    have ne := adj.ne
    obtain ⟨e, _, he⟩ := adj
    refine card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, ne, ?_⟩⟩
    unfold Joins at he
    unfold Inc
    grind
  split_ifs with adj two two
  · omega
  · exact lower adj
  · omega
  · omega

variable {X Z : I → Type} [Fintype I] [∀ i, Fintype (X i)] [∀ i, Fintype (Z i)]
    (A : ∀ i, (X i ⊕ Z i) ↪ V) {d N : ℕ}

def padSet (i : I) := univ.map (A i)
def padSide (p : I × Bool) :=
  (univ.filter fun x : X p.1 ⊕ Z p.1 => x.isLeft = p.2).map (A p.1)

omit [Fintype V] [Fintype I] in
theorem padSide_sub (p : I × Bool) : padSide A p ⊆ padSet A p.1 :=
  map_subset_map.mpr (filter_subset _ _)

variable [DecidableEq V]

def padTests :=
  (univ.image (fun x => (G.view univ).neighborFinset x) ∪ univ.image G.twinNeighbors) ∪
    (univ.image (padSet A) ∪ univ.image (padSide A))

theorem padTests_nbr (x : V) : (G.view univ).neighborFinset x ∈ G.padTests A :=
  mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ x)))

theorem padTests_twin (x : V) : G.twinNeighbors x ∈ G.padTests A :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ x)))

theorem padTests_whole (i : I) : padSet A i ∈ G.padTests A :=
  mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))

theorem padTests_side (p : I × Bool) : padSide A p ∈ G.padTests A :=
  mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ p)))

private theorem image_load (f : V → Finset V) (x : V)
    (sym : ∀ {y}, x ∈ f y → y ∈ f x) :
    ((univ.image f).filter fun S => x ∈ S).card ≤ (f x).card := by
  apply le_trans _ (card_image_le (s := f x) (f := f))
  apply card_le_card
  intro S hs
  obtain ⟨h, hx⟩ := mem_filter.mp hs
  obtain ⟨y, _, rfl⟩ := mem_image.mp h
  exact mem_image_of_mem f (sym hx)

omit [Fintype V] in
private theorem image_once {J : Type} [Fintype J] (f : J → Finset V) (x : V)
    (unique : ∀ i j, x ∈ f i → x ∈ f j → i = j) :
    ((univ.image f).filter fun S => x ∈ S).card ≤ 1 := by
  apply card_le_one.mpr
  intro S hs T ht
  obtain ⟨s, sx⟩ := mem_filter.mp hs
  obtain ⟨t, tx⟩ := mem_filter.mp ht
  obtain ⟨i, _, rfl⟩ := mem_image.mp s
  obtain ⟨j, _, rfl⟩ := mem_image.mp t
  exact congrArg f (unique i j sx tx)

theorem padTests_load (sep : Separate A) (reg : ∀ x, G.deg x = d) (hd : 2 ≤ d) (x : V) :
    ((G.padTests A).filter fun S => x ∈ S).card ≤ 2 * d := by
  have nbr := image_load (fun y => (G.view univ).neighborFinset y) x (fun {y} h =>
    (mem_neighborFinset _ x y).mpr ((mem_neighborFinset _ y x).mp h).symm)
  have twin := image_load G.twinNeighbors x (fun h => G.twinNeighbors_symm h)
  have whole := image_once (padSet A) x (by
    intro i j hi hj
    obtain ⟨u, _, rfl⟩ := mem_map.mp hi
    obtain ⟨v, _, eq⟩ := mem_map.mp hj
    exact sep i j u v eq.symm)
  have side := image_once (padSide A) x (by
    rintro ⟨i, a⟩ ⟨j, b⟩ hi hj
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hi
    obtain ⟨v, hv, eq⟩ := mem_map.mp hj
    have e : A j v = A i u := eq
    obtain rfl := sep j i v u e
    obtain rfl := (A _).injective e
    exact Prod.ext rfl ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2))
  rw [padTests, filter_union, filter_union, filter_union]
  refine le_trans (card_union_le _ _) (le_trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)) ?_)
  have load := G.neighbor_load x
  rw [reg] at load
  omega

theorem padTests_size (np : 0 < N) (reg : ∀ x, G.deg x = d)
    (size : ∀ i, Fintype.card (X i ⊕ Z i) ≤ 2001 * N * d)
    (S : Finset V) (hs : S ∈ G.padTests A) :
    (S.card : ℝ) ≤ 2002 * N * d := by
  have le : 2001 * N * d ≤ 2002 * N * d :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have small : d ≤ 2002 * N * d := Nat.le_mul_of_pos_left _ (by positivity)
  have whole (i : I) : (padSet A i).card ≤ 2002 * N * d := by
    rw [padSet, card_map, card_univ]
    exact (size i).trans le
  suffices S.card ≤ 2002 * N * d by exact_mod_cast this
  rcases mem_union.mp hs with a | b
  · rcases mem_union.mp a with c | c <;> obtain ⟨x, _, rfl⟩ := mem_image.mp c
    · exact (Nat.le_add_right _ _).trans ((G.neighbor_load x).trans ((reg x).trans_le small))
    · exact (Nat.le_add_left _ _).trans ((G.neighbor_load x).trans ((reg x).trans_le small))
  · rcases mem_union.mp b with c | c
    · obtain ⟨i, _, rfl⟩ := mem_image.mp c
      exact whole i
    · obtain ⟨p, _, rfl⟩ := mem_image.mp c
      exact (card_le_card (padSide_sub A p)).trans (whole p.1)

end
end MultiTotal.Graph
