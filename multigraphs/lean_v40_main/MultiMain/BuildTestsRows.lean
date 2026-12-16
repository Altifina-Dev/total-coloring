import MultiMain.StageChoices

/-!
# Neighborhood tests on a spanning set of named edges

Use the row of neighbors and its subset of neighbors joined by a second
edge. A test may restrict the available names separately at each center.
The full graph bounds how often any vertex can occur among these rows.
-/

namespace MultiTotal.Stage.TestBuild

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {G : Graph V E} {D M : Finset E}

private theorem toward_iff {x y : V} {e : E} :
    e ∈ toward G D x y ↔ e ∈ D ∧ x ≠ y ∧ G.Inc x e ∧ G.Inc y e := by
  rw [toward, mem_filter, G.mem_star]
  constructor
  · rintro ⟨⟨he,hx⟩,rfl⟩
    obtain ⟨ne,hy⟩ := G.other_spec hx
    exact ⟨he,ne,hx,hy⟩
  · rintro ⟨he,ne,hx,hy⟩
    exact ⟨⟨he,hx⟩,opposite_eq hx hy ne.symm⟩

private theorem reverse_sub (sub : M ⊆ D) (x y : V) :
    toward G M x y ⊆ toward G D y x := by
  intro e he
  obtain ⟨h,ne,hx,hy⟩ := toward_iff.mp he
  exact toward_iff.mpr ⟨sub h,ne.symm,hy,hx⟩

variable [Fintype V] {d N m n : ℕ}

theorem toward_le (sub : M ⊆ D) (mu : (G.spanning D).mu ≤ 2) (x y : V) :
    (toward G M x y).card ≤ 2 := by
  refine le_trans ?_ (((G.spanning D).bundle_le x y).trans mu)
  refine le_trans (card_le_card ?_) (card_image_le (f := Subtype.val))
  intro e he
  obtain ⟨hm,ends⟩ := toward_iff.mp he
  exact mem_image.mpr ⟨⟨e,sub hm⟩,mem_filter.mpr ⟨mem_univ _,ends⟩,rfl⟩

def row (G : Graph V E) (D : Finset E) (k : ℕ) (y : V) :=
  univ.filter fun x => k ≤ (toward G D y x).card

theorem row_size (G : Graph V E) (D : Finset E) (y : V) :
    (row G D 1 y).card + (row G D 2 y).card ≤ (G.star D y).card := by
  have maps : (↑(G.star D y) : Set E).MapsTo (G.other y) ↑(univ : Finset V) :=
    fun _ _ => mem_univ _
  rw [row, row, card_filter, card_filter, ← sum_add_distrib, card_eq_sum_card_fiberwise maps]
  apply sum_le_sum
  intro x _
  change (if 1 ≤ (toward G D y x).card then 1 else 0) +
      (if 2 ≤ (toward G D y x).card then 1 else 0) ≤ (toward G D y x).card
  split_ifs <;> omega

theorem covered (sub : M ⊆ D) (mu : (G.spanning D).mu ≤ 2) {y : V}
    (cap : (G.star M y).card ≤ m) {T : Finset (Finset V)}
    (one : row G M 1 y ∈ T) (two : row G M 2 y ∈ T) : Covers G M T y m := by
  refine ⟨_,one,_,two,(row_size G M y).trans cap,?_⟩
  intro x
  have rev := card_le_card (reverse_sub (G := G) (M := M) Subset.rfl x y)
  have size := toward_le sub mu x y
  simp only [row, mem_filter, mem_univ, true_and]
  split_ifs <;> omega

variable [DecidableEq V]

structure Limited (T : Finset (Finset V)) (n m : ℕ) : Prop where
  size : ∀ U ∈ T, U.card ≤ n
  few : ∀ x, (T.filter fun U => x ∈ U).card ≤ m

omit [Fintype V] in
theorem Limited.union {S T : Finset (Finset V)} {k : ℕ}
    (a : Limited S n m) (b : Limited T n k) : Limited (S ∪ T) n (m+k) := by
  constructor
  · intro U hu
    exact (mem_union.mp hu).elim (a.size U) (b.size U)
  · intro x
    rw [filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add (a.few x) (b.few x))

def rows (G : Graph V E) (W : V → Finset E) :=
  univ.image (fun y => row G (W y) 1 y) ∪ univ.image (fun y => row G (W y) 2 y)

theorem rows_limited (deg : ∀ x, (G.star D x).card ≤ d) (dn : d ≤ n)
    (W : V → Finset E) (sub : ∀ y, W y ⊆ D) : Limited (rows G W) n d := by
  have small (y : V) : (row G (W y) 1 y).card + (row G (W y) 2 y).card ≤ n :=
    (row_size G _ y).trans ((card_le_card (filter_subset_filter _ (sub y))).trans
      ((deg y).trans dn))
  constructor
  · intro U hu
    rcases mem_union.mp hu with left | right
    · obtain ⟨y,_,rfl⟩ := mem_image.mp left
      exact (Nat.le_add_right _ _).trans (small y)
    · obtain ⟨y,_,rfl⟩ := mem_image.mp right
      exact (Nat.le_add_left _ _).trans (small y)
  · intro x
    have load (k : ℕ) :
        ((univ.image (fun y => row G (W y) k y)).filter fun U => x ∈ U).card ≤
          (row G D k x).card := by
      refine le_trans (card_le_card ?_) (card_image_le (f := fun y => row G (W y) k y))
      intro U hu
      obtain ⟨hu,hx⟩ := mem_filter.mp hu
      obtain ⟨y,_,rfl⟩ := mem_image.mp hu
      have count : k ≤ (toward G (W y) y x).card := (mem_filter.mp hx).2
      have adj : y ∈ row G D k x :=
        mem_filter.mpr ⟨mem_univ _,count.trans (card_le_card (reverse_sub (sub y) y x))⟩
      exact mem_image_of_mem _ adj
    rw [rows, filter_union]
    exact (card_union_le _ _).trans ((Nat.add_le_add (load 1) (load 2)).trans
      ((row_size G D x).trans (deg x)))

theorem rows_cover (mu : (G.spanning D).mu ≤ 2)
    {W : V → Finset E} {T : Finset (Finset V)} (inc : rows G W ⊆ T)
    {y : V} (eq : W y = M) (sub : M ⊆ D) (cap : (G.star M y).card ≤ m) :
    Covers G M T y m := by
  subst M
  exact covered sub mu cap
    (inc (mem_union_left _ (mem_image_of_mem _ (mem_univ y))))
    (inc (mem_union_right _ (mem_image_of_mem _ (mem_univ y))))

end
end MultiTotal.Stage.TestBuild
