import MultiMain.StageDirected

/-! Each trial affects only tests meeting the vertex or one of its
neighbors along an available edge. These bounds are independent of
the total number of copies. -/

namespace MultiTotal.Stage

open Finset
open scoped Classical
noncomputable section

variable {V E J : Type} {G : Graph V E} {D : Finset E}

def near (G : Graph V E) (D : Finset E) (x : V) :=
  insert x ((G.star D x).image (G.other x))

theorem near_symm {x y : V} (h : x ∈ near G D y) : y ∈ near G D x := by
  rcases mem_insert.mp h with rfl | he
  · exact mem_insert_self _ _
  obtain ⟨e, hy, rfl⟩ := mem_image.mp he
  obtain ⟨hd, inc⟩ := G.mem_star.mp hy
  obtain ⟨ne, hit⟩ := G.other_spec inc
  exact mem_insert_of_mem (mem_image.mpr
    ⟨e, G.mem_star.mpr ⟨hd,hit⟩, opposite_eq hit inc ne⟩)

def touch (G : Graph V E) (D : Finset E) (Y : Finset V) := Y.biUnion (near G D)

theorem read_enter {S : V → Finset E} (sub : ∀ x, S x ⊆ G.star D x)
    (B : Finset E) (Y : Finset V) :
    Reads S (enter G B Y) (touch G D Y) := by
  intro x e he h
  exact mem_biUnion.mpr ⟨_, h.2, near_symm (mem_insert_of_mem
    (mem_image.mpr ⟨e, sub x he, rfl⟩))⟩

theorem read_leave (G : Graph V E) (D B : Finset E) (Y : Finset V) (S : V → Finset E) :
    Reads S (leave B Y) (touch G D Y) :=
  fun x _ _ h => mem_biUnion.mpr ⟨x, h.2, mem_insert_self _ _⟩

variable {d n : ℕ}

theorem near_size (deg : ∀ x, (G.star D x).card ≤ d) (x : V) :
    (near G D x).card ≤ d + 1 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (deg x)))

theorem touch_size (deg : ∀ x, (G.star D x).card ≤ d) {Y : Finset V} (size : Y.card ≤ n) :
    (touch G D Y).card ≤ n * (d+1) := by
  refine card_biUnion_le.trans ((sum_le_sum (fun y _ => near_size deg y)).trans ?_)
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ size

theorem touch_count (deg : ∀ x, (G.star D x).card ≤ d)
    (T : Finset J) (Y : J → Finset V)
    (load : ∀ y, (T.filter fun j => y ∈ Y j).card ≤ n) (x : V) :
    (T.filter fun j => x ∈ touch G D (Y j)).card ≤ n * (d+1) := by
  let row (y : V) := T.filter fun j => y ∈ Y j
  have sub : T.filter (fun j => x ∈ touch G D (Y j)) ⊆ (near G D x).biUnion row := by
    intro j hj
    obtain ⟨ht, hx⟩ := mem_filter.mp hj
    obtain ⟨y, hy, adj⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨y, near_symm adj, mem_filter.mpr ⟨ht,hy⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum (fun y _ => load y)).trans ?_))
  rw [sum_const, smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (near_size deg x)

end
end MultiTotal.Stage
