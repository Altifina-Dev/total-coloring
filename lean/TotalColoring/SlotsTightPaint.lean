import TotalColoring.SlotsTightIncidence

/-!
# Extending a partial coloring over disjoint groups

At a vertex only two kinds of old color matter. One occurs on an
incident edge, and the other occurs on a neighbor. Vertices outside
the chosen groups keep their old status, so the large pieces can
still be uncolored.
-/

namespace TotalColoring.Paint

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V Y : Type} {G : SimpleGraph V} {d : ℕ} (B : Paint G d)

def incident (x : V) (a : Fin (d + 2)) : Prop :=
  ∃ e : G.edgeSet, x ∈ e.val ∧ B.edge e = some a

def adjacentColor (x : V) (a : Fin (d + 2)) : Prop :=
  ∃ y, G.Adj x y ∧ B.vertex y = some a

def forbidden (x : V) : Finset (Fin (d + 2)) :=
  univ.filter fun a => B.incident x a ∨ B.adjacentColor x a

theorem fill (F : Y → Finset V) (color : Y → Fin (d + 2))
    (apart : ∀ p q v, v ∈ F p → v ∈ F q → p = q)
    (ok : ∀ p v, v ∈ F p → color p ∉ B.forbidden v)
    (valid : ∀ p q x y, x ∈ F p → y ∈ F q → G.Adj x y → color p ≠ color q) :
    ∃ B' : Paint G d, B'.edge = B.edge ∧
      (∀ p v, v ∈ F p → B'.vertex v = some (color p)) ∧
      ∀ v, (¬∃ p, v ∈ F p) → B'.vertex v = B.vertex v := by
  let f (v : V) := if h : ∃ p, v ∈ F p then some (color h.choose) else B.vertex v
  have onGroup (p : Y) (v : V) (hv : v ∈ F p) : f v = some (color p) := by
    have mem : ∃ p, v ∈ F p := ⟨p, hv⟩
    unfold f
    rw [dite_eq_left mem, apart _ p v mem.choose_spec hv]
  have keep (v : V) (h : ¬∃ p, v ∈ F p) : f v = B.vertex v := dite_eq_right h
  have proper (x y : V) (a) (adj : G.Adj x y) (hx : f x = some a) (hy : f y = some a) :
      False := by
    by_cases inX : ∃ p, x ∈ F p
    · obtain ⟨p, hp⟩ := inX
      rw [onGroup p x hp] at hx
      obtain rfl := Option.some.inj hx
      by_cases inY : ∃ q, y ∈ F q
      · obtain ⟨q, hq⟩ := inY
        rw [onGroup q y hq] at hy
        exact valid p q x y hp hq adj (Option.some.inj hy).symm
      rw [keep y inY] at hy
      exact ok p x hp (mem_filter.mpr ⟨mem_univ _, .inr ⟨y, adj, hy⟩⟩)
    rw [keep x inX] at hx
    by_cases inY : ∃ q, y ∈ F q
    · obtain ⟨q, hq⟩ := inY
      rw [onGroup q y hq] at hy
      obtain rfl := Option.some.inj hy
      exact ok q y hq (mem_filter.mpr ⟨mem_univ _, .inr ⟨x, adj.symm, hx⟩⟩)
    rw [keep y inY] at hy
    exact B.adjacent x y a adj hx hy
  have compatible (x : V) (e : G.edgeSet) (a) (inc : x ∈ e.val) (hx : f x = some a) :
      B.edge e ≠ some a := by
    by_cases inX : ∃ p, x ∈ F p
    · obtain ⟨p, hp⟩ := inX
      rw [onGroup p x hp] at hx
      obtain rfl := Option.some.inj hx
      exact fun he => ok p x hp (mem_filter.mpr ⟨mem_univ _, .inl ⟨e, inc, he⟩⟩)
    rw [keep x inX] at hx
    exact B.compatible x e a inc hx
  exact ⟨⟨f, B.edge, B.proper, proper, compatible⟩, rfl, onGroup, keep⟩

variable [Fintype V]

def exposed (x : V) : Finset V :=
  univ.filter fun y => ∃ adj : G.Adj x y,
    B.edge ⟨s(x, y), adj⟩ ≠ none ∨ B.vertex y ≠ none

theorem few_forbidden (x : V) : (B.forbidden x).card ≤ 2 * (B.exposed x).card := by
  let edgeAt (y : V) := if h : G.Adj x y then B.edge ⟨s(x, y), h⟩ else none
  let U := (B.exposed x).image edgeAt ∪ (B.exposed x).image B.vertex
  have bound : U.card ≤ (B.exposed x).card + (B.exposed x).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  rw [two_mul]
  apply le_trans _ bound
  apply card_le_card_of_injOn some
  · intro a ha
    rcases (mem_filter.mp ha).2 with ⟨e, inc, eq⟩ | ⟨y, adj, eq⟩
    · obtain ⟨y, h⟩ := Sym2.mem_iff_exists.mp inc
      have adj : G.Adj x y := G.mem_edgeSet.mp (h ▸ e.property)
      have same : (⟨s(x, y), adj⟩ : G.edgeSet) = e := Subtype.ext h.symm
      have mem : y ∈ B.exposed x :=
        mem_filter.mpr ⟨mem_univ _, adj, .inl (by rw [same, eq]; simp)⟩
      exact mem_union_left _ (mem_image.mpr ⟨y, mem, by simp only [edgeAt, dite_eq_left adj, same, eq]⟩)
    · have mem : y ∈ B.exposed x :=
        mem_filter.mpr ⟨mem_univ _, adj, .inr (by rw [eq]; simp)⟩
      exact mem_union_right _ (mem_image.mpr ⟨y, mem, eq⟩)
  · exact fun _ _ _ _ eq => Option.some.inj eq

end
end TotalColoring.Paint
