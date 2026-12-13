import TotalColoring.Retain

/-!
# Images of vertices and edges

Both statements use the original vertex type. The edge statement permits
either ordering of the endpoints of an undirected edge.
-/

namespace TotalColoring.Retained

open SimpleGraph Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T : Finset V} (R : Retained G S T)

theorem image : univ.map R.C.inclusion.toEmbedding = S ∪ T := by
  rw [← R.union, map_union, R.left, R.right]

theorem vertex (v : V) : (∃ x, R.C.inclusion x = v) ↔ v ∈ S ∪ T := by
  rw [← R.image, mem_map]
  simp only [mem_univ, true_and]
  rfl

theorem inside (x : Fin R.C.n) : R.C.inclusion x ∈ S ∪ T :=
  (R.vertex _).mp ⟨x, rfl⟩

theorem endpoints (e : G.edgeSet) (u v : V) (eq : e.val = s(u, v))
    (a : R.C.H.edgeSet) (hit : R.C.inclusion.toLineGraphEmbedding a = e) :
    ∃ x y, R.C.inclusion x = u ∧ R.C.inclusion y = v ∧ R.C.H.Adj x y := by
  obtain ⟨a, ha⟩ := a
  induction a using Sym2.inductionOn with
  | _ x y =>
    have pair : s(R.C.inclusion x, R.C.inclusion y) = s(u, v) :=
      (congrArg Subtype.val hit).trans eq
    rcases Sym2.eq_iff.mp pair with h | h
    · exact ⟨x, y, h.1, h.2, ha⟩
    · exact ⟨y, x, h.2, h.1, (R.C.H.mem_edgeSet.mp ha).symm⟩

theorem edge (e : G.edgeSet) (u v : V) (eq : e.val = s(u, v)) :
    (∃ a, R.C.inclusion.toLineGraphEmbedding a = e) ↔
      (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S) := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨x, y, rfl, rfl, h⟩ := R.endpoints e u v eq a ha
    rw [R.mem_left, R.mem_right, R.mem_right, R.mem_left]
    exact ((R.adj x y).mp h).2
  · intro h
    have hu : u ∈ S ∪ T := mem_union.mpr (h.imp And.left And.left)
    have hv : v ∈ S ∪ T := mem_union.mpr (h.symm.imp And.right And.right)
    obtain ⟨x, rfl⟩ := (R.vertex u).mpr hu
    obtain ⟨y, rfl⟩ := (R.vertex v).mpr hv
    rw [R.mem_left, R.mem_right, R.mem_right, R.mem_left] at h
    have adj : R.C.H.Adj x y := (R.adj x y).mpr ⟨G.mem_edgeSet.mp (eq ▸ e.property), h⟩
    exact ⟨⟨s(x, y), adj⟩, Subtype.ext eq.symm⟩

noncomputable def equiv (eq : S = T) : R.C.H ≃g G.induce (S : Set V) := by
  let f : Fin R.C.n → ↥(S : Set V) := fun x => ⟨R.C.inclusion x,
    (R.mem_left x).mpr (by rw [R.left_univ eq]; exact mem_univ _)⟩
  have inj : Function.Injective f := fun _ _ h =>
    R.C.inclusion.injective (congrArg Subtype.val h)
  have onto : Function.Surjective f := by
    intro v
    obtain ⟨x, hx⟩ := (R.vertex v.val).mpr (mem_union_left _ v.property)
    exact ⟨x, Subtype.ext hx⟩
  exact { toEquiv := Equiv.ofBijective f ⟨inj, onto⟩
          map_rel_iff' := fun {x y} => ⟨R.induced eq x y, fun h => ((R.adj x y).mp h).1⟩ }

theorem maps (eq : S = T) (x : Fin R.C.n) :
    (R.equiv eq x).val = R.C.inclusion x := rfl

end TotalColoring.Retained
