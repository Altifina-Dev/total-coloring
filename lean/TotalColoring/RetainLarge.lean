import TotalColoring.RetainImage
import TotalColoring.ExtractionTypes

/-!
# Transporting the large-core witness

The embedding of the extraction graph sends its retained edges into the
numbered piece. Walks map injectively, preserving length and both endpoints.
-/

namespace TotalColoring.Retained

open SimpleGraph Finset Extraction
open scoped Classical

variable {V Z : Type} {G : SimpleGraph V} {S T : Finset V} (R : Retained G S T)
  [Fintype Z] {H : SimpleGraph Z} [DecidableRel H.Adj] {d i j ℓ : ℕ} {L r : ℝ} {σ α : ℕ → ℝ}
  {C : CleanCover H d L r σ i} {X : Finset (Z ⊕ Z)}

variable (f : Z ↪ V) (embed : ∀ x y, H.Adj x y ↔ G.Adj (f x) (f y))
    (hs : S = (C.part X).map f) (ht : T = (C.part (C.p X)).map f)

include embed hs ht in
theorem lift :
    ∃ g : (C.retainedGraph X).Copy R.C.H, ∀ u, R.C.inclusion (g u) = f u.val := by
  have inside (u : C.core X) : f u.val ∈ S ∪ T := by
    rw [hs, ht, ← map_union]
    exact mem_map_of_mem f u.property
  choose g hg using fun u : C.core X => (R.vertex _).mpr (inside u)
  have inj : Function.Injective g := by
    intro u v eq
    apply Subtype.ext
    apply f.injective
    rw [← hg, ← hg, eq]
  have left (u : C.core X) (hu : u.val ∈ C.part X) : g u ∈ R.X := by
    apply (R.mem_left _).mp
    rw [hg, hs]
    exact mem_map_of_mem f hu
  have right (u : C.core X) (hu : u.val ∈ C.part (C.p X)) : g u ∈ R.Y := by
    apply (R.mem_right _).mp
    rw [hg, ht]
    exact mem_map_of_mem f hu
  have step : ∀ {u v}, (C.retainedGraph X).Adj u v → R.C.H.Adj (g u) (g v) := by
    rintro u v ⟨h, p⟩
    rw [R.adj, hg, hg]
    refine ⟨(embed _ _).mp h, ?_⟩
    rcases p with p | p
    · exact .inl ⟨left _ p.1, right _ p.2⟩
    · exact .inr ⟨right _ p.2, left _ p.1⟩
  exact ⟨⟨⟨g, step⟩, inj⟩, hg⟩

include hs ht in
private theorem onto (g : (C.retainedGraph X).Copy R.C.H)
    (hg : ∀ u, R.C.inclusion (g u) = f u.val) : Function.Surjective g := by
  intro x
  have im : (C.core X).map f = S ∪ T := by rw [hs, ht, CleanCover.core, map_union]
  have hx := R.inside x
  rw [← im] at hx
  obtain ⟨z, hz, eq⟩ := mem_map.mp hx
  exact ⟨⟨z, hz⟩, R.C.inclusion.injective ((hg _).trans eq)⟩

include embed hs ht in
theorem large_degree (large : Large C X α j ℓ) :
    let _ := R.C.adj
    ∀ x, (1 - α j) * d ≤ (R.C.H.degree x : ℝ) := by
  let _ := R.C.adj
  obtain ⟨g, hg⟩ := R.lift f embed hs ht
  intro _ x
  obtain ⟨u, rfl⟩ := R.onto f hs ht g hg x
  have deg : (C.retainedGraph X).degree u ≤ R.C.H.degree (g u) := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine card_le_card_of_injOn g ?_ g.injective.injOn
    intro v hv
    exact (R.C.H.mem_neighborFinset _ _).mpr
      (g.toHom.map_adj (((C.retainedGraph X).mem_neighborFinset _ _).mp hv))
  exact (large.degree u).trans (by exact_mod_cast deg)

include embed hs ht in
theorem large_walks (large : Large C X α j ℓ) :
    let _ := R.C.adj
    ∀ x y, R.C.shape.admissible x y →
      (R.C.shape.size : ℝ) ^ (ℓ - 1) / j ≤ ((R.C.H.finsetWalkLength ℓ x y).card : ℝ) := by
  let _ := R.C.adj
  obtain ⟨g, hg⟩ := R.lift f embed hs ht
  intro _ x y hxy
  obtain ⟨u, rfl⟩ := R.onto f hs ht g hg x
  obtain ⟨v, rfl⟩ := R.onto f hs ht g hg y
  obtain ⟨hu, hv⟩ := (R.admissible _ _).mp hxy
  rw [← R.mem_left, hg, hs, mem_map'] at hu
  rw [← R.mem_right, hg, ht, mem_map'] at hv
  have size : R.C.shape.size = C.size X := by
    rw [R.shape_size, hs, ht, card_map, card_map]
    rfl
  have count : ((C.retainedGraph X).finsetWalkLength ℓ u v).card ≤
      (R.C.H.finsetWalkLength ℓ (g u) (g v)).card := by
    refine card_le_card_of_injOn (Walk.map g.toHom) ?_
      (Walk.map_injective_of_injective (f := g.toHom) g.injective u v).injOn
    intro p hp
    exact mem_finsetWalkLength_iff.mpr ((p.length_map _).trans (mem_finsetWalkLength_iff.mp hp))
  rw [size, div_eq_mul_inv, mul_comm, ← one_div]
  exact (large.walks u v hu hv).trans (by exact_mod_cast count)

end TotalColoring.Retained
