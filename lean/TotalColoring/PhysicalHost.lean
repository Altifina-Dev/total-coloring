import TotalColoring.HostBase

/-! The physical graph on the host vertex set. Its only edges are
the images of the kept original edges. Every edge of the replacement
host at an exterior vertex belongs to this graph. -/

namespace TotalColoring.Host.Parts

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V I : Type} (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : ℝ} {d : ℕ}

abbrev physical (L : ℝ) (d : ℕ) :=
  (P.keep G).map (.inl : V ↪ P.Vertex G L d)

theorem physical_le (R : P.Rows G L d) : P.physical G L d ≤ P.host G R := by
  intro u v edge
  obtain ⟨x, y, h, rfl, rfl⟩ := (map_adj (.inl : V ↪ P.Vertex G L d) _ _ _).mp edge
  exact (P.original_adj G R _ _).mpr h

theorem physical_at (R : P.Rows G L d) {x : V} (hx : P.exterior x)
    (y : P.Vertex G L d) (edge : (P.host G R).Adj (.inl x) y) :
    (P.physical G L d).Adj (.inl x) y := by
  rcases edge with edge | edge
  · rcases y with y | p | z
    · exact (map_adj_apply (f := (.inl : V ↪ P.Vertex G L d))).mpr edge
    · exact edge.elim
    · exact edge.elim
  · rcases P.virtuals_adj G R edge with ⟨i, a, z, eq, _, _⟩ | ⟨i, a, z, _, eq, _⟩
    · rcases a with a | p | b
      · have same : x = a.val := Sum.inl.inj eq
        exact (hx i (same.symm ▸ a.property)).elim
      · exact (Sum.inl_ne_inr eq).elim
      · exact (Sum.inl_ne_inr eq).elim
    · exact (Sum.inl_ne_inr eq).elim

variable [Fintype I]

def familyImage {Z : Type} (j : V ↪ Z) := univ.image fun i => (P.part i).map j

theorem image_mem {Z : Type} (j : V ↪ Z) (i : I) :
    (P.part i).map j ∈ P.familyImage j := mem_image.mpr ⟨i, mem_univ _, rfl⟩

theorem image_disjoint {Z : Type} (j : V ↪ Z) :
    ∀ U ∈ P.familyImage j, ∀ T ∈ P.familyImage j, U ≠ T → Disjoint U T := by
  intro U hu T ht ne
  obtain ⟨i, _, rfl⟩ := mem_image.mp hu
  obtain ⟨k, _, rfl⟩ := mem_image.mp ht
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
  obtain ⟨y, hy, eq⟩ := mem_map.mp hw
  obtain rfl := j.injective eq
  exact ne (congrArg (fun i => (P.part i).map j) (P.unique hx hy))

theorem image_exterior {Z : Type} (j : V ↪ Z) {x : V} (hx : P.exterior x) :
    ∀ U ∈ P.familyImage j, j x ∉ U := by
  intro U hu edge
  obtain ⟨i, _, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, eq⟩ := mem_map.mp edge
  exact hx i (j.injective eq ▸ hy)

end
end TotalColoring.Host.Parts
