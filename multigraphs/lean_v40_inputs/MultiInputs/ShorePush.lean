import MultiInputs.Pad

/-! Projection preserves incidence at a shore when every vertex of
the two shores has a singleton fiber. -/

namespace MultiTotal.Inputs

open Finset Graph TotalColoring.Host Prepare
open scoped Classical
noncomputable section

theorem push_shore {V E W : Type} [Fintype E] (G : Graph V E) (A : Finset E)
    (f : V → W) (good : ∀ e ∈ A, f (G.a e) ≠ f (G.b e))
    (L Z : Finset V) (L' Z' : Finset W)
    (left_map : ∀ x, f x ∈ L' ↔ x ∈ L)
    (right_map : ∀ z ∈ Z', ∃ x ∈ Z, f x = z)
    (oneL : ∀ x ∈ L, ∀ y, f y = f x → y = x)
    (oneZ : ∀ x ∈ Z, ∀ y, f y = f x → y = x)
    (crossing : ∀ z ∈ Z, ∀ e ∈ G.star univ z, G.other z e ∈ L)
    (simple : ∀ z ∈ Z, Set.InjOn (G.other z) ↑(G.star univ z))
    (D : Finset ↥A) :
    let H := G.push A f good
    (∀ z ∈ Z', ∀ e ∈ H.star D z, H.other z e ∈ L') ∧
    (∀ z ∈ Z', Set.InjOn (H.other z) ↑(H.star D z)) := by
  let H := G.push A f good
  have lift (x) (hx : x ∈ Z) (e : ↥A) (he : e ∈ H.star D (f x)) :
      e.val ∈ G.star univ x :=
    G.mem_star.mpr ⟨mem_univ _,(G.push_inc_iff A f good (oneZ x hx) e).mp
      (H.mem_star.mp he).2⟩
  constructor
  · intro z hz e he
    obtain ⟨x,hx,rfl⟩ := right_map z hz
    rw [G.push_other A f good (oneZ x hx),left_map]
    exact crossing x hx e.val (lift x hx e he)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := right_map z hz
    intro e he q hq eq
    rw [G.push_other A f good (oneZ x hx),G.push_other A f good (oneZ x hx)] at eq
    refine Subtype.ext (simple x hx (lift x hx e he) (lift x hx q hq) ?_)
    exact oneL _ (crossing x hx _ (lift x hx q hq)) _ eq

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    (B : Packing C G μ d θ) (N : ℕ)

theorem side_isolated (i : C.K) (b : Bool) (x : G.PadVertex C.pads N d)
    (hx : x ∈ padSide (G.padEmbed C.pads N d) (i,b)) :
    ∀ y, B.project y = B.project x → y = x := by
  obtain ⟨u,_,rfl⟩ := mem_map.mp hx
  exact B.isolated ((C.pad_inner G _).mp ((inner_univ_iff _ _).mpr ⟨i,u,rfl⟩)).1

theorem project_side (i : C.K) (b : Bool) (x : G.PadVertex C.pads N d) :
    B.project x ∈ padSide (padMap B N) (i,b) ↔
      x ∈ padSide (G.padEmbed C.pads N d) (i,b) := by
  constructor
  · intro hx
    obtain ⟨u,hu,eq⟩ := mem_map.mp hx
    have mem : G.padEmbed C.pads N d i u ∈ padSide (G.padEmbed C.pads N d) (i,b) :=
      mem_map.mpr ⟨u,hu,rfl⟩
    exact (side_isolated B N i b _ mem x eq.symm).symm ▸ mem
  · intro hx
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨u,hu,rfl⟩

theorem side_preimage (i : C.K) (b : Bool) (z : B.Point (C.Aux G N d))
    (hz : z ∈ padSide (padMap B N) (i,b)) :
    ∃ x ∈ padSide (G.padEmbed C.pads N d) (i,b), B.project x = z := by
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
  exact ⟨_,mem_map.mpr ⟨u,hu,rfl⟩,rfl⟩

end
end MultiTotal.Inputs
