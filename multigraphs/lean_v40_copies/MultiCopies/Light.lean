import MultiCopies.PlanParts
import MultiCopies.BaseCounts

/-!
Only the groups in a vertex's own copy can contribute to its initial
link count. Restricting the index set to that copy does not increase
its size. Each group's total degree is preserved exactly.
-/

namespace MultiTotal.Layers

open Finset Division Distribution
open scoped Classical

variable {V E K F J C : Type} {G : Graph V E} {p : ℕ} [Fintype K]

theorem links_copies (G : Graph V E) (H : Graph (K × V) F)
    (A : Finset E) (k : K) (x : V) (S : Finset (K × V)) :
    links (graph G H) (copies K F A) (k,x) S = links G A x (slice S k) := by
  simp only [links_star, star_copies, filter_map, card_map]
  apply congrArg (fun U : Finset E => (U.card:ℝ))
  ext e
  have eq : (graph G H).other (k,x) (.inl (k,e)) = (k,G.other x e) := by
    by_cases h : G.a e = x <;> simp [Graph.other,h]
  simp only [mem_filter, Function.comp_apply, edge_apply, eq, mem_slice]

variable [Fintype V] [DecidableEq V] [DecidableEq K]
    {P : Plan G J p} (T : Frame P C) (H : Graph (K × V) F) (real : F → Prop)
    (lab : (K × V) → F → Fin p → Bool) (virt : Finset F)

local notation "T₁" => frame T H real lab virt

theorem slice_reps (A : Finset E) (d : ℕ) (I : Finset (K × J)) (k : K) :
    slice (((T₁).layer (copies K F A) d).reps I) k =
      (T.layer A d).reps (slice I k) := by
  ext x
  simp only [mem_slice, Layer.reps, mem_biUnion]
  constructor
  · rintro ⟨⟨j,i⟩,hi,hx⟩
    rw [frame_B, mem_map_put] at hx
    obtain ⟨rfl,hx⟩ := hx
    exact ⟨i,hi,hx⟩
  · rintro ⟨i,hi,hx⟩
    refine ⟨(k,i),hi,?_⟩
    rw [frame_B, mem_map_put]
    exact ⟨rfl,hx⟩

theorem frame_total {η : ℝ}
    (total : ∀ i, (∑ x ∈ (T.layer T.A T.D).B i, ((G.star T.A x).card:ℝ)) ≤ 2*η*T.D^2) :
    ∀ i, (∑ x ∈ ((T₁).layer (T₁).A (T₁).D).B i, (((graph G H).star (T₁).A x).card:ℝ)) ≤
      2*η*(T₁).D^2 := by
  rintro ⟨k,i⟩
  change (∑ x ∈ ((T₁).layer (copies K F T.A) T.D).B (k,i),
    (((graph G H).star (copies K F T.A) x).card:ℝ)) ≤ 2*η*T.D^2
  rw [frame_B, sum_map]
  simpa only [put_apply, star_copies, card_map] using total i

theorem frame_light
    (light : ∀ I : Finset J, I.card ≤ 4*T.μ → ∀ x ∈ P.X, x ∉ T.pad →
      links G T.A x ((T.layer T.A T.D).reps I) ≤ 0.75*T.D) :
    ∀ I : Finset (K × J), I.card ≤ 4*(T₁).μ → ∀ x ∈ (plan P H real lab).X, x ∉ (T₁).pad →
      links (graph G H) (T₁).A x (((T₁).layer (T₁).A (T₁).D).reps I) ≤ 0.75*(T₁).D := by
  rintro I few ⟨k,x⟩ hx out
  change links (graph G H) (copies K F T.A) (k,x)
    (((T₁).layer (copies K F T.A) T.D).reps I) ≤ 0.75*T.D
  rw [links_copies, slice_reps]
  exact light (slice I k) ((slice_card_le I k).trans few) x
    ((plan_X P H real lab k x).mp hx) (fun h => out (mem_product.mpr ⟨mem_univ _,h⟩))

end MultiTotal.Layers
