import MultiCopies.BaseCounts
import MultiCopies.Plan

/-! Extra virtual names may join padding vertices of different copies.
They lie outside the initial name set, so both induced virtual counts
and nonvirtual stars there come entirely from the original slices. -/

namespace MultiTotal.Layers

open Finset Division
open scoped Classical

variable {V E K F J C : Type} {G : Graph V E} {p : ℕ} [Fintype K]
    {P : Plan G J p} (T : Frame P C) (H : Graph (K × V) F) (real : F → Prop)
    (lab : (K × V) → F → Fin p → Bool) (virt : Finset F)

local notation "D" => (frame T H real lab virt)

theorem frame_pad (h : T.pad ⊆ P.X) : (D).pad ⊆ (plan P H real lab).X := by
  rintro ⟨k,x⟩ hx
  exact (plan_X P H real lab k x).mpr (h (mem_product.mp hx).2)

theorem frame_ends (h : ∀ e ∈ T.virtual, G.a e ∈ T.pad ∧ G.b e ∈ T.pad)
    (extra : ∀ e ∈ virt, (H.a e).2 ∈ T.pad ∧ (H.b e).2 ∈ T.pad) :
    ∀ e ∈ (D).virtual, (graph G H).a e ∈ (D).pad ∧ (graph G H).b e ∈ (D).pad := by
  rintro (⟨k,e⟩ | e) he
  · obtain ⟨left,right⟩ := h e (mem_product.mp (inl_mem_disjSum.mp he)).2
    exact ⟨mem_product.mpr ⟨mem_univ _,left⟩,mem_product.mpr ⟨mem_univ _,right⟩⟩
  · obtain ⟨left,right⟩ := extra e (inr_mem_disjSum.mp he)
    exact ⟨mem_product.mpr ⟨mem_univ _,left⟩,mem_product.mpr ⟨mem_univ _,right⟩⟩

variable [DecidableEq K] [DecidableEq E] [DecidableEq F]

theorem frame_virtual :
    (D).A ∩ (D).virtual = copies K F (T.A ∩ T.virtual) := by
  ext e
  rcases e with ⟨k,e⟩ | f <;> simp [frame]

theorem frame_nonvirtual :
    (D).A \ (D).virtual = copies K F (T.A \ T.virtual) := by
  ext e
  rcases e with ⟨k,e⟩ | f <;> simp [frame]

theorem frame_other
    (h : ∀ x ∈ T.pad, ((G.star (T.A \ T.virtual) x).card:ℝ) ≤ (T.D:ℝ)/(100*T.μ)) :
    ∀ x ∈ (D).pad, (((graph G H).star ((D).A \ (D).virtual) x).card:ℝ) ≤
      ((D).D:ℝ)/(100*(D).μ) := by
  rintro ⟨k,x⟩ hx
  rw [frame_nonvirtual,star_copies,card_map]
  exact h x (mem_product.mp hx).2

theorem frame_inside [Fintype E] [Fintype F]
    (h : ∀ S ⊆ T.pad, S.card ≤ T.n →
      2*((G.inside S ∩ (T.A ∩ T.virtual)).card:ℝ) ≤ 0.05*T.D*S.card) :
    ∀ S ⊆ (D).pad, S.card ≤ (D).n →
      2*(((graph G H).inside S ∩ ((D).A ∩ (D).virtual)).card:ℝ) ≤ 0.05*(D).D*S.card := by
  intro S sub sm
  rw [frame_virtual]
  exact inside_copies_bound G H (T.A ∩ T.virtual) h S sub sm

end MultiTotal.Layers
