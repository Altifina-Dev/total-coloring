import MultiAttach.Part
import MultiAttach.Internal
import MultiAttach.Transport

/-! Redirect the boundary ends and install every local graph on
a disjoint block of vertices, preserving the original edge names. -/

namespace MultiTotal.Attach

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} {C F : I → Type}
    (G : Graph V E) (loc : V → Option (Σ i, C i)) (sep : Separate G loc)
    (H : ∀ i, Graph (C i) (F i))

def assemble : Graph (V ⊕ Σ i, C i) (E ⊕ Σ i, F i) :=
  (push G (target loc) sep.ok).overlay (blocks V H)

local notation "A" => assemble G loc sep H
local notation "B" => block V C
local notation "u" => node V C

variable [Fintype V] [Fintype E] [Fintype I] [∀ i, Fintype (F i)]

def load (i : I) (x : C i) := ∑ v ∈ fiber loc ⟨i,x⟩, G.deg v

theorem degree_left (x : V) :
    (A).deg (.inl x) = if loc x = none then G.deg x else 0 := by
  rw [assemble,Graph.overlay_deg,blocks_left,add_zero,push_deg]
  refine Eq.trans (sum_congr (s₂ := if loc x = none then {x} else ∅) ?_
    (fun _ _ => rfl)) ?_
  · ext v
    by_cases h : loc x = none <;> simp [target_left,h]
  · split <;> simp

theorem degree_node (i : I) (x : C i) :
    (A).deg ((u) i x) = load G loc i x + (H i).deg x := by
  rw [assemble,Graph.overlay_deg,blocks_degree,push_deg]
  refine congrArg (· + (H i).deg x) (sum_congr ?_ (fun _ _ => rfl))
  ext v
  simp only [mem_filter,mem_univ,true_and,mem_fiber]
  exact target_right loc v ⟨i,x⟩

omit [Fintype V] in
theorem bundle_node (i : I) (x y : C i) :
    ((H i).bundle x y).card ≤ ((A).bundle ((u) i x) ((u) i y)).card := by
  rw [assemble,Graph.overlay_bundle,blocks_bundle]
  exact Nat.le_add_left _ _

omit [Fintype V] in
theorem restore {p : ℕ} {c : E ⊕ (Σ i, F i) → Fin p}
    (hc : ∀ x, Set.InjOn c ((A).star univ x)) :
    ∀ x, Set.InjOn (fun e => c (.inl e)) (G.star univ x) :=
  transport G (target loc) sep.ok (blocks V H) hc

variable [∀ i, Fintype (C i)]

theorem boundary (i : I) :
    ((A).boundary ((B) i)).card = (G.boundary (part loc i)).card := by
  rw [assemble,overlay_boundary,blocks_boundary,card_empty,add_zero,push_boundary]
  apply congrArg Finset.card
  apply congrArg G.boundary
  ext v
  simp [part]

theorem outward (i : I) (x : C i) :
    ((A).star ((A).boundary ((B) i)) ((u) i x)).card ≤ load G loc i x := by
  rw [assemble,overlay_boundary_star,blocks_boundary,Graph.star,Graph.star,filter_empty,
    card_empty,add_zero]
  have sub : (push G (target loc) sep.ok).boundary ((B) i) ⊆ univ := subset_univ _
  refine (card_le_card (filter_subset_filter _ sub)).trans ?_
  change (push G (target loc) sep.ok).deg (.inr ⟨i,x⟩) ≤ _
  rw [push_deg]
  apply le_of_eq
  refine sum_congr ?_ (fun _ _ => rfl)
  ext v
  simp [mem_fiber,target_right]

theorem closed (i : I) (x : C i) (zero : load G loc i x = 0) :
    (A).star univ ((u) i x) ⊆ (A).inside ((B) i) := by
  have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero ((outward G loc sep H i x).trans_eq zero))
  intro e he
  obtain ⟨_,inc⟩ := (A).mem_star.mp he
  have stays := (node_mem_block V C i i x).mpr rfl
  have no : e ∉ (A).boundary ((B) i) :=
    fun h => notMem_empty e (empty ▸ ((A).mem_star.mpr ⟨h,inc⟩))
  simp only [Graph.boundary,mem_filter,mem_univ,true_and,not_not] at no
  simp only [Graph.inside,mem_filter,mem_univ,true_and]
  unfold Graph.Inc at inc
  grind

end
end MultiTotal.Attach
