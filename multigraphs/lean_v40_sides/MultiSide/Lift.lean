import MultiAttach.Join
import MultiAttach.Marked
import MultiDivision.Spoke

/-!
# Spokes and original edge names after simultaneous attachment

The original incidences at a representative are exactly its assigned
load. Zero load at the center therefore rules out every original name
there. The index of either endpoint of an added edge determines its
whole block, so the local classification of added edges still applies.
-/

namespace MultiTotal.Side

open Finset Graph Attach
open scoped Classical
noncomputable section

def realEdges (E D : Type) [Fintype E] : Finset (E ⊕ D) :=
  univ.map Function.Embedding.inl

@[simp] theorem real_left {E D : Type} [Fintype E] (e : E) :
    Sum.inl e ∈ realEdges E D := mem_map.mpr ⟨e,mem_univ _,rfl⟩

@[simp] theorem real_right {E D : Type} [Fintype E] (e : D) :
    Sum.inr e ∉ realEdges E D := by
  intro h
  obtain ⟨_,_,eq⟩ := mem_map.mp h
  exact Sum.inl_ne_inr eq

variable {V E I : Type} {C F : I → Type}
    [Fintype V] [Fintype E] [Fintype I] [∀ i, Fintype (F i)]
    (G : Graph V E) (loc : V → Option (Σ i, C i)) (sep : Separate G loc)
    (H : ∀ i, Graph (C i) (F i)) (i : I)

local notation "K" => assemble G loc sep H
local notation "u" => node V C i
local notation "R" => realEdges E (Σ j, F j)

theorem real_degree (x : C i) :
    ((K).star (R) ((u) x)).card = load G loc i x := by
  have total := degree_node G loc sep H i x
  rw [assemble,overlay_deg,blocks_degree] at total
  rw [realEdges,assemble,overlay_marked_star]
  exact Nat.add_right_cancel total

theorem lift_missing (A B : Finset (C i)) (p : ℕ) :
    (∑ x ∈ A.map (u) ∪ B.map (u), (p - (K).deg x)) =
      ∑ x ∈ A ∪ B, (p - (load G loc i x + (H i).deg x)) := by
  rw [← map_union,sum_map]
  exact sum_congr rfl fun x _ => by rw [degree_node]

theorem lift_data {A B : Finset (C i)} {z : C i} (data : SpokeData (H i) ∅ A B z)
    (zero : load G loc i z = 0) :
    SpokeData (K) (R) (A.map (u)) (B.map (u)) ((u) z) := by
  let _ : DecidableEq (V ⊕ Σ j, C j) := Classical.typeDecidableEq _
  have empty := card_eq_zero.mp ((real_degree G loc sep H i z).trans zero)
  have free (e) (inc : (K).Inc ((u) z) e) : e ∉ (R) := by
    intro he
    have mem := (K).mem_star.mpr ⟨he,inc⟩
    rw [empty] at mem
    exact notMem_empty e mem
  have tag {j : I} {x : C j} (mem : node V C j x ∈ A.map (u) ∪ B.map (u)) : j = i := by
    rw [← map_union] at mem
    obtain ⟨_,_,eq⟩ := mem_map.mp mem
    exact node_tag V C eq.symm
  refine ⟨(disjoint_map _).mpr data.sep,?_,free,?_,?_⟩
  · rw [← map_union,mem_map']
    exact data.out
  · rintro (e | ⟨j,e⟩) inc
    · exact (free _ inc (real_left e)).elim
    change (blocks V H).Inc ((u) z) ⟨j,e⟩ at inc
    have same := blocks_tag V H inc
    subst j
    rw [← map_union]
    exact (data.ends e ((blocks_inc V H i z e).mp inc)).imp
      (mem_map' (u)).mpr (mem_map' (u)).mpr
  · rintro (e | ⟨j,e⟩) added off touch
    · exact (added (real_left e)).elim
    have same : j = i := touch.elim
      (fun a => tag (x := (H j).a e) a) (fun b => tag (x := (H j).b e) b)
    subst j
    have away : ¬ (H i).Inc z e := fun inc => off ((blocks_inc V H i z e).mpr inc)
    rw [← map_union] at touch
    have here : (H i).a e ∈ A ∪ B ∨ (H i).b e ∈ A ∪ B :=
      touch.imp (mem_map' (u)).mp (mem_map' (u)).mp
    rcases data.cross e (notMem_empty e) away here with ⟨a,b⟩ | ⟨a,b⟩
    · exact .inl ⟨(mem_map' (u)).mpr a,(mem_map' (u)).mpr b⟩
    · exact .inr ⟨(mem_map' (u)).mpr a,(mem_map' (u)).mpr b⟩

end
end MultiTotal.Side
