import MultiCopies.BaseCounts
import MultiCopies.Counts
import MultiFactors.Ground

/-!
Project any subset of the copied names to a single slice. The
auxiliary labels and the auxiliary virtual names have no effect on
this projection. In particular, the same class indices work for
every subset of the copied active set.
-/

namespace MultiTotal.Layers

open Finset Division
open scoped Classical
noncomputable section

variable {V E F K J C : Type} {G : Graph V E} {p : ℕ}

def edgeSlice (B : Finset ((K × E) ⊕ F)) (k : K) : Finset E :=
  B.preimage (edge F k) (edge F k).injective.injOn

@[simp] theorem mem_edgeSlice (B : Finset ((K × E) ⊕ F)) (k : K) (e : E) :
    e ∈ edgeSlice B k ↔ Sum.inl (k,e) ∈ B := mem_preimage

variable [Fintype K] {A : Finset E} {B : Finset ((K × E) ⊕ F)}

@[simp] theorem edgeSlice_copies (F : Type) (A : Finset E) (k : K) :
    edgeSlice (copies K F A) k = A := by
  ext e
  rw [mem_edgeSlice,inl_mem_copies]

theorem edgeSlice_sub (sub : B ⊆ copies K F A) (k : K) : edgeSlice B k ⊆ A :=
  fun e he => (inl_mem_copies F A k e).mp (sub ((mem_edgeSlice B k e).mp he))

theorem star_edgeSlice (G : Graph V E) (H : Graph (K × V) F)
    (sub : B ⊆ copies K F A) (k : K) (x : V) :
    (graph G H).star B (k,x) = (G.star (edgeSlice B k) x).map (edge F k) := by
  ext e
  rcases e with ⟨j,e⟩ | f
  · rw [Graph.mem_star,inc_inl,mem_map_edge,Graph.mem_star,mem_edgeSlice]
    by_cases h : j = k <;> simp [h]
  · have no : Sum.inr f ∉ B := fun h => inr_notMem_copies K A f (sub h)
    simp [no]

section Plan

variable (P : Plan G J p) (H : Graph (K × V) F) (real : F → Prop)
    (lab : (K × V) → F → Fin p → Bool)

local notation "Q" => (plan P H real lab)

theorem plan_cl_slice (sub : B ⊆ copies K F A) (k : K) (x : V) (i : Fin p) :
    (Q).cl B (k,x) i = P.cl (edgeSlice B k) x i := by
  rw [← plan_cl P H real lab (edgeSlice B k) k x i,Plan.cl,Plan.cl,
    star_edgeSlice G H sub,star_copies]

theorem star_slice_art [DecidableEq E] [DecidableEq ((K × E) ⊕ F)]
    (sub : B ⊆ copies K F A) (k : K) (x : V) :
    ((graph G H).star (B \ B.filter (Q).realEdge) (k,x)).card =
      (G.star (edgeSlice B k \ (edgeSlice B k).filter P.realEdge) x).card := by
  have eq : edgeSlice (B \ B.filter (Q).realEdge) k =
      edgeSlice B k \ (edgeSlice B k).filter P.realEdge := by
    ext e
    simp only [mem_edgeSlice,mem_sdiff,mem_filter]
    rfl
  rw [star_edgeSlice G H (sdiff_subset.trans sub),card_map,eq]

end Plan

variable {P : Plan G J p} (T : Frame P C) (H : Graph (K × V) F) (real : F → Prop)
    (lab : (K × V) → F → Fin p → Bool) (virt : Finset F)

local notation "Q" => (plan P H real lab)
local notation "D" => (frame T H real lab virt)

theorem star_slice_virtual [DecidableEq E] [DecidableEq ((K × E) ⊕ F)]
    (sub : B ⊆ copies K F A) (k : K) (x : V) :
    ((graph G H).star (B ∩ (D).virtual) (k,x)).card =
      (G.star (edgeSlice B k ∩ T.virtual) x).card := by
  have eq : edgeSlice (B ∩ (D).virtual) k = edgeSlice B k ∩ T.virtual := by
    ext e
    simp [frame]
  rw [star_edgeSlice G H (inter_subset_left.trans sub),card_map,eq]

variable [Fintype E] [Fintype F] [DecidableEq K] [DecidableEq V] [DecidableEq E]
    [DecidableEq F]

theorem legal_copies (h : T.Legal A) : (D).Legal (copies K F A) := by
  constructor
  · rintro (⟨k,e⟩ | f) he
    · change P.realEdge e ↔ (k,T.tag (G.a e)) = (k,T.tag (G.b e))
      rw [Prod.mk.injEq,and_iff_right (rfl : k = k)]
      exact h.tags e ((inl_mem_copies F A k e).mp he)
    · exact (inr_notMem_copies K A f he).elim
  · rintro ⟨k,x⟩ hx ⟨l,y⟩ hy
    by_cases eq : k = l
    · subst l
      rw [bundle_copies_card]
      simp only [mem_union,plan_X,plan_W] at hx hy
      exact h.mult x (mem_union.mpr hx) y (mem_union.mpr hy)
    · rw [bundle_copies_other_card G H A eq]
      exact Nat.zero_le _
  · rintro ⟨k,x⟩ hx
    have mem : x ∈ T.pad := (mem_product.mp hx).2
    obtain ⟨i,hi,ok⟩ := h.virt x mem
    refine ⟨i,?_,?_⟩
    · change (Q).cl (copies K F T.A) (k,x) i =
        ((graph G H).star (copies K F T.A ∩ (D).virtual) (k,x)).card
      rw [plan_cl,star_slice_virtual T H real lab virt (Subset.refl _),edgeSlice_copies]
      exact hi
    · intro B sub
      rw [plan_cl_slice P H real lab sub,star_slice_virtual T H real lab virt sub]
      exact ok _ (edgeSlice_sub sub k)
  · rintro ⟨k,x⟩ hx
    simp only [plan_X,plan_W] at hx
    obtain ⟨i,hi,ok⟩ := h.art x hx
    refine ⟨i,?_,?_⟩
    · change (Q).cl (copies K F T.A) (k,x) i = 0
      rw [plan_cl]
      exact hi
    · intro B sub
      rw [plan_cl_slice P H real lab sub,star_slice_art P H real lab sub]
      exact ok _ (edgeSlice_sub sub k)

theorem legal (h : T.Legal T.A) : (D).Legal (D).A :=
  legal_copies T H real lab virt h

end
end MultiTotal.Layers
