import MultiExpand.Names

/-! The actual host includes just the active names whose two ends
survive. An extra summand supplies space for the deleted original
names in the edge cut argument. The reserve uses the first summand. -/

namespace MultiTotal.Physical

open Finset
open scoped Classical
noncomputable section

variable {V E X F W : Type} [Fintype F] (G : Graph V E) (H : Graph X F)
    (T : Finset X) (v : V ↪ ↥T)

def kept : Finset F := univ.filter fun e => H.a e ∈ T ∧ H.b e ∈ T

theorem mem_kept (e : F) : e ∈ kept H T ↔ H.a e ∈ T ∧ H.b e ∈ T :=
  mem_filter.trans (and_iff_right (mem_univ _))

abbrev Edge (H : Graph X F) (T : Finset X) (E : Type) := ↥(kept H T) ⊕ E

def hostGraph : Graph ↥T (Edge H T E) where
  a := Sum.elim (fun e => ⟨H.a e.val,((mem_kept H T _).mp e.property).1⟩) (fun e => v (G.a e))
  b := Sum.elim (fun e => ⟨H.b e.val,((mem_kept H T _).mp e.property).2⟩) (fun e => v (G.b e))
  ne := by
    rintro (e|e) h
    · exact H.ne e.val (congrArg Subtype.val h)
    · exact G.ne e (v.injective h)

def keepSet (O : Finset F) : Finset F := O.filter (· ∈ kept H T)

theorem mem_keepSet (O : Finset F) (e : F) :
    e ∈ keepSet H T O ↔ e ∈ O ∧ e ∈ kept H T := mem_filter

def select (E : Type) (O : Finset F) : Finset (Edge H T E) :=
  (univ.filter fun e : ↥(kept H T) => e.val ∈ O).map Function.Embedding.inl

theorem mem_select (O : Finset F) (e : ↥(kept H T)) :
    Sum.inl e ∈ select H T E O ↔ e.val ∈ O := by
  simp [select]

theorem selected (O : Finset F) (e : Edge H T E) :
    e ∈ select H T E O ↔ ∃ z : ↥(kept H T), z.val ∈ O ∧ e = .inl z := by
  simp only [select,mem_map,mem_filter,mem_univ,true_and,Function.Embedding.inl_apply,eq_comm]

theorem select_mono {O A : Finset F} (h : O ⊆ A) :
    select H T E O ⊆ select H T E A := by
  intro e he
  obtain ⟨z,hz,rfl⟩ := (selected H T _ _).mp he
  exact (mem_select H T _ _).mpr (h hz)

theorem star_card (O : Finset F) (x : ↥T) :
    ((hostGraph G H T v).star (select H T E O) x).card =
      (H.star (keepSet H T O) x.val).card := by
  let w : ↥(kept H T) ↪ F := Function.Embedding.subtype _
  let Y := (univ : Finset ↥(kept H T)).filter fun e => e.val ∈ O ∧ H.Inc x.val e.val
  have a : (hostGraph G H T v).star (select H T E O) x =
      Y.map Function.Embedding.inl := by
    ext e
    rw [Graph.mem_star,selected,mem_map]
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,inc⟩
      exact ⟨z,mem_filter.mpr ⟨mem_univ _,hz,
        inc.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨mem,inc⟩ := (mem_filter.mp hz).2
      exact ⟨⟨z,mem,rfl⟩,inc.imp Subtype.ext Subtype.ext⟩
  have b : H.star (keepSet H T O) x.val = Y.map w := by
    ext e
    rw [Graph.mem_star,mem_keepSet,mem_map]
    constructor
    · rintro ⟨⟨he,hk⟩,inc⟩
      exact ⟨⟨e,hk⟩,mem_filter.mpr ⟨mem_univ _,he,inc⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨mem,inc⟩ := (mem_filter.mp hz).2
      exact ⟨⟨mem,z.property⟩,inc⟩
  rw [a,b,card_map,card_map]

end
end MultiTotal.Physical
