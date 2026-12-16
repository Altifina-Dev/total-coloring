import MultiGrouped.Place

/-! The two shores and the full set of representatives of a core. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J U : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}

namespace Packing

variable (B : Packing C G μ d θ)

def ix : B.Point U → Option J
  | .inl _ => none
  | .inr z => some z.fst

def side : B.Point U → Bool
  | .inl _ => true
  | .inr z => z.snd.isLeft

def put (U : Type) (j : J) : B.Keys j ↪ B.Point U where
  toFun t := .inr ⟨j,t⟩
  inj' _ _ h := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2

def block (U : Type) (j : J) := univ.map (B.put U j)

def shore (U : Type) (j : J) (b : Bool) :=
  (univ.filter fun t : B.Keys j => t.isLeft = b).map (B.put U j)

theorem mem_block (j : J) (x : B.Point U) : x ∈ B.block U j ↔ B.ix x = some j := by
  constructor
  · intro hx
    obtain ⟨t,_,rfl⟩ := mem_map.mp hx
    rfl
  · rcases x with x | ⟨i,t⟩
    · simp [ix]
    intro h
    have e : i = j := Option.some.inj h
    subst i
    exact mem_map.mpr ⟨t,mem_univ _,rfl⟩

theorem mem_shore (j : J) (b : Bool) (x : B.Point U) :
    x ∈ B.shore U j b ↔ B.ix x = some j ∧ B.side x = b := by
  constructor
  · intro hx
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hx
    exact ⟨rfl,(mem_filter.mp ht).2⟩
  · rintro ⟨h,hb⟩
    obtain ⟨t,ht,rfl⟩ := mem_map.mp ((B.mem_block j x).mpr h)
    exact mem_map.mpr ⟨t,mem_filter.mpr ⟨ht,hb⟩,rfl⟩

@[simp] theorem card_block (U : Type) (j : J) :
    (B.block U j).card = (B.label j).l + (B.label j).r := by simp [block,Keys]

theorem card_shore (U : Type) (j : J) (b : Bool) :
    (B.shore U j b).card = if b then (B.label j).l else (B.label j).r := by
  rw [shore,card_map]
  cases b
  · let f : Fin (B.label j).r ↪ B.Keys j := ⟨Sum.inr,Sum.inr_injective⟩
    have eq : (univ.filter fun t : B.Keys j => t.isLeft = false) = univ.map f := by
      ext t
      cases t <;> simp [f]
    rw [eq]
    simp
  · let f : Fin (B.label j).l ↪ B.Keys j := ⟨Sum.inl,Sum.inl_injective⟩
    have eq : (univ.filter fun t : B.Keys j => t.isLeft = true) = univ.map f := by
      ext t
      cases t <;> simp [f]
    rw [eq]
    simp

theorem preimage (j : J) (y : V) :
    B.project (.inl y) ∈ B.block U j ↔ y ∈ C.body j := by
  constructor
  · intro h
    obtain ⟨t,_,ht⟩ := mem_map.mp h
    obtain ⟨z,hz,h,_⟩ := (B.rep_iff j t _).mp ht.symm
    exact (Sum.inl.inj h).symm ▸ hz
  · intro h
    rw [B.group h]
    exact mem_map.mpr ⟨_,mem_univ _,rfl⟩

theorem side_filter (j : J) (b : Bool) :
    ((C.body j).filter fun x => ((B.label j).f x).isLeft = b) =
      if b then C.L j else C.R j := by
  ext x
  rw [mem_filter]
  by_cases a : x ∈ C.L j
  · obtain ⟨t,e⟩ := (B.label j).left x a
    have h := disjoint_left.mp (C.disjoint j) a
    cases b <;> simp [Grouping.body,a,e,h]
  by_cases c : x ∈ C.R j
  · obtain ⟨t,e⟩ := (B.label j).right x c
    cases b <;> simp [Grouping.body,a,c,e]
  cases b <;> simp [Grouping.body,a,c]

end Packing
end
end MultiTotal.Graph
