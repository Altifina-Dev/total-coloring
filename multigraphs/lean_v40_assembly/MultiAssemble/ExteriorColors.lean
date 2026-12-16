import MultiSlot.UnusedPalette
import MultiTotal.Lists

/-!
# Exterior colors and the retained palettes

Use one numbering of the colors for all vertices, kept edge names and
retained cores. A color in a retained palette is then different from
the vertex color and from every incident kept edge color.
-/

namespace MultiTotal.Assemble

open Finset
open scoped Classical
noncomputable section

variable {V E C I : Type} [Fintype C] [DecidableEq C] {G : Graph V E} {q : ℕ}

def palette (A : G.Painting C) (v u : V → C) (e : C ≃ Fin q) (x : V) :=
  (Slots.palette A v u x).image e

theorem mem_palette (A : G.Painting C) (v u : V → C) (e : C ≃ Fin q) {x : V} {c : C} :
    e c ∈ palette A v u e x ↔ c ∈ Slots.palette A v u x := by
  constructor
  · intro h
    obtain ⟨b,hb,eq⟩ := mem_image.mp h
    exact e.injective eq ▸ hb
  · exact fun h => mem_image.mpr ⟨c,h,rfl⟩

theorem card_palette (A : G.Painting C) (v u : V → C) (e : C ≃ Fin q) (x : V) :
    (palette A v u e x).card = (Slots.palette A v u x).card :=
  card_image_of_injective _ e.injective

theorem of_painting {R : Finset E} (A : (G.spanning R).Painting C) (v u : V → C)
    (e : C ≃ Fin q) (proper : ∀ x y, G.underlying.Adj x y → v x ≠ v y)
    (free : ∀ x, ¬A.hit (v x) x) (K : I → RetainedCore G q)
    (disjoint : ∀ i j x, x ∈ (K i).vertices → x ∈ (K j).vertices → i = j)
    (partition : ∀ d, d ∉ R ↔ ∃ i, d ∈ (K i).edges)
    (agree : ∀ i (x : ↥(K i).vertices), (K i).palette x = palette A v u e x.val)
    (ready : ∀ i, ∃ r : CoreScale, (K i).Ready theorem_2_4 r) :
    ∃ B : CoreAssembly G q, B.Ready theorem_2_4 := by
  let col (d : E) := if hd : d ∈ R then (e (A.color ⟨d,hd⟩)).val else 0
  have on (d : E) (hd : d ∈ R) : col d = (e (A.color ⟨d,hd⟩)).val := by simp [col,hd]
  refine ⟨⟨fun x => (e (v x)).val,col,R,?_,?_,?_,I,K,disjoint,partition,?_⟩,ready⟩
  · refine ⟨fun x => (e (v x)).isLt,fun d eq => ?_⟩
    exact proper _ _ ⟨G.ne d,d,.inl rfl,.inr rfl⟩ (e.injective (Fin.ext eq))
  · intro x d hd k hk eq
    obtain ⟨dmem,dinc⟩ := G.mem_star.mp hd
    obtain ⟨kmem,kinc⟩ := G.mem_star.mp hk
    rw [on d dmem,on k kmem] at eq
    exact congrArg Subtype.val (A.proper (v := x) (e := ⟨d,dmem⟩) (f := ⟨k,kmem⟩)
      dinc kinc (e.injective (Fin.ext eq)))
  · intro d hd
    rw [on d hd]
    exact ⟨(e _).isLt,fun x inc eq => free x ⟨⟨d,hd⟩,inc,e.injective (Fin.ext eq)⟩⟩
  · intro i x a ha
    rw [agree i x] at ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    obtain ⟨absent,diff,_⟩ := (Slots.mem_palette A v u).mp hb
    refine ⟨fun eq => diff (e.injective (Fin.ext eq.symm)),fun d hd inc eq => ?_⟩
    rw [on d hd] at eq
    exact absent ⟨⟨d,hd⟩,inc,e.injective (Fin.ext eq.symm)⟩

end
end MultiTotal.Assemble
