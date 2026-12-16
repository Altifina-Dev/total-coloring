import MultiGrouped.VirtualActual
import MultiTotalNext.PadTests

/-! Each padding block lies entirely in singleton fibers of the packing.
After projection the full blocks partition the padding vertices, so each
vertex belongs to at most one of the additional sampling tests. -/

namespace MultiTotal.Prepare

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    (B : Packing C G μ d θ) (N : ℕ)

private theorem pad_location (i : C.K) (u : G.PadBlock C.pads N d i) :
    ¬ C.inside (G.padEmbed C.pads N d i u) ∧ ¬ Packing.outer P (G.padEmbed C.pads N d i u) :=
  (C.pad_inner G _).mp ((inner_univ_iff _ _).mpr ⟨i,u,rfl⟩)

def padMap (i : C.K) : G.PadBlock C.pads N d i ↪ B.Point (C.Aux G N d) where
  toFun u := B.project (G.padEmbed C.pads N d i u)
  inj' _ v eq := (G.padEmbed C.pads N d i).injective
    (B.isolated (pad_location N i v).1 _ eq)

theorem padMap_apply (i : C.K) (u : G.PadBlock C.pads N d i) :
    padMap B N i u = B.project (G.padEmbed C.pads N d i u) := rfl

theorem padMap_separate : Separate (padMap B N) := by
  intro i j u v eq
  exact G.padEmbed_sep C.pads N d i j u v (B.isolated (pad_location N j v).1 _ eq)

section Coverage

variable [Fintype J]

theorem padMap_mem (i : C.K) (u : G.PadBlock C.pads N d i) :
    padMap B N i u ∈ B.pad (C.Aux G N d) := by
  obtain ⟨off,out⟩ := pad_location N i u
  rw [padMap_apply,B.outside off]
  exact (B.pad_iff _).mpr out

theorem padMap_range (x : B.Point (C.Aux G N d)) :
    x ∈ B.pad (C.Aux G N d) ↔ ∃ i u, padMap B N i u = x := by
  constructor
  · intro hx
    rcases x with v | t
    · have inner := (C.pad_inner G v.val).mpr ⟨v.property,(B.pad_iff v).mp hx⟩
      obtain ⟨i,u,eq⟩ := (inner_univ_iff _ _).mp inner
      exact ⟨i,u,(congrArg B.project eq).trans (B.outside v.property)⟩
    · have := ((B.mem_pad _).mp hx).1
      contradiction
  · rintro ⟨i,u,rfl⟩
    exact padMap_mem B N i u

end Coverage

variable [DecidableEq (B.Point (C.Aux G N d))]

def padTests : Finset (Finset (B.Point (C.Aux G N d))) :=
  univ.image (padSet (padMap B N))

theorem padTests_mem (i : C.K) : padSet (padMap B N) i ∈ padTests B N :=
  mem_image_of_mem _ (mem_univ i)

theorem padTests_sub [Fintype J] (S : Finset (B.Point (C.Aux G N d))) (hS : S ∈ padTests B N) :
    S ⊆ B.pad (C.Aux G N d) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hS
  intro x hx
  obtain ⟨u,_,rfl⟩ := mem_map.mp hx
  exact padMap_mem B N i u

theorem padTests_size {Q : G.PadGraphs C.pads N d}
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (S : Finset (B.Point (C.Aux G N d))) (hS : S ∈ padTests B N) :
    (S.card:ℝ) ≤ 2001*N*d := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hS
  rw [padSet,card_map,card_univ]
  exact_mod_cast (pads i).order

theorem padTests_once (x : B.Point (C.Aux G N d)) :
    ((padTests B N).filter fun S => x ∈ S).card ≤ 1 := by
  apply card_le_one.mpr
  intro S hs T ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hs).1
  obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
  obtain ⟨u,_,hu⟩ := mem_map.mp (mem_filter.mp hs).2
  obtain ⟨v,_,hv⟩ := mem_map.mp (mem_filter.mp ht).2
  exact congrArg (padSet (padMap B N)) (padMap_separate B N i j u v (hu.trans hv.symm))

theorem padTests_few (dp : 0 < d) (x : B.Point (C.Aux G N d)) :
    ((padTests B N).filter fun S => x ∈ S).card ≤ 2*d :=
  (padTests_once B N x).trans (by omega)

end
end MultiTotal.Prepare
