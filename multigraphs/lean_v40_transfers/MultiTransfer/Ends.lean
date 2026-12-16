import MultiTransfer.Select
import TotalColoring.FlowMoves

/-! The conflict test controls all live terminals. Distinct colors
have disjoint live terminal sets, and a single color has no two
distinct terminals adjacent in the specified neighborhoods. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V]
    [Fintype C] {S : Finset V} {n d : ℕ} {τ₁ τ : ℝ}
    (D : System C S n (τ₁ / d) τ) (h : D.Screen)

open Flow

variable {M : C → Finset V} {t : ℕ} {x : Index M → Pick V t}
    (safe : D.SeparatedPicks h x)

include safe

theorem SeparatedPicks.unique_ends :
    Pairwise fun i j => Disjoint (ends S x i) (ends S x j) := by
  intro i j ne
  refine disjoint_left.mpr fun v left right => ?_
  have hv := ends_sub S x i left
  obtain ⟨a,ha,la,_⟩ := ends_cover S x i v left
  obtain ⟨b,hb,lb,_⟩ := ends_cover S x j v right
  have diff : a ≠ b := by rintro rfl; exact ne (ha.symm.trans hb)
  exact safe a b diff (.inr (.inr (.inl ⟨la.symm ▸ hv,lb.symm ▸ hv,la.trans lb.symm⟩)))

theorem SeparatedPicks.independent (c : C) :
    ∀ v ∈ ends S x c, ∀ w ∈ ends S x c, v ≠ w → w ∉ h.near v := by
  intro v hv w hw ne adj
  have lv := ends_sub S x c hv
  have lw := ends_sub S x c hw
  obtain ⟨a,ha,rfl,_⟩ := ends_cover S x c v hv
  obtain ⟨b,hb,rfl,_⟩ := ends_cover S x c w hw
  have diff : a ≠ b := fun eq => ne (by rw [eq])
  exact safe a b diff (.inr (.inr (.inr ⟨ha.trans hb.symm,lv,lw,lv,adj⟩)))

omit [Fintype C] in
theorem SeparatedPicks.distinct {i j : Index M} (eq : i.1 = j.1) (ne : i ≠ j) :
    List.Disjoint (track x i) (track x j) :=
  fun {_} left right => safe i j ne (.inl ⟨eq,_,left,right⟩)

omit [Fintype C] in
theorem SeparatedPicks.pairs {i j : Index M} {v w : V} (left : moves x i v w)
    (right : moves x j v w) : i = j :=
  jumps_same safe left right

end
end TotalColoring.Oriented.System
