import MultiType.DesignateHalf

/-!
# Designated vertex slots for a bipartite core of prescribed type

Round the target down on the first side and up on the second. The
signed sum makes the two targets add up to half the absolute discrepancy.
Every canceled designation calls for one pair of nonadjacent vertices.
-/

namespace MultiTotal.Typed

open Finset
open scoped Classical

variable {C : Type} [Fintype C]

def selected (X Y : C → ℕ) := univ.filter fun c => 0 < X c ∨ 0 < Y c

structure Designation (s : C → ℤ) (F H : Finset C) (mA mB g : ℕ)
    (X Y : C → ℕ) (t : ℕ) : Prop where
  left : ∀ c, X c ≤ (-s c).toNat
  right : ∀ c, Y c ≤ (s c).toNat
  avoidA : ∀ c ∈ F, X c = 0
  avoidB : ∀ c ∈ H, Y c = 0
  colors : 2*(selected X Y).card ≤ Fintype.card C+2
  floor : (∑ c, X c) ≤ (∑ c, (-s c).toNat)/2
  ceil : (∑ c, Y c) ≤ ((∑ c, (s c).toNat)+1)/2
  sum : (t:ℝ) + ((∑ c, X c : ℕ):ℝ) + ((∑ c, Y c : ℕ):ℝ) = Slots.half s
  lost : t ≤ g*(F.card+H.card)
  countA : (∑ c, (-s c).toNat) + mB = t + (∑ c, X c) + (∑ c, Y c) + mA
  countB : (∑ c, (s c).toNat) + mA = t + (∑ c, X c) + (∑ c, Y c) + mB

private theorem selected_size (s : C → ℤ) (X Y : C → ℕ)
    (xa : 2*(univ.filter fun c => 0 < X c).card ≤
      (univ.filter fun c => 0 < (-s c).toNat).card+1)
    (yb : 2*(univ.filter fun c => 0 < Y c).card ≤
      (univ.filter fun c => 0 < (s c).toNat).card+1) :
    2*(selected X Y).card ≤ Fintype.card C+2 := by
  let A := univ.filter fun c => 0 < (-s c).toNat
  let B := univ.filter fun c => 0 < (s c).toNat
  have dis : Disjoint A B := by
    refine disjoint_left.mpr fun c ha hb => ?_
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    omega
  have size : A.card + B.card ≤ Fintype.card C := by
    rw [← card_union_of_disjoint dis]
    exact card_le_univ _
  have union : selected X Y = (univ.filter fun c => 0 < X c) ∪
      (univ.filter fun c => 0 < Y c) := by ext; simp [selected]
  rw [union]
  exact (Nat.mul_le_mul_left 2 (card_union_le _ _)).trans (by unfold A B at size; omega)

theorem designate (s : C → ℤ) (F H : Finset C) {mA mB g : ℕ}
    (signed : ∑ c, s c = -2*((mA:ℤ)-mB)) (cap : ∀ c, (s c).natAbs ≤ g) :
    ∃ (X Y : C → ℕ) (t : ℕ), Designation s F H mA mB g X Y t := by
  obtain ⟨k,eq,ta,tb⟩ := Slots.Paired.totals s signed
  let a := (∑ c, (-s c).toNat)/2
  let b := ((∑ c, (s c).toNat)+1)/2
  have targets : a+b = k := by unfold a b; omega
  obtain ⟨X,xa,xf,xsize,xmax,xloss⟩ := designate_side (fun c => (-s c).toNat) F
    (g := g) (k := a) (fun c => by have := cap c; omega) (by unfold a; omega)
  obtain ⟨Y,yb,yh,ysize,ymax,yloss⟩ := designate_side (fun c => (s c).toNat) H
    (g := g) (k := b) (fun c => by have := cap c; omega) (by unfold b; omega)
  let t := k - ((∑ c, X c) + ∑ c, Y c)
  have count : t + (∑ c, X c) + (∑ c, Y c) = k := by unfold t; omega
  refine ⟨X,Y,t,xa,yb,xf,yh,selected_size s X Y xsize ysize,xmax,ymax,?_,?_,?_,?_⟩
  · rw [eq]
    exact_mod_cast count
  · rw [Nat.mul_add]
    omega
  · rw [count,ta]
  · rw [count,tb]

end MultiTotal.Typed
