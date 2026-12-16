import MultiShortcut.Mass
import MultiShortcut.Reserve

/-! A positive shortcut lies in one block. The same pointwise
bound applies on a paired block and on an ordinary block. -/

namespace MultiTotal.Shortcut

open Finset Matrix TotalColoring.StoppedWalk Walk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype I] [DecidableEq V]
    {A B : I → Finset V} {S : Finset V} {b : V → ℝ} {i : I} {x y : V}

def Link (A B : I → Finset V) (i : I) (x y : V) :=
  (x ∈ A i ∧ y ∈ B i) ∨ (x ∈ B i ∧ y ∈ A i) ∨
    (B i = ∅ ∧ x ∈ A i ∧ y ∈ A i ∧ x ≠ y)

omit [DecidableEq V] in
theorem support (nz : extra A B b x y ≠ 0) : ∃ i, Link A B i x y := by
  by_cases zero : short A B b x y = 0
  · rw [extra,Matrix.add_apply,zero,zero_add] at nz
    obtain ⟨i,h⟩ := clique_support A B b 0 nz
    exact ⟨i,Or.inr (Or.inr h)⟩
  obtain ⟨i,h⟩ := short_support A B b zero
  exact ⟨i,h.imp id Or.inl⟩

omit [DecidableEq V] [Fintype I] in
theorem Link.reverse (h : Link A B i x y) : Link A B i y x := by
  rcases h with ⟨a,u⟩ | ⟨v,a⟩ | ⟨e,a,a',ne⟩
  · exact Or.inr (Or.inl ⟨u,a⟩)
  · exact Or.inl ⟨a,v⟩
  exact Or.inr (Or.inr ⟨e,a',a,ne.symm⟩)

omit [Fintype I] in
theorem Link.start (h : Link A B i x y) : x ∈ A i ∪ B i := by
  rcases h with ⟨a,_⟩ | ⟨u,_⟩ | ⟨_,a,_⟩
  · exact mem_union_left _ a
  · exact mem_union_right _ u
  exact mem_union_left _ a

theorem extra_entry (z : Zones A B S) (nn : ∀ x, 0 ≤ b x) (h : Link A B i x y) :
    extra A B b x y =
      b x*b y / max (∑ u ∈ A i, b u) (∑ u ∈ B i, b u) := by
  have left {u v : V} (hu : u ∈ A i) (hv : v ∈ B i) :
      extra A B b u v = b u*b v / max (∑ u ∈ A i, b u) (∑ u ∈ B i, b u) := by
    rw [extra_pair A B S b z ⟨v,hv⟩ (mem_union_left _ hu),short_cross A B b z.dis hu hv]
  rcases h with ⟨a,u⟩ | ⟨u,a⟩ | ⟨ord,a,a',ne⟩
  · exact left a u
  · have sym := congrArg (fun M : Matrix V V ℝ => M y x) (extra_sym A B b)
    change extra A B b x y = extra A B b y x at sym
    rw [sym,left a u,mul_comm (b y)]
  rw [extra_single A B S b z ord a,clique_entry A B b 0 z.dis ord a a' ne,sub_zero,
    mass_one ord nn]

theorem edge (z : Zones A B S) (nn : ∀ x, 0 ≤ b x) (top : ∀ x, b x ≤ 1)
    (low : ∀ x ∈ A i ∪ B i, 0.999 ≤ b x) (pos : 0 < width (A i) (B i))
    (h : Link A B i x y) :
    0.99 ≤ width (A i) (B i) * extra A B b x y ∧
      extra A B b x y ≤ 1/(0.999*width (A i) (B i)) := by
  rw [extra_entry z nn h]
  exact weight (low _ h.start) (top x) (low _ h.reverse.start) (top y) pos
    (mass low top).1 (mass low top).2

end
end MultiTotal.Shortcut
