import MultiType.DesignateFill
import TotalColoring.SlotsPairedGreedy

/-!
# Vertex colors of a bipartite core of prescribed type

The colors used in each region have known multiplicities. Regions with
disjoint palettes can be joined directly. When joining opposite sides
it suffices to check edges between them.
-/

namespace MultiTotal.Typed

open Finset
open scoped Classical

variable {V C : Type} [DecidableEq V] [DecidableEq C] [Fintype C]

structure PairInput (G : SimpleGraph V) [DecidableRel G.Adj] (bad : V → Finset C)
    (A : Finset V) (X : C → ℕ) (d t g N : ℕ) (α : ℝ) : Prop where
  banned : ∀ x ∈ A, ((bad x).card:ℝ) ≤ 2*α*d
  degree : ∀ x ∈ A, ((A.filter (G.Adj x)).card:ℝ) ≤ α*d
  rare : ∀ c, 0 < X c → ((A.filter fun x => c ∈ bad x).card:ℝ) ≤ (d:ℝ)/100
  fit : (t:ℝ) + ((∑ c, X c : ℕ):ℝ) + (d:ℝ)/100 + g*(α*d) < A.card
  size : (A.card:ℝ) ≤ ((N:ℝ)+2)*d

structure PairLabels (G : SimpleGraph V) (bad : V → Finset C) (A B : Finset V)
    (X Y : C → ℕ) (t N : ℕ) (f : V → C) (W u v : C → ℕ) : Prop where
  allowed : ∀ x ∈ A ∪ B, f x ∉ bad x
  proper : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, G.Adj x y → f x ≠ f y
  countA : ∀ c, (A.filter fun x => f x = c).card = X c + W c + u c
  countB : ∀ c, (B.filter fun x => f x = c).card = Y c + W c + v c
  paired : ∑ c, W c = t
  cap : ∀ c, W c ≤ 1
  extraA : ∑ c, u c = A.card - t - ∑ c, X c
  extraB : ∑ c, v c = B.card - t - ∑ c, Y c
  capA : ∀ c, u c ≤ 40*(N+2)
  capB : ∀ c, v c ≤ 40*(N+2)

namespace Pair

structure Labels (G : SimpleGraph V) (bad : V → Finset C) (A : Finset V)
    (X : C → ℕ) (f : V → C) : Prop where
  allowed : ∀ x ∈ A, f x ∉ bad x
  proper : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → f x ≠ f y
  count : ∀ c, (A.filter fun x => f x = c).card = X c

variable {G : SimpleGraph V} {bad : V → Finset C} {A B : Finset V}
    {X Y : C → ℕ} {f h : V → C}

omit [Fintype C] [DecidableEq V] in
theorem Labels.positive (a : Labels G bad A X f) {x : V} (hx : x ∈ A) :
    0 < X (f x) := by
  rw [← a.count]
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩

omit [Fintype C] [DecidableEq V] in
theorem Labels.same (a : Labels G bad A X f) (eq : ∀ x ∈ A, h x = f x) :
    Labels G bad A X h := by
  constructor
  · intro x hx
    rw [eq x hx]
    exact a.allowed x hx
  · intro x hx y hy adj
    rw [eq x hx,eq y hy]
    exact a.proper x hx y hy adj
  · intro c
    rw [← a.count]
    exact congrArg Finset.card (filter_congr fun x hx => by rw [eq x hx])

omit [Fintype C] in
theorem Labels.glue (a : Labels G bad A X f) (b : Labels G bad B Y h)
    (apart : Disjoint A B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → f x ≠ h y) :
    ∃ k : V → C, Labels G bad (A ∪ B) (fun c => X c + Y c) k ∧
      (∀ x ∈ A, k x = f x) ∧ (∀ y ∈ B, k y = h y) := by
  let k x := if x ∈ A then f x else h x
  have ka (x) (hx : x ∈ A) : k x = f x := ite_eq_left hx
  have kb (x) (hx : x ∈ B) : k x = h x :=
    ite_eq_right (fun ha => disjoint_left.mp apart ha hx)
  have l := a.same ka
  have r := b.same kb
  have ab (x) (hx : x ∈ A) (y) (hy : y ∈ B) (adj : G.Adj x y) : k x ≠ k y := by
    rw [ka x hx,kb y hy]
    exact cross x hx y hy adj
  refine ⟨k,⟨?_,?_,?_⟩,ka,kb⟩
  · intro x hx
    exact (mem_union.mp hx).elim (l.allowed x) (r.allowed x)
  · intro x hx y hy adj
    rcases mem_union.mp hx with ha | hb <;> rcases mem_union.mp hy with hc | hd
    · exact l.proper x ha y hc adj
    · exact ab x ha y hd adj
    · exact (ab y hc x hb adj.symm).symm
    · exact r.proper x hb y hd adj
  · intro c
    rw [filter_union,card_union_of_disjoint
      (apart.mono (filter_subset _ _) (filter_subset _ _)),l.count,r.count]

omit [Fintype C] in
theorem Labels.combine (a : Labels G bad A X f) (b : Labels G bad B Y h)
    (apart : Disjoint A B) (colors : ∀ c, X c = 0 ∨ Y c = 0) :
    ∃ k : V → C, Labels G bad (A ∪ B) (fun c => X c + Y c) k ∧
      (∀ x ∈ A, k x = f x) ∧ (∀ y ∈ B, k y = h y) := by
  refine a.glue b apart (fun x hx y hy _ e => ?_)
  have px := a.positive hx
  have py := b.positive hy
  rw [← e] at py
  exact (colors (f x)).elim px.ne' py.ne'

end Pair
end MultiTotal.Typed
