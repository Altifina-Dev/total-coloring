import MultiTotalNext.Pad
import TotalColoring.HostBoundary

/-!
## Boundary incidences before padding

An ordinary part is fixed by the opposite-part involution. Both parts
of a paired core index the same set of retained names. A boundary edge
inside one part of a paired core contributes twice to that part.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] (G : Graph V E) (P : Parts I V)

def retainedPart (i : I) := univ.filter fun e =>
  (G.a e ∈ P.part i ∧ G.b e ∈ P.part (P.opposite i)) ∨
  (G.b e ∈ P.part i ∧ G.a e ∈ P.part (P.opposite i))

def keptEdges := univ.filter fun e => ∀ i, e ∉ G.retainedPart P i

def partLoad (i : I) := ∑ x ∈ P.part i, (G.star (G.keptEdges P) x).card

theorem retained_opposite (i : I) :
    G.retainedPart P (P.opposite i) = G.retainedPart P i := by
  ext e
  simp only [retainedPart, mem_filter, P.inv i]
  tauto

theorem retained_ordinary (i : I) (fix : P.opposite i = i) :
    G.retainedPart P i = G.inside (P.part i) := by
  ext e
  simp only [retainedPart, inside, mem_filter, fix]
  tauto

theorem retained_at {i : I} {x : V} {e : E} (inc : G.Inc x e)
    (he : e ∈ G.retainedPart P i) : x ∈ P.part i ∨ x ∈ P.part (P.opposite i) := by
  obtain ⟨_, h⟩ := mem_filter.mp he
  unfold Inc at inc
  grind

theorem kept_exterior {x : V} (hx : P.exterior x) :
    G.star (G.keptEdges P) x = G.star univ x := by
  ext e
  rw [mem_star, mem_star]
  refine ⟨fun h => ⟨mem_univ _, h.2⟩, fun h => ⟨mem_filter.mpr ⟨h.1, ?_⟩, h.2⟩⟩
  intro i hi
  exact (G.retained_at P h.2 hi).elim (hx i) (hx (P.opposite i))

theorem kept_degree {i : I} {x : V} (hx : x ∈ P.part i) :
    (G.star (G.keptEdges P) x).card + (G.star (G.retainedPart P i) x).card = G.deg x := by
  have dis : Disjoint (G.star (G.keptEdges P) x) (G.star (G.retainedPart P i) x) := by
    refine disjoint_left.mpr fun e ha hb => ?_
    exact (mem_filter.mp (G.mem_star.mp ha).1).2 i (G.mem_star.mp hb).1
  rw [← card_union_of_disjoint dis, deg]
  apply congrArg Finset.card
  ext e
  rw [mem_union, mem_star, mem_star, mem_star]
  refine ⟨fun h => ⟨mem_univ _, h.elim And.right And.right⟩, fun h => ?_⟩
  by_cases he : e ∈ G.retainedPart P i
  · exact Or.inr ⟨he, h.2⟩
  refine Or.inl ⟨mem_filter.mpr ⟨h.1, ?_⟩, h.2⟩
  intro j hj
  rcases G.retained_at P h.2 hj with a | b
  · exact he ((P.unique a hx) ▸ hj)
  · have eq := P.unique hx b
    rw [eq, G.retained_opposite] at he
    exact he hj

theorem retained_total (i : I) :
    (∑ x ∈ P.part i, (G.star (G.retainedPart P i) x).card) =
      P.factor i * (G.retainedPart P i).card := by
  rw [G.sum_inc]
  calc
    _ = ∑ _e ∈ G.retainedPart P i, P.factor i := by
      refine sum_congr rfl fun e he => ?_
      obtain ⟨_, h⟩ := mem_filter.mp he
      by_cases fix : P.opposite i = i
      · rw [fix] at h
        rcases h with ⟨a, b⟩ | ⟨b, a⟩ <;> simp [a, b, Parts.factor, fix]
      have miss {v} (h : v ∈ P.part (P.opposite i)) : v ∉ P.part i :=
        fun hv => fix (P.unique h hv)
      rcases h with ⟨a, b⟩ | ⟨b, a⟩
      · simp [a, miss b, Parts.factor, fix]
      · simp [b, miss a, Parts.factor, fix]
    _ = _ := by simp [Nat.mul_comm]

variable {d N : ℕ}

theorem load_balance (reg : ∀ x, G.deg x = d) (i : I) :
    G.partLoad P i + P.factor i * (G.retainedPart P i).card = (P.part i).card * d := by
  rw [partLoad, ← G.retained_total, ← sum_add_distrib]
  calc
    _ = ∑ _x ∈ P.part i, d := sum_congr rfl fun x hx => (G.kept_degree P hx).trans (reg x)
    _ = _ := by simp

structure PadBounds (N d : ℕ) : Prop where
  size : ∀ i, (P.part i).card ≤ (N + 2) * d
  degree : ∀ i, ∀ x ∈ P.part i, (1 - 1 / 10000) * (d : ℝ) ≤
    (G.star (G.retainedPart P i) x).card

theorem kept_cap (reg : ∀ x, G.deg x = d) (bounds : G.PadBounds P N d)
    {i : I} {x : V} (hx : x ∈ P.part i) :
    ((G.star (G.keptEdges P) x).card : ℝ) ≤ (d : ℝ) / 10000 := by
  have eq := congrArg (Nat.cast : ℕ → ℝ) ((G.kept_degree P hx).trans (reg x))
  rw [Nat.cast_add] at eq
  linarith only [eq, bounds.degree i x hx]

end
end MultiTotal.Graph
