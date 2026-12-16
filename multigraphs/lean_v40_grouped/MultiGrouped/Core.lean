import MultiGrouped.Restrict

/-! A group contains either a single ordinary part or both shores
of one paired core. Its old boundary load determines the difference
in the required numbers of representatives. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V}

structure Grouping (P : Parts I V) (J : Type) where
  K : Finset I
  opp : ∀ i ∈ K, P.opposite i ∈ K
  head : J → I
  free : ∀ j, head j ∉ K
  cover : ∀ i ∉ K, ∃ j, i = head j ∨ i = P.opposite (head j)
  separate : ∀ i j, head i = head j ∨ head i = P.opposite (head j) → i = j

namespace Grouping

variable (C : Grouping P J) [DecidableEq V]

def L (j : J) := P.part (C.head j)
def R (j : J) := if P.opposite (C.head j) = C.head j then ∅
  else P.part (P.opposite (C.head j))
def body (j : J) := C.L j ∪ C.R j

omit [DecidableEq V] in
theorem disjoint (j : J) : Disjoint (C.L j) (C.R j) := by
  unfold L R
  split
  · exact disjoint_empty_right _
  · rename_i h
    exact P.disjoint _ _ (Ne.symm h)

theorem mem_body (j : J) (x : V) :
    x ∈ C.body j ↔ x ∈ P.part (C.head j) ∨ x ∈ P.part (P.opposite (C.head j)) := by
  unfold body L R
  split
  · rename_i h
    simp [h]
  · exact mem_union

theorem small_index {i : I} {x : V} (hx : x ∈ P.part i) (hi : i ∉ C.K) :
    ∃ j, x ∈ C.body j := by
  obtain ⟨j,hj⟩ := C.cover i hi
  refine ⟨j,(C.mem_body j x).mpr ?_⟩
  rcases hj with rfl | rfl
  · exact Or.inl hx
  · exact Or.inr hx

theorem index {j : J} {x : V} (hx : x ∈ C.body j) :
    ∃ i ∉ C.K, x ∈ P.part i := by
  rcases (C.mem_body j x).mp hx with h | h
  · exact ⟨_,C.free j,h⟩
  · refine ⟨_,fun hi => C.free j ?_,h⟩
    simpa only [P.inv _] using C.opp _ hi

theorem unique {j k : J} {x : V} (hj : x ∈ C.body j) (hk : x ∈ C.body k) : j = k := by
  rcases (C.mem_body j x).mp hj with a | a <;> rcases (C.mem_body k x).mp hk with b | b
  · exact C.separate j k (Or.inl (P.unique a b))
  · exact C.separate j k (Or.inr (P.unique a b))
  · exact (C.separate k j (Or.inr (P.unique b a))).symm
  · exact C.separate j k (Or.inl (P.inv.injective (P.unique a b)))

variable [Fintype E] (G : Graph V E) {d : ℕ}

def weight (S : Finset V) : ℝ := ∑ x ∈ S, ((G.star (G.keptEdges P) x).card:ℝ)

omit [DecidableEq V] in
theorem signed (reg : ∀ x, G.deg x = d) (j : J) (hr : (C.R j).Nonempty) :
    weight (P := P) G (C.L j) - weight (P := P) G (C.R j) =
    (d:ℝ) * (((C.L j).card:ℝ) - (C.R j).card) := by
  have ne : P.opposite (C.head j) ≠ C.head j := by
    intro h
    simp [R,h] at hr
  have a := congrArg (Nat.cast : ℕ → ℝ) (G.load_balance P reg (C.head j))
  have b := congrArg (Nat.cast : ℕ → ℝ) (G.load_balance P reg (P.opposite (C.head j)))
  rw [P.factor_opposite,G.retained_opposite] at b
  simp only [weight,L,R,ne,↓reduceIte]
  unfold partLoad at a b
  push_cast at a b
  linarith only [a,b]

theorem diff (reg : ∀ x, G.deg x = d) (j : J) (hr : (C.R j).Nonempty) :
    (d:ℝ) * |((C.L j).card:ℝ) - (C.R j).card| ≤ weight (P := P) G (C.body j) := by
  have a : 0 ≤ weight (P := P) G (C.L j) := by unfold weight; positivity
  have b : 0 ≤ weight (P := P) G (C.R j) := by unfold weight; positivity
  have total : weight (P := P) G (C.body j) = weight (P := P) G (C.L j) +
      weight (P := P) G (C.R j) := sum_union (C.disjoint j)
  rw [total,← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d),← abs_mul,← C.signed G reg j hr]
  exact abs_sub_le_iff.mpr ⟨by linarith only [b],by linarith only [a]⟩

end Grouping
end
end MultiTotal.Graph
