import TotalColoring.FlowLoadsPick

/-! Section 7, visited vertices. Include the starting vertex in every
transfer and count each vertex only once in each color. -/

namespace TotalColoring.Flow

open Finset
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] {S : C → Finset V} {n k : ℕ}

def used (x : Index S → Pick V n) (c : C) : Finset V :=
  univ.filter fun v => ∃ i, i.1 = c ∧ v ∈ i.2.val :: Pick.tail (x i)

theorem mem_used (x : Index S → Pick V n) (c : C) (v : V) :
    v ∈ used x c ↔ ∃ i, i.1 = c ∧ v ∈ i.2.val :: Pick.tail (x i) := by
  rw [used, mem_filter, and_iff_right (mem_univ _)]

variable [DecidableEq V]

structure WatchBound (S : C → Finset V) (x : Index S → Pick V n)
    (U : Finset (Finset V)) (k : ℕ) : Prop where
  sets : ∀ c, ∀ Y ∈ U, (Y ∩ used x c).card ≤ (2*n+1)*k
  colors : ∀ v, (univ.filter fun c => v ∈ used x c).card ≤ k

abbrev Test (C V : Type) := (C × Finset V) ⊕ V

def visitTest (U : Finset (Finset V)) (t : Test C V) (i : Index S) (a : Pick V n) : Prop :=
  match t with
  | .inl (c,Y) => Y ∈ U ∧ c = i.1 ∧ ∃ v ∈ Y, v ∈ i.2.val :: Pick.tail a
  | .inr v => v ∈ i.2.val :: Pick.tail a

theorem WatchBound.of_tests (hn : 0 < n) (U : Finset (Finset V))
    (x : Index S → Pick V n)
    (hit : ∀ t, (univ.filter fun i => visitTest U t i (x i)).card ≤ k) :
    WatchBound S x U k := by
  constructor
  · intro c Y hY
    let paths := univ.filter fun i => visitTest U (.inl (c,Y)) i (x i)
    let vertices (i : Index S) := (i.2.val :: Pick.tail (x i)).toFinset
    have size (i) : (vertices i).card ≤ 2*n+1 :=
      (List.toFinset_card_le _).trans (Nat.succ_le_succ (Pick.tail_length hn _))
    have sub : Y ∩ used x c ⊆ paths.biUnion vertices := by
      intro v hv
      obtain ⟨hy, hx⟩ := mem_inter.mp hv
      obtain ⟨i, eq, mem⟩ := (mem_used x c v).mp hx
      exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hY, eq.symm, v, hy, mem⟩,
        List.mem_toFinset.mpr mem⟩
    refine ((card_le_card sub).trans card_biUnion_le).trans ?_
    refine le_trans (sum_le_sum (s := paths) fun i _ => size i) ?_
    rw [sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (hit (.inl (c,Y)))
  · intro v
    let paths := univ.filter fun i => visitTest U (.inr v) i (x i)
    have sub : (univ.filter fun c => v ∈ used x c) ⊆ paths.image Sigma.fst := by
      intro c hc
      obtain ⟨i, eq, mem⟩ := (mem_used x c v).mp (mem_filter.mp hc).2
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, mem⟩, eq⟩
    exact (card_le_card sub).trans (card_image_le.trans (hit (.inr v)))

end
end TotalColoring.Flow
