import TotalColoring.RestoreData
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Incoming arcs grouped by their destination. A source reads only
the tests containing one of its neighbors. -/

namespace TotalColoring.Restore

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def incoming (S : Finset V) :=
  univ.filter fun e : V × V => e.2 ∈ S ∧ G.Adj e.1 e.2

private theorem incoming_by {M : Type} [AddCommMonoid M] (S : Finset V) (w : V → M) :
    ∑ e ∈ incoming G S, w e.1 = ∑ y ∈ S, ∑ x ∈ G.neighborFinset y, w x := by
  rw [incoming, sum_filter, Fintype.sum_prod_type, sum_comm,
    ← Fintype.sum_ite_mem S (fun y => ∑ x ∈ G.neighborFinset y, w x)]
  apply sum_congr rfl
  intro y _
  have row : G.neighborFinset y = univ.filter fun x => G.Adj x y := by
    ext x
    rw [mem_neighborFinset, mem_filter, G.adj_comm y x]
    simp
  by_cases hy : y ∈ S <;> simp [hy, row, sum_filter]

theorem incoming_sum (S : Finset V) (q : V → ℕ) (b : ℝ) :
    budget q b (incoming G S) = (∑ y ∈ S, ∑ x ∈ G.neighborFinset y, (q x : ℝ)) / b := by
  rw [budget, ← incoming_by G S (fun x => (q x : ℝ))]
  simp only [div_eq_mul_inv, sum_mul]

theorem incoming_card (S : Finset V) {d : ℕ} (low : ∀ x, G.degree x ≤ d) :
    (incoming G S).card ≤ S.card * d := by
  have count := incoming_by G S (fun _ => (1 : ℕ))
  simp only [sum_const, card_neighborFinset_eq_degree, smul_eq_mul, mul_one] at count
  calc
    _ = ∑ y ∈ S, G.degree y := count
    _ ≤ ∑ _y ∈ S, d := sum_le_sum fun y _ => low y
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem incoming_readers {d n : ℕ} (low : ∀ x, G.degree x ≤ d) (A : Finset (Finset V))
    (few : ∀ y, (A.filter fun S => y ∈ S).card ≤ n) (x : V) :
    ((A.image (incoming G)).filter fun T => x ∈ T.image Prod.fst).card ≤ d * n := by
  let tests (y : V) := (A.filter fun S => y ∈ S).image (incoming G)
  have sub : ((A.image (incoming G)).filter fun T => x ∈ T.image Prod.fst) ⊆
      (G.neighborFinset x).biUnion tests := by
    intro T ht
    obtain ⟨hit, hx⟩ := mem_filter.mp ht
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hit
    obtain ⟨⟨z, y⟩, arc, eq⟩ := mem_image.mp hx
    change z = x at eq
    subst z
    obtain ⟨_, hy, adj⟩ := mem_filter.mp arc
    exact mem_biUnion.mpr ⟨y, (G.mem_neighborFinset x y).mpr adj,
      mem_image_of_mem _ (mem_filter.mpr ⟨hs, hy⟩)⟩
  calc
    _ ≤ ((G.neighborFinset x).biUnion tests).card := card_le_card sub
    _ ≤ ∑ y ∈ G.neighborFinset x, (tests y).card := card_biUnion_le
    _ ≤ ∑ _y ∈ G.neighborFinset x, n := sum_le_sum fun y _ => card_image_le.trans (few y)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
      exact Nat.mul_le_mul_right _ (low x)

end TotalColoring.Restore
