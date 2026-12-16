import MultiStages.Neighborhood
import MultiTotalNext.RoundSets

/-!
## Tests on original vertices in neighborhoods of the padded host

A test is indexed by a host vertex. Its support is the preimage of
that vertex's neighborhood among the specified original vertices.
Symmetry bounds the number of tests containing each original vertex.
-/

namespace MultiTotal.Protect

open Finset SimpleGraph TotalColoring
open scoped Classical
noncomputable section

variable {V E W F I : Type} [Fintype F] (H : Graph W F)
    (ι : V ↪ W) (P : Finset V) {d : ℕ}

def hostNeighbors (y : W) := P.filter fun x => (H.view univ).Adj y (ι x)

theorem mem_hostNeighbors {y : W} {x : V} :
    x ∈ hostNeighbors H ι P y ↔ x ∈ P ∧ (H.view univ).Adj y (ι x) := mem_filter

variable [Fintype W]

theorem hostNeighbors_eq (y : W) :
    (hostNeighbors H ι P y).map ι = (H.view univ).neighborFinset y ∩ P.map ι := by
  ext w
  rw [mem_map, mem_inter, mem_neighborFinset, mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨p, adj⟩ := (mem_hostNeighbors H ι P).mp hx
    exact ⟨adj, x, p, rfl⟩
  · rintro ⟨adj, x, p, rfl⟩
    exact ⟨x, (mem_hostNeighbors H ι P).mpr ⟨p, adj⟩, rfl⟩

theorem hostNeighbors_size (reg : ∀ y, H.deg y = d) (y : W) :
    (hostNeighbors H ι P y).card ≤ d := by
  rw [← card_map ι, hostNeighbors_eq]
  refine (card_le_card inter_subset_left).trans ?_
  rw [card_neighborFinset_eq_degree]
  exact (Factor.view_degree H univ y).trans (reg y).le

theorem hostNeighbors_load (reg : ∀ y, H.deg y = d) (x : V) :
    (univ.filter fun y => x ∈ hostNeighbors H ι P y).card ≤ d := by
  have sub : (univ.filter fun y => x ∈ hostNeighbors H ι P y) ⊆
      (H.view univ).neighborFinset (ι x) := by
    intro y hy
    rw [mem_neighborFinset]
    exact ((mem_hostNeighbors H ι P).mp (mem_filter.mp hy).2).2.symm
  apply (card_le_card sub).trans
  rw [card_neighborFinset_eq_degree]
  exact (Factor.view_degree H univ _).trans (reg _).le

variable [Fintype V] [Fintype E] [Fintype I] {G : Graph V E} {S : I → Finset V}
    {C θ : ℝ}

theorem testable_host_low (reg : ∀ y, H.deg y = d) (hd : 2 ≤ d)
    (sep : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hC : 12 ≤ C) (nonneg : 0 ≤ θ) (small : θ ≤ 1) (budget : Split.err d ≤ θ * d)
    (away : ∀ x ∈ P, ∀ i, x ∉ S i) (few : ∀ x ∈ P, G.edgeTo (univ.biUnion S) x ≤ θ * d) :
    Testable G S d 1 C (fun f => ∀ y, ∑ x ∈ hostNeighbors H ι P y, (f x : ℝ) ≤ 4 * θ * d) :=
  testable_low _ hd sep hC nonneg small budget
    (hostNeighbors_size H ι P reg) (hostNeighbors_load H ι P reg)
    (fun _ x hx => away x ((mem_hostNeighbors H ι P).mp hx).1)
    (fun _ x hx => few x ((mem_hostNeighbors H ι P).mp hx).1)

theorem testable_host_undersized (reg : ∀ y, H.deg y = d) (hd : 2 ≤ d)
    (sep : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hC : 12 ≤ C) (nonneg : 0 ≤ θ) (small : θ ≤ 1) (budget : Split.err d ≤ θ * d)
    (boundary : ∀ i, ∀ x ∈ S i, ((G.star (G.boundary (S i)) x).card : ℝ) ≤ 2 * θ * d) :
    Testable G S d 1 C (fun f => ∀ y,
      ∑ x ∈ hostNeighbors H ι (univ.biUnion S) y, (f x : ℝ) ≤ 13 * θ * d) := by
  refine testable_undersized _ hd sep hC nonneg small budget
    (hostNeighbors_size H ι _ reg) (hostNeighbors_load H ι _ reg) ?_ boundary
  intro y x hx
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp ((mem_hostNeighbors H ι _).mp hx).1
  exact ⟨i, hi⟩

end
end MultiTotal.Protect
