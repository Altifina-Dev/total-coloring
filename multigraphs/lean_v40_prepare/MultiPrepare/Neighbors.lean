import MultiTotalNext.RoundOdd
import MultiFactors.Frame

/-! Regular neighbors in the initial auxiliary graph. Only bundles
between two regular vertices have a uniform multiplicity bound. -/

namespace MultiTotal.Prepare

open Finset TotalColoring TotalColoring.EvenHost
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (R : Finset V) {d N μ : ℕ}

def nbr (x : V) := R ∩ (G.view univ).neighborFinset x

theorem mem_nbr (x y : V) :
    y ∈ nbr G R x ↔ y ∈ R ∧ (G.view univ).Adj x y := by
  rw [nbr,mem_inter,SimpleGraph.mem_neighborFinset]

theorem nbr_degree (x : V) :
    (nbr G R x).card ≤ G.deg x := by
  refine (card_le_card inter_subset_right).trans ?_
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  exact Factor.view_degree G univ x

theorem nbr_count {Y : Finset V} (sub : Y ⊆ R) (x : V) :
    Extraction.degreeTo (G.view univ) Y x = ((Y ∩ nbr G R x).card:ℝ) := by
  have eq : Y.filter ((G.view univ).Adj x) = Y ∩ nbr G R x := by
    ext y
    rw [mem_filter,mem_inter,mem_nbr]
    exact ⟨fun h => ⟨h.1,sub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [Extraction.degreeTo,eq]

def toReg (x : V) := (G.star univ x).filter fun e => G.other x e ∈ R

theorem regular_count (mult : ∀ x ∈ R, ∀ y ∈ R, (G.bundle x y).card ≤ μ)
    (x : V) (hx : x ∈ R) : (toReg G R x).card ≤ μ * (nbr G R x).card := by
  have sub : toReg G R x ⊆ (nbr G R x).biUnion (G.bundle x) := by
    intro e he
    obtain ⟨hs,ho⟩ := mem_filter.mp he
    have inc := (G.mem_star.mp hs).2
    have adj : (G.view univ).Adj x (G.other x e) := by
      refine ⟨e,mem_univ _,?_⟩
      rcases inc with h | h
      · exact Or.inl ⟨h,by simp [Graph.other,h]⟩
      · have ne : G.a e ≠ x := fun a => G.ne e (a.trans h.symm)
        exact Or.inr ⟨by simp [Graph.other,ne],h⟩
    refine mem_biUnion.mpr ⟨_,(mem_nbr G R x _).mpr ⟨ho,adj⟩,?_⟩
    simp only [Graph.bundle,mem_filter,mem_univ,true_and]
    exact ⟨adj.ne,inc,(G.other_spec inc).2⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  refine (sum_le_sum (g := fun _ => μ) fun y hy =>
    mult x hx y ((mem_nbr G R x y).mp hy).1).trans ?_
  simp [mul_comm]

def many (d : ℕ) (X : Finset V) := X.filter fun x => d ≤ 2*(toReg G R x).card

theorem many_nbr {X : Finset V} (sub : X ⊆ R)
    (mult : ∀ x ∈ R, ∀ y ∈ R, (G.bundle x y).card ≤ μ)
    {x : V} (hx : x ∈ many G R d X) : (d:ℝ) ≤ 2*μ*(nbr G R x).card := by
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  have le := h.trans (Nat.mul_le_mul_left 2 (regular_count G R mult x (sub hx)))
  rw [← mul_assoc] at le
  exact_mod_cast le

end
end MultiTotal.Prepare
