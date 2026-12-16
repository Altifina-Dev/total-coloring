import MultiStep.Jump

/-! On an ordinary vertex, every positive matching step ends at a
matched vertex. The two occupancy bounds add on each paired core. -/

namespace MultiTotal.Walk

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] {G : Graph V E} {U : Finset E}

def matched (G : Graph V E) (U : Finset E) : Finset V :=
  univ.filter fun y => (G.star U y).Nonempty

@[simp] theorem mem_matched {y : V} : y ∈ matched G U ↔ (G.star U y).Nonempty := by
  simp only [matched, mem_filter, mem_univ, true_and]

theorem card_matched [DecidableEq V] (G : Graph V E) (U : Finset E) (Y : Finset V) :
    ((Y ∩ matched G U).card : ℝ) = hits G U Y := by
  have eq : Y ∩ matched G U = Y.filter fun y => (G.star U y).Nonempty := by
    ext y
    rw [mem_inter, mem_matched, mem_filter]
  rw [eq, hits]

namespace ReserveData

variable [Fintype I] [DecidableEq V] [Fintype E] [DecidableEq E] {R : Finset E}
    {D : V → ℝ} {A B : I → Finset V} {S : Finset V}
    {d N γ η u t l : ℝ} (p : ReserveData G R D A B S d N γ η u t l)
    (hm : G.Matching U) (o : ∀ i, Occupied G U (A i) (B i) η d)

include p hm o

theorem support :
    (∀ x ∈ S, ∀ y ∉ matched G U, matchMatrix G U A B x y = 0) ∧
    (∀ i, (((A i ∪ B i) ∩ matched G U).card : ℝ) ≤ 6 * η * d) := by
  constructor
  · intro x hx y hy
    have m := p.matching hm o
    by_contra nz
    have pos := lt_of_le_of_ne (m.kernel.nn x y) (Ne.symm nz)
    rcases m.support x y pos with ⟨e, ⟨hu, he⟩, _⟩ | ⟨_, _, i, hit⟩
    · simp only [Graph.bundle, mem_filter, mem_univ, true_and] at he
      exact hy (mem_matched.mpr ⟨e, G.mem_star.mpr ⟨hu, he.2.2⟩⟩)
    · exact p.zones.out x hx i (mem_union.mpr (hit.imp And.left And.left))
  · intro i
    rw [union_inter_distrib_right,
      card_union_of_disjoint ((p.zones.ab i).mono inter_subset_left inter_subset_left),
      Nat.cast_add, card_matched, card_matched]
    linarith only [(o i).left, (o i).right]

theorem match_diag : ∀ x, matchMatrix G U A B x x = 0 := (p.matching hm o).diag

theorem match_missed : ∀ x, ¬ matchGood G U S x → ∀ y, matchMatrix G U A B x y = 0 :=
  (p.matching hm o).zero

end ReserveData
end
end MultiTotal.Walk
