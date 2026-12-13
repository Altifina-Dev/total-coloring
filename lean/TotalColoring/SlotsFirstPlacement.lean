import TotalColoring.SlotsTightPlan
import TotalColoring.SlotsTight

/-!
# Placing first-family groups in the host

The images of the color classes of the retained graph partition the
original tight part. Every exposed neighbor lies outside the retained
neighborhood, so the same degree deficits control both the individual
and the total exposure.
-/

namespace TotalColoring.Piece

open Finset SimpleGraph Extraction
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {d : ℕ} {S : Finset V} {w μ : ℝ}
    {B : Paint G d} {C : Piece G}

namespace First

variable (first : C.First B S w)

include first

theorem mem (x : Fin C.n) : C.inclusion x ∈ S := by
  rw [← first.maps x]
  exact (first.equiv x).property

theorem covers {v : V} (hv : v ∈ S) : ∃ x, C.inclusion x = v := by
  obtain ⟨x, eq⟩ := first.equiv.surjective (⟨v, hv⟩ : (S : Set V))
  exact ⟨x, (first.maps x).symm.trans (congrArg Subtype.val eq)⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem exposed_bound (reg : G.IsRegularOfDegree d)
    (blank : ∀ e, B.edge (C.inclusion.toLineGraphEmbedding e) = none)
    (empty : ∀ x, B.vertex (C.inclusion x) = none) (v : V) (hv : v ∈ S) :
    ((B.exposed v).card : ℝ) ≤ d - degreeTo G S v := by
  let _ := C.adj
  obtain ⟨x, rfl⟩ := first.covers hv
  have eq := degreeTo_eq_induce G S (first.equiv x)
  rw [first.maps, first.equiv.degree_eq] at eq
  rw [eq, le_sub_iff_add_le]
  exact_mod_cast B.exposed_le C.inclusion reg blank empty x

theorem exposed_total (tight : FirstCore G d w μ S) (reg : G.IsRegularOfDegree d)
    (blank : ∀ e, B.edge (C.inclusion.toLineGraphEmbedding e) = none)
    (empty : ∀ x, B.vertex (C.inclusion x) = none) :
    (∑ v ∈ S, ((B.exposed v).card : ℝ)) ≤ 100 * w * (d : ℝ) ^ 2 :=
  (sum_le_sum (first.exposed_bound reg blank empty)).trans tight.cut

end First

namespace FirstPlan

variable (p : C.FirstPlan B)

def groups (i : Fin (min C.n (d + 2))) : Finset V :=
  (univ.filter fun x => p.group x = i).map ⟨C.inclusion, C.inclusion.injective⟩

theorem mem_groups {i : Fin (min C.n (d + 2))} {v : V} :
    v ∈ p.groups i ↔ ∃ x, C.inclusion x = v ∧ p.group x = i := by
  rw [groups, mem_map]
  constructor
  · rintro ⟨x, hx, eq⟩
    exact ⟨x, eq, (mem_filter.mp hx).2⟩
  · rintro ⟨x, eq, hx⟩
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, eq⟩

theorem small (i : Fin (min C.n (d + 2))) : (p.groups i).card ≤ 2 := by
  rw [groups, card_map]
  exact p.cap i

theorem apart (i j : Fin (min C.n (d + 2))) (v : V)
    (hi : v ∈ p.groups i) (hj : v ∈ p.groups j) : i = j := by
  obtain ⟨x, rfl, rfl⟩ := p.mem_groups.mp hi
  obtain ⟨y, eq, rfl⟩ := p.mem_groups.mp hj
  exact congrArg p.group (C.inclusion.injective eq.symm)

theorem cover (first : C.First B S w) (v : V) : (∃ i, v ∈ p.groups i) ↔ v ∈ S := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨x, rfl, _⟩ := p.mem_groups.mp hi
    exact first.mem x
  · intro hv
    obtain ⟨x, rfl⟩ := first.covers hv
    exact ⟨p.group x, p.mem_groups.mpr ⟨x, rfl, rfl⟩⟩

theorem indep (first : C.First B S w) (i : Fin (min C.n (d + 2))) (x y : V)
    (hx : x ∈ p.groups i) (hy : y ∈ p.groups i) : ¬G.Adj x y := by
  obtain ⟨u, rfl, hu⟩ := p.mem_groups.mp hx
  obtain ⟨v, rfl, hv⟩ := p.mem_groups.mp hy
  exact fun adj => p.group.valid (first.induced u v adj) (hu.trans hv.symm)

variable [DecidableRel G.Adj]

include p in
theorem size (first : C.First B S w) (tight : FirstCore G d w μ S) :
    |(Fintype.card (Fin (min C.n (d + 2))) : ℝ) - d| ≤ 100 * w * d := by
  have eq : C.n = S.card := by simpa using Fintype.card_congr first.equiv.toEquiv
  have count := Fintype.card_le_of_surjective p.group p.onto
  rw [Fintype.card_fin C.n, eq] at count
  apply abs_le.mpr
  constructor
  · rw [Fintype.card_fin, eq, Nat.cast_min, le_sub_iff_add_le, le_min_iff]
    refine ⟨le_sub_iff_add_le.mp (abs_le.mp tight.size).1, ?_⟩
    have nonneg := (abs_nonneg _).trans tight.size
    push_cast
    linarith only [nonneg]
  · have cmp : (Fintype.card (Fin (min C.n (d + 2))) : ℝ) ≤ S.card := by
      rw [eq]
      exact_mod_cast count
    linarith only [cmp, (abs_le.mp tight.size).2]

theorem degree [Fintype V] (first : C.First B S w) (tight : FirstCore G d w μ S)
    (reg : G.IsRegularOfDegree d) (blank : ∀ e, B.edge (C.inclusion.toLineGraphEmbedding e) = none)
    (empty : ∀ x, B.vertex (C.inclusion x) = none) (i : Fin (min C.n (d + 2))) (v : V)
    (hv : v ∈ p.groups i) : ((B.exposed v).card : ℝ) ≤ μ * d := by
  have mem := (p.cover first v).mp ⟨i, hv⟩
  linarith only [first.exposed_bound reg blank empty v mem, tight.inside v mem]

end FirstPlan

end
end TotalColoring.Piece
