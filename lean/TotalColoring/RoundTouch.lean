import TotalColoring.RoundStack

/-! Any nonzero contribution of a component to row x has a witness
at some site (i,x). Counting witnesses bounds the number of columns
of that row, the signs used there, and the rows affected by a sign. -/

namespace TotalColoring.Round

open Finset SimpleGraph
open scoped Classical

variable {I V : Type} [Fintype I]

private theorem delta_site {A B : SimpleGraph (I × V)} {c : (chain A B).ConnectedComponent}
    {x y : V} (ne : delta A B c x y ≠ 0) :
    ∃ i, mark A B (i, x) = c ∧ (chain A B).Adj (i, x) (i, y) := by
  by_contra no
  apply ne
  unfold delta
  apply sum_eq_zero
  intro i _
  split
  · rename_i eq
    by_contra nz
    exact no ⟨i, eq, diff_adj nz⟩
  · rfl

variable [Fintype V] [DecidableEq V]

theorem delta_degree (A B : SimpleGraph (I × V)) [Fintype (chain A B).ConnectedComponent]
    [DecidableEq (chain A B).ConnectedComponent] (ha : Thin A) (hb : Thin B) (x : V) :
    (univ.filter fun z => ∃ c, delta A B c x z ≠ 0).card ≤ 2 * Fintype.card I := by
  let row (G : SimpleGraph (I × V)) (i : I) := univ.filter fun y => G.Adj (i, x) (i, y)
  have size (G : SimpleGraph (I × V)) (thin : Thin G) (i : I) : (row G i).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    exact congrArg Prod.snd (thin _ _ _ (mem_filter.mp hy).2 (mem_filter.mp hz).2)
  let cols (i : I) := row A i ∪ row B i
  have two (i : I) : (cols i).card ≤ 2 :=
    (card_union_le _ _).trans (Nat.add_le_add (size A ha i) (size B hb i))
  have sub : (univ.filter fun z => ∃ c, delta A B c x z ≠ 0) ⊆ univ.biUnion cols := by
    intro y hy
    obtain ⟨c, nz⟩ := (mem_filter.mp hy).2
    obtain ⟨i, _, adj⟩ := delta_site nz
    refine mem_biUnion.mpr ⟨i, mem_univ _, mem_union.mpr ?_⟩
    exact adj.imp (fun a => mem_filter.mpr ⟨mem_univ _, a⟩)
      (fun b => mem_filter.mpr ⟨mem_univ _, b⟩)
  calc
    _ ≤ (univ.biUnion cols).card := card_le_card sub
    _ ≤ ∑ i, (cols i).card := card_biUnion_le
    _ ≤ ∑ _i : I, 2 := sum_le_sum fun i _ => two i
    _ = _ := by rw [sum_const, smul_eq_mul, card_univ, mul_comm]

omit [Fintype V] [DecidableEq V] in
theorem delta_local (A B : SimpleGraph (I × V)) [Fintype (chain A B).ConnectedComponent]
    [DecidableEq (chain A B).ConnectedComponent] (x : V) :
    (touches (delta A B) x).card ≤ Fintype.card I := by
  have sub : touches (delta A B) x ⊆ univ.image (fun i => mark A B (i, x)) := by
    intro c hc
    obtain ⟨y, nz⟩ := (mem_touches _ _ _).mp hc
    obtain ⟨i, eq, _⟩ := delta_site nz
    exact mem_image.mpr ⟨i, mem_univ _, eq⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq card_univ)

theorem delta_support (A B : SimpleGraph (I × V)) [Fintype (chain A B).ConnectedComponent]
    [DecidableEq (chain A B).ConnectedComponent] (c : (chain A B).ConnectedComponent) :
    (univ.filter fun x => c ∈ touches (delta A B) x).card ≤
      (univ.filter fun z => mark A B z = c).card := by
  let sites := univ.filter fun z => mark A B z = c
  have sub : (univ.filter fun x => c ∈ touches (delta A B) x) ⊆ sites.image Prod.snd := by
    intro x hx
    obtain ⟨y, nz⟩ := (mem_touches _ _ _).mp (mem_filter.mp hx).2
    obtain ⟨i, eq, _⟩ := delta_site nz
    exact mem_image.mpr ⟨(i, x), mem_filter.mpr ⟨mem_univ _, eq⟩, rfl⟩
  exact (card_le_card sub).trans card_image_le

end TotalColoring.Round
