import MultiTotalNext.FirstContacts
import TotalColoring.RouteMenu

/-! Selection data for a multigraph's simple support. The bounded-degree
contact estimates give both the missing ordered pairs and the restriction
to actual neighbors in every large constraint neighborhood. We use the
same real sites and private leaves as v66 Closed, ContactMisses and RouteMenu. -/

namespace MultiTotal.First.Contacts

open Finset TotalColoring.Extraction TotalColoring.LargeCore TotalColoring.Selection
open TotalColoring.Extraction.Contacts (closed_at closed_other erased)
open scoped Classical

variable {V U : Type} [Fintype V] [DecidableEq U]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {w θ : ℝ} {X : Finset V} {T : Finset (Finset V)}
    (h : MultiTotal.First.Contacts G d w X T) (j : V ↪ U) {Y : Finset U}
    (incl : ∀ x ∈ X, j x ∈ Y)

omit [Fintype V] in
private theorem high_inside (hd : 0 < d) (small : w ^ 2 ≤ 1) (u : U) (hu : u ∈ Y)
    (high : (1 - w ^ 2 / 100) * d ≤ ((closed G d θ X T j Y u).erase u).card) :
    ∃ x ∈ X, j x = u := by
  by_contra! no
  rw [closed_other j hu no, erase_singleton, card_empty, Nat.cast_zero] at high
  exact (not_le_of_gt (mul_pos (by linarith only [small]) (show 0 < (d : ℝ) by positivity))) high

include h incl

theorem size_closed (hd : 0 < d) (ht : 0 < θ) (pos : 0 ≤ w)
    (tiny : 100 * w ≤ θ ^ 3 / 100) (u : U) :
    ((closed G d θ X T j Y u).card : ℝ) ≤ d + 1 := by
  by_cases hu : u ∈ Y
  · by_cases inside : ∃ x ∈ X, j x = u
    · obtain ⟨x, hx, rfl⟩ := inside
      rw [closed_at j incl x hx]
      have cap := (h.neighbors hd ht pos tiny x).2
      have bound := card_insert_le (j x) (((constraint G d θ X T).neighborFinset x).map j)
      rw [card_map, SimpleGraph.card_neighborFinset_eq_degree] at bound
      exact_mod_cast bound.trans (Nat.add_le_add_right cap 1)
    · push Not at inside
      rw [closed_other j hu inside, card_singleton]
      simp
  · simp [closed, hu]
    positivity

theorem menu_pairs (hd : 0 < d) (ht : 0 < θ) (pos : 0 ≤ w)
    (tiny : 100 * w ≤ θ ^ 3 / 100) (beta : w ^ 2 ≤ θ) (small : w ^ 2 ≤ 1)
    (large : 4 ≤ w ^ 2 * d) (u : U) (hu : u ∈ Y)
    (high : (1 - w ^ 2 / 100) * d ≤ ((closed G d θ X T j Y u).erase u).card) :
    w ^ 2 * d ^ 2 / 4 ≤ ((nonedges (closed G d θ X T j Y)
      ((closed G d θ X T j Y u).erase u)).card : ℝ) := by
  obtain ⟨x, hx, rfl⟩ := high_inside j hd small u hu high
  rw [erased j incl x hx] at high ⊢
  rw [card_map, SimpleGraph.card_neighborFinset_eq_degree] at high
  refine (h.neighborhood hd ht pos tiny beta small large x high).trans ?_
  let J := constraint G d θ X T
  let f : V × V ↪ U × U := ⟨fun z => (j z.1, j z.2),
    fun _ _ he => Prod.ext (j.injective (congrArg Prod.fst he))
      (j.injective (congrArg Prod.snd he))⟩
  have sub : (missingPairs J (J.neighborFinset x)).map f ⊆
      nonedges (closed G d θ X T j Y) ((J.neighborFinset x).map j) := by
    intro z hz
    obtain ⟨⟨y, v⟩, hpair, rfl⟩ := mem_map.mp hz
    obtain ⟨mem, ne, no⟩ := mem_filter.mp hpair
    obtain ⟨hy, hv⟩ := mem_product.mp mem
    have old := (h.neighbors hd ht pos tiny x).1
    refine mem_nonedges.mpr ⟨mem_map.mpr ⟨y, hy, rfl⟩, mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
    change j v ∉ closed G d θ X T j Y (j y)
    rw [closed_at j incl y (old hy)]
    intro adj
    rcases mem_insert.mp adj with eq | hit
    · exact ne (j.injective eq.symm)
    obtain ⟨a, ha, same⟩ := mem_map.mp hit
    obtain rfl := j.injective same
    exact no ((J.mem_neighborFinset _ _).mp ha)
  have count := card_le_card sub
  rw [card_map] at count
  exact Nat.cast_le.mpr count

theorem closed_misses (hd : 0 < d) (ht : 0 < θ) (pos : 0 ≤ w)
    (tiny : 100 * w ≤ θ ^ 3 / 100) (beta : w ^ 2 ≤ θ) (small : w ^ 2 ≤ 1)
    (u : U) (hu : u ∈ Y)
    (high : (1 - w ^ 2 / 100) * d ≤ ((closed G d θ X T j Y u).erase u).card)
    (miss : Finset U) (b : ℝ)
    (few : ∀ x ∈ X, (((X.filter (G.Adj x)).map j ∩ miss).card : ℝ) ≤ b) :
    ((((closed G d θ X T j Y u).erase u) ∩ miss).card : ℝ) ≤ b := by
  obtain ⟨x, hx, rfl⟩ := high_inside j hd small u hu high
  rw [erased j incl x hx] at high ⊢
  rw [card_map, SimpleGraph.card_neighborFinset_eq_degree] at high
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (few x hx)
  intro z hz
  obtain ⟨hey, hit⟩ := mem_inter.mp hz
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hey
  exact mem_inter.mpr ⟨mem_map.mpr ⟨y, h.original hd ht pos tiny beta x high hy, rfl⟩, hit⟩

end MultiTotal.First.Contacts

namespace TotalColoring.Oriented.System

open Finset Extraction Selection
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    (D : System C S n (τ₁ / d) τ)

structure Multilink (D : System C S n (τ₁ / d) τ)
    (G : SimpleGraph Z) [DecidableRel G.Adj] (X : Finset Z) (A : Finset (Finset Z))
    (j : Z ↪ V) (w θ B : ℝ) : Prop where
  contacts : MultiTotal.First.Contacts G d w X A
  incl : ∀ x ∈ X, j x ∈ S
  big : 5 ≤ d
  ht : 0 < θ
  pos : 0 ≤ w
  tiny : 100 * w ≤ θ ^ 3 / 100
  beta : w ^ 2 ≤ θ
  small : w ^ 2 ≤ 1
  large : 4 ≤ w ^ 2 * d
  nn : 0 ≤ τ₁
  row : τ + 5 * τ₁ ≤ 1 / 2
  loss : 2 * B * d ≤ w ^ 2 * d ^ 2 / 4 - w ^ 2 * d ^ 2 / 10
  balance : ∀ x ∈ X, ∀ c, (by
    classical
    exact (((X.filter (fun y => G.Adj x y ∧ ¬D.good c (j y))).card) : ℝ) ≤ B)

variable {j : Z ↪ V}

omit [Fintype C] in
theorem multi_balance (h : D.Multilink G X A j w θ B) (c : C) (x : Z) (hx : x ∈ X) :
    ((((X.filter (G.Adj x)).map (j.trans (embed V C (Route V n)))) ∩
      D.missedSet c).card : ℝ) ≤ B := by
  classical
  let e := j.trans (embed V C (Route V n))
  let Y := X.filter (fun y => G.Adj x y ∧ ¬D.good c (j y))
  have sub : ((X.filter (G.Adj x)).map e ∩ D.missedSet c) ⊆ Y.map e := by
    intro z hz
    obtain ⟨hit, miss⟩ := mem_inter.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hit
    obtain ⟨ext, adj⟩ := mem_filter.mp hy
    exact mem_map.mpr ⟨y, mem_filter.mpr ⟨ext, adj, (D.missed_iff c _ (h.incl y ext)).mp miss⟩, rfl⟩
  have cmp := card_le_card sub
  rw [card_map] at cmp
  exact le_trans (Nat.cast_le.mpr cmp) (h.balance x hx c)

def multiMenu (h : D.Multilink G X A j w θ B) : MenuData (Trial V C n) (Site V C n) C := by
  let e := embed V C (Route V n)
  let Y := S.map e
  let f := j.trans e
  let N := closed G d θ X A f Y
  have incl (x : Z) (hx : x ∈ X) : f x ∈ Y := mem_map.mpr ⟨j x, h.incl x hx, rfl⟩
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 5) h.big
  refine {
    graph := incidence S N
    real := Y
    closedOn := fun u hu v hv => Contacts.closed_on f incl u hu v hv
    refl := ?_
    leaves := ?_
    a := first
    b := last S
    ends := fun _ => rfl
    degree := d
    beta := w ^ 2
    tau := τ
    tau₁ := τ₁
    missed := D.missedSet
    missBound := B
    full := full S D.weights
    degree_ge := by exact_mod_cast h.big
    size := h.contacts.size_closed f incl hd h.ht h.pos h.tiny
    nonneg := fun p => (bounds S D.weights D.nonneg p).1
    upper := Oriented.upper S N D.weights D.nonneg D.symmetric D.upper
    lower := ?_
    entry := ?_
    tau₁_nonneg := h.nn
    row_loss := h.row
    pair_loss := h.loss
    dense := ?_
  }
  · intro x hx
    change x ∈ closed G d θ X A f Y x
    simp [closed, hx]
  · intro x hx
    change closed G d θ X A f Y x = ∅
    exact ite_eq_right hx
  · intro u hu c hm
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hu
    exact (D.lower c x (Classical.byContradiction fun ng => hm ((D.missed_iff c x hx).mpr ng))).trans_eq
      (real_row S N D.weights D.symmetric x hx c).symm
  · intro u hu v hv c
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
    exact (real_entry S N D.weights D.symmetric x hx y hy c).trans_le (D.entry c x y hy)
  · intro u hu high
    exact ⟨h.contacts.menu_pairs f incl hd h.ht h.pos h.tiny h.beta h.small h.large u hu high,
      fun c => h.contacts.closed_misses f incl hd h.ht h.pos h.tiny h.beta h.small
        u hu high _ B (D.multi_balance h c)⟩

end
end TotalColoring.Oriented.System
