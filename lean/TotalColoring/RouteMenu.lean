import TotalColoring.Routes
import TotalColoring.OrientedEntry
import TotalColoring.ContactMisses
import TotalColoring.SelectionMenuEntries

/-! Combine the constraint graph, the stopped walk and the selection
process. The missed-neighbor assumption is imposed only on actual edges
of the original graph incident with an exterior vertex. -/

namespace TotalColoring.Oriented.System

open Finset Extraction Selection
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}

abbrev Trial (V C : Type) (n : ℕ) := Path V C (Route V n)
abbrev Site (V C : Type) (n : ℕ) := Node V C (Route V n)

variable (D : System C S n (τ₁ / d) τ)

instance routeDecEq (V : Type) (n : ℕ) : DecidableEq (Route V n) :=
  Classical.typeDecidableEq _

open scoped Classical in
def missedSet (c : C) : Finset (Site V C n) :=
  (S.filter (fun y => ¬D.good c y)).map (embed V C (Route V n))

omit [Fintype C] [DecidableEq C] in
theorem missed_iff (c : C) (y : V) (hy : y ∈ S) :
    Sum.inl y ∈ D.missedSet c ↔ ¬D.good c y := by
  classical
  change embed V C (Route V n) y ∈ D.missedSet c ↔ _
  rw [missedSet, mem_map', mem_filter, and_iff_right hy]

/-- The jump-system estimates are independent of these graph and
balance assumptions. In particular no nonedge counts are assumed. -/
structure Link (D : System C S n (τ₁ / d) τ)
    (G : SimpleGraph Z) [DecidableRel G.Adj] (X : Finset Z) (A : Finset (Finset Z))
    (j : Z ↪ V) (w θ B : ℝ) : Prop where
  contacts : Contacts G d w X A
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
theorem mapped_balance (h : D.Link G X A j w θ B) (c : C) (x : Z) (hx : x ∈ X) :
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

def menu (h : D.Link G X A j w θ B) : MenuData (Trial V C n) (Site V C n) C := by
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
        u hu high _ B (D.mapped_balance h c)⟩

end
end TotalColoring.Oriented.System
