import MultiTotal.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find

/-! The three inequalities in a total coloring, and the two minimum palette sizes. -/

namespace MultiTotal.Graph

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

def deg (v : V) := (G.star univ v).card
def delta := univ.sup G.deg

def bundle (x y : V) : Finset E :=
  univ.filter fun e => x ≠ y ∧ G.Inc x e ∧ G.Inc y e

def mu := univ.sup fun x => univ.sup fun y => (G.bundle x y).card

theorem deg_le (v : V) : G.deg v ≤ G.delta :=
  le_sup (f := G.deg) (mem_univ v)

theorem bundle_le (x y : V) : (G.bundle x y).card ≤ G.mu :=
  le_trans (le_sup (f := fun z => (G.bundle x z).card) (mem_univ y))
    (le_sup (f := fun w => univ.sup fun z => (G.bundle w z).card) (mem_univ x))

def Edges (k : ℕ) : Prop :=
  ∃ c : E → ℕ, G.Proper univ c ∧ ∀ e, c e < k

def Vertices (k : ℕ) (u : V → ℕ) : Prop :=
  (∀ v, u v < k) ∧ ∀ e, u (G.a e) ≠ u (G.b e)

def Total (k : ℕ) : Prop :=
  ∃ (u : V → ℕ) (c : E → ℕ), G.Vertices k u ∧ G.Proper univ c ∧
    ∀ e, c e < k ∧ ∀ v, G.Inc v e → c e ≠ u v

omit [Fintype V] in
theorem exists_edges : ∃ k, G.Edges k := by
  let f := Fintype.equivFin E
  exact ⟨_, fun e => (f e).val, fun _ _ _ _ _ h => f.injective (Fin.ext h),
    fun e => (f e).isLt⟩

theorem exists_total : ∃ k, G.Total k := by
  let f := Fintype.equivFin V
  let g := Fintype.equivFin E
  refine ⟨Fintype.card V + Fintype.card E, fun v => (f v).val,
    fun e => Fintype.card V + (g e).val, ⟨fun v => ?_, fun e h => ?_⟩, ?_, ?_⟩
  · exact lt_of_lt_of_le (f v).isLt (Nat.le_add_right _ _)
  · exact G.ne e (f.injective (Fin.ext h))
  · intro _ _ _ _ _ h
    exact g.injective (Fin.ext (Nat.add_left_cancel h))
  · intro e
    refine ⟨Nat.add_lt_add_left (g e).isLt _, fun v _ => ?_⟩
    exact ne_of_gt (lt_of_lt_of_le (f v).isLt (Nat.le_add_right _ _))

def index := Nat.find G.exists_edges
def chi := Nat.find G.exists_total

omit [Fintype V] in
theorem edges_index : G.Edges G.index := Nat.find_spec G.exists_edges
theorem total_chi : G.Total G.chi := Nat.find_spec G.exists_total

variable {G} {k l : ℕ}

omit [Fintype V] in
theorem Edges.index_le (h : G.Edges k) : G.index ≤ k :=
  Nat.find_min' G.exists_edges h

theorem Total.chi_le (h : G.Total k) : G.chi ≤ k :=
  Nat.find_min' G.exists_total h

omit [Fintype V] in
theorem Edges.mono (h : G.Edges k) (hle : k ≤ l) : G.Edges l := by
  obtain ⟨c, hc, hr⟩ := h
  exact ⟨c, hc, fun e => lt_of_lt_of_le (hr e) hle⟩

omit [Fintype V] in
theorem Total.mono (h : G.Total k) (hle : k ≤ l) : G.Total l := by
  obtain ⟨u, c, ⟨hu, ha⟩, hc, hr⟩ := h
  exact ⟨u, c, ⟨fun v => lt_of_lt_of_le (hu v) hle, ha⟩, hc,
    fun e => ⟨lt_of_lt_of_le (hr e).1 hle, (hr e).2⟩⟩

omit [Fintype V] in
theorem Total.edges (h : G.Total k) : G.Edges k := by
  obtain ⟨_, c, _, hc, hr⟩ := h
  exact ⟨c, hc, fun e => (hr e).1⟩

variable (G)

theorem index_le_chi : G.index ≤ G.chi := G.total_chi.edges.index_le

theorem delta_le_index : G.delta ≤ G.index := by
  obtain ⟨c, hc, hr⟩ := G.edges_index
  apply Finset.sup_le
  intro v _
  calc
    G.deg v = ((G.star univ v).image c).card := (card_image_iff.mpr (hc v)).symm
    _ ≤ (range G.index).card := card_le_card (image_subset_iff.mpr fun e _ => mem_range.mpr (hr e))
    _ = _ := card_range _

theorem delta_lt_chi [Nonempty V] : G.delta < G.chi := by
  obtain ⟨u, c, hu, hc, hr⟩ := G.total_chi
  have pos : 0 < G.chi := Nat.zero_lt_of_lt (hu.1 (Classical.arbitrary V))
  suffices G.delta ≤ G.chi - 1 by omega
  apply Finset.sup_le
  intro v _
  have sub : insert (u v) ((G.star univ v).image c) ⊆ range G.chi := by
    refine insert_subset (mem_range.mpr (hu.1 v)) ?_
    exact image_subset_iff.mpr fun e _ => mem_range.mpr (hr e).1
  have fresh : u v ∉ (G.star univ v).image c := by
    rintro h
    obtain ⟨e, he, eq⟩ := mem_image.mp h
    exact (hr e).2 v ((G.mem_star.mp he).2) eq
  have bd := card_le_card sub
  rw [card_insert_of_notMem fresh, card_image_iff.mpr (hc v), card_range] at bd
  unfold deg
  omega

end
end MultiTotal.Graph
