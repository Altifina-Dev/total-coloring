import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Disjoint copies of a graph and of the sets tested in it. -/

namespace TotalColoring.Restore

open Finset SimpleGraph

variable {V K : Type} (C : Type) [Fintype C] [DecidableEq C]

def clone (G : SimpleGraph V) : SimpleGraph (C × V) where
  Adj x y := x.1 = y.1 ∧ G.Adj x.2 y.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2.ne rfl

instance cloneDecidable (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (clone C G).Adj := fun x y =>
  inferInstanceAs (Decidable (x.1 = y.1 ∧ G.Adj x.2 y.2))

variable {C}

def layer (i : C) (S : Finset V) :=
  S.map (⟨Prod.mk i, fun _ _ h => congrArg Prod.snd h⟩ : V ↪ C × V)

omit [Fintype C] [DecidableEq C] in
@[simp] theorem mem_layer (i : C) (S : Finset V) (x : C × V) :
    x ∈ layer i S ↔ i = x.1 ∧ x.2 ∈ S := by
  obtain ⟨j, x⟩ := x
  rw [layer, mem_map]
  constructor
  · rintro ⟨y, hy, eq⟩
    change (i,y) = (j,x) at eq
    cases eq
    exact ⟨rfl, hy⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨x, hx, rfl⟩

omit [Fintype C] [DecidableEq C] in
@[simp] theorem card_layer (i : C) (S : Finset V) : (layer i S).card = S.card :=
  card_map _

variable (C)

def layers [DecidableEq V] (A : Finset (Finset V)) :=
  univ.biUnion fun i : C => A.image (layer i)

def parts (Y : K → Finset V) (k : C × K) := layer k.1 (Y k.2)

variable {C}

theorem clone_neighbors [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : C) (x : V) :
    (clone C G).neighborFinset (i,x) = layer i (G.neighborFinset x) := by
  ext y
  rw [mem_layer, mem_neighborFinset, mem_neighborFinset]
  rfl

theorem clone_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : C) (x : V) : (clone C G).degree (i,x) = G.degree x := by
  rw [← card_neighborFinset_eq_degree, clone_neighbors, card_layer, card_neighborFinset_eq_degree]

end TotalColoring.Restore
