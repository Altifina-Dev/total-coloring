import TotalColoring.LateComplete
import TotalColoring.KempeAverages

/-! Discard auxiliary edges from both palettes. Restricting the
early palette first changes the graph on which the late colors live.
At sites with all incident edges retained, the free colors and the
counts of used colors are unchanged. -/

namespace TotalColoring.Oriented.System

open Finset
open scoped Classical

variable {V C E : Type} {L : SimpleGraph V} (M : Classes L C) (K : SimpleGraph V)

def Classes.restrict : Classes K C where
  edge c x y := M.edge c x y ∧ K.Adj x y
  sub h := h.2
  symm h := ⟨M.symm h.1, h.2.symm⟩
  unique h k := M.unique h.1 k.1
  color h k := M.color h.1 k.1

theorem Classes.restrict_free (x : V) (same : ∀ y, L.Adj x y → K.Adj x y) (c : C) :
    (M.restrict K).free c x ↔ M.free c x :=
  ⟨fun free y h => free y ⟨h, same y (M.sub h)⟩, fun free y h => free y h.1⟩

theorem Classes.restrict_count (S : Finset V) (same : ∀ x ∈ S, ∀ y, L.Adj x y → K.Adj x y)
    (c : C) : (M.restrict K).count c S = M.count c S := by
  have eq : (S.filter fun x => ¬(M.restrict K).free c x) = S.filter fun x => ¬M.free c x :=
    filter_congr fun x hx => not_congr (M.restrict_free K x (same x hx) c)
  rw [Classes.count, Classes.count, eq]

theorem Classes.restrict_used (S : Finset V) (same : ∀ x ∈ S, ∀ y, L.Adj x y → K.Adj x y)
    (c : C) : Kempe.count (M.restrict K) S c = Kempe.count M S c := by
  have eq := M.restrict_count K S same c
  rw [← Kempe.count_cast, ← Kempe.count_cast] at eq
  exact_mod_cast eq

theorem Classes.restrict_free_filter [Fintype C] (x : V)
    (same : ∀ y, L.Adj x y → K.Adj x y) :
    (univ.filter fun c => (M.restrict K).free c x) = univ.filter fun c => M.free c x :=
  filter_congr fun c _ => M.restrict_free K x same c

theorem Classes.restrict_two [Fintype C] (x : V) (same : ∀ y, L.Adj x y → K.Adj x y)
    (two : (univ.filter fun c => M.free c x).card = 2) :
    (univ.filter fun c => (M.restrict K).free c x).card = 2 := by
  rwa [M.restrict_free_filter K x same]

variable (A : Classes M.remainder E)

def Classes.trim : Classes (M.restrict K).remainder E where
  edge c x y := A.edge c x y ∧ K.Adj x y
  sub h := ⟨h.2, fun c k => (A.sub h.1).2 c k.1⟩
  symm h := ⟨A.symm h.1, h.2.symm⟩
  unique h k := A.unique h.1 k.1
  color h k := A.color h.1 k.1

theorem Classes.trim_cover (sub : K ≤ L) (full : A.covers) : (M.trim K A).covers := by
  intro x y h
  have adj : M.remainder.Adj x y := ⟨sub h.1, fun c e => h.2 c ⟨e, h.1⟩⟩
  obtain ⟨c, edge⟩ := full x y adj
  exact ⟨c, edge, h.1⟩

theorem Classes.trim_free (x : V) (same : ∀ y, L.Adj x y → K.Adj x y) (c : E) :
    (M.trim K A).free c x ↔ A.free c x :=
  ⟨fun free y h => free y ⟨h, same y (A.sub h).1⟩, fun free y h => free y h.1⟩

theorem Classes.trim_count (S : Finset V) (same : ∀ x ∈ S, ∀ y, L.Adj x y → K.Adj x y)
    (c : E) : (M.trim K A).count c S = A.count c S := by
  have eq : (S.filter fun x => ¬(M.trim K A).free c x) = S.filter fun x => ¬A.free c x :=
    filter_congr fun x hx => not_congr (M.trim_free K A x (same x hx) c)
  rw [Classes.count, Classes.count, eq]

theorem Classes.trim_used (S : Finset V) (same : ∀ x ∈ S, ∀ y, L.Adj x y → K.Adj x y)
    (c : E) : Kempe.count (M.trim K A) S c = Kempe.count A S c := by
  have eq := M.trim_count K A S same c
  rw [← Kempe.count_cast, ← Kempe.count_cast] at eq
  exact_mod_cast eq

theorem Classes.trim_free_filter [Fintype E] (x : V)
    (same : ∀ y, L.Adj x y → K.Adj x y) :
    (univ.filter fun c => (M.trim K A).free c x) = univ.filter fun c => A.free c x :=
  filter_congr fun c _ => M.trim_free K A x same c

theorem Classes.trim_two [Fintype E] (x : V) (same : ∀ y, L.Adj x y → K.Adj x y)
    (two : (univ.filter fun c => A.free c x).card = 2) :
    (univ.filter fun c => (M.trim K A).free c x).card = 2 := by
  rwa [M.trim_free_filter K A x same]

end TotalColoring.Oriented.System
