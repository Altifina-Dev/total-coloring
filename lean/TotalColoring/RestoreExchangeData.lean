import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Simultaneous exchanges. Replace each edge uv by xv and uy.
The guard against loops makes the graph defined for arbitrary data. -/

namespace TotalColoring.Restore

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V I : Type}

def link (u v : I → V) (a b : V) :=
  ∃ i, (u i = a ∧ v i = b) ∨ (u i = b ∧ v i = a)

theorem link.symm {u v : I → V} {a b : V} (h : link u v a b) : link u v b a := by
  obtain ⟨i, e⟩ := h
  exact ⟨i, e.symm⟩

theorem link.ne {u v : I → V} {a b : V} (h : link u v a b) (sep : ∀ i, u i ≠ v i) :
    a ≠ b := by
  rintro rfl
  obtain ⟨i, e | e⟩ := h <;> exact sep i (e.1.trans e.2.symm)

variable (G : SimpleGraph V) (x y u v : I → V)

def swapGraph : SimpleGraph V where
  Adj a b := a ≠ b ∧ ((G.Adj a b ∧ ¬ link u v a b) ∨ link x v a b ∨ link u y a b)
  symm.symm _ _ h := by
    refine ⟨Ne.symm h.1, ?_⟩
    rcases h.2 with ⟨e, keep⟩ | e | e
    · exact .inl ⟨e.symm, fun h => keep h.symm⟩
    · exact .inr (.inl e.symm)
    · exact .inr (.inr e.symm)
  loopless.irrefl _ h := h.1 rfl

instance swapDecidable : DecidableRel (swapGraph G x y u v).Adj :=
  fun _ _ => Classical.propDecidable _

theorem swap_adj (a b : V) :
    (swapGraph G x y u v).Adj a b ↔
      a ≠ b ∧ ((G.Adj a b ∧ ¬ link u v a b) ∨ link x v a b ∨ link u y a b) := Iff.rfl

end
end TotalColoring.Restore
