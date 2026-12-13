import TotalColoring.HostGadget
import TotalColoring.HostJoin

/-!
# Embedding the replacement graphs in one host

The original vertices remain a single summand. All other summands
are tagged by the part. Each original vertex in a part and each new
vertex belongs to exactly one block.
-/

namespace TotalColoring.Host.Parts

open SimpleGraph Finset Extraction
open scoped Classical

noncomputable section

variable {I V : Type} (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev Vertex (L : ℝ) (d : ℕ) :=
  V ⊕ P.End G d ⊕ (Σ i, P.Blank G L d i) ⊕ (Σ i, P.Short G L d i)

variable {L : ℝ} {d : ℕ}

def put (i : I) : P.Block G L d i → P.Vertex G L d
  | .inl (.inl x) => .inl x.val
  | .inl (.inr (.inl p)) => .inr (.inl ⟨i, p⟩)
  | .inl (.inr (.inr b)) => .inr (.inr (.inl ⟨i, b⟩))
  | .inr z => .inr (.inr (.inr ⟨i, z⟩))

def embed (L : ℝ) (d : ℕ) (i : I) : P.Block G L d i ↪ P.Vertex G L d where
  toFun := P.put G i
  inj' := by
    rintro ((x | p | b) | z) ((y | q | c) | w) <;> simp [put]

theorem separate (L : ℝ) (d : ℕ) : Separate (P.embed G L d) := by
  intro i j u v eq
  change P.put G i u = P.put G j v at eq
  rcases u with (x | p | b) | z <;> rcases v with (y | q | c) | w <;> simp [put] at eq
  · exact P.unique x.property (eq.symm ▸ y.property)
  · exact eq.1
  · exact eq.1
  · exact eq.1

theorem outside {v : P.Vertex G L d} (h : ∀ i x, P.embed G L d i x ≠ v) :
    ∃ x, v = .inl x ∧ P.exterior x := by
  rcases v with x | ⟨i, p⟩ | ⟨i, b⟩ | ⟨i, z⟩
  · exact ⟨x, rfl, fun i hx => h i (.inl (.inl ⟨x, hx⟩)) rfl⟩
  · exact (h i (.inl (.inr (.inl p))) rfl).elim
  · exact (h i (.inl (.inr (.inr b))) rfl).elim
  · exact (h i (.inr z) rfl).elim

def virtuals (R : P.Rows G L d) : SimpleGraph (P.Vertex G L d) :=
  join (P.embed G L d) (fun i => virtual (R i))

theorem virtuals_adj (R : P.Rows G L d) {u v : P.Vertex G L d} (h : (P.virtuals G R).Adj u v) :
    (∃ i x z, u = P.embed G L d i (.inl x) ∧ v = P.embed G L d i (.inr z) ∧ z ∈ R i x) ∨
    (∃ i x z, v = P.embed G L d i (.inl x) ∧ u = P.embed G L d i (.inr z) ∧ z ∈ R i x) := by
  obtain ⟨i, x, y, rfl, rfl, adj⟩ := h
  rcases x with a | b <;> rcases y with c | e
  · exact False.elim adj
  · exact Or.inl ⟨i, a, e, rfl, rfl, adj⟩
  · exact Or.inr ⟨i, c, b, rfl, rfl, adj⟩
  · exact False.elim adj

end

end TotalColoring.Host.Parts
