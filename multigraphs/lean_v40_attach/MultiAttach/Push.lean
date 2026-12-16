import MultiTotal.Counts

/-! Move the vertices by a map that identifies no adjacent pair.
The edge names stay fixed, even when parallel edges are created. -/

namespace MultiTotal.Attach

open Finset
open scoped Classical
noncomputable section

variable {V W E : Type} (G : Graph V E) (π : V → W)
    (ok : ∀ e, π (G.a e) ≠ π (G.b e))

def push : Graph W E where
  a := π ∘ G.a
  b := π ∘ G.b
  ne := ok

theorem push_inc {x : V} {e : E} (h : G.Inc x e) : (push G π ok).Inc (π x) e := by
  rcases h with h | h
  · exact Or.inl (congrArg π h)
  · exact Or.inr (congrArg π h)

theorem push_star_subset (L : Finset E) (x : V) :
    G.star L x ⊆ (push G π ok).star L (π x) := by
  intro e he
  obtain ⟨hl,inc⟩ := G.mem_star.mp he
  exact (push G π ok).mem_star.mpr ⟨hl,push_inc G π ok inc⟩

theorem push_star [Fintype V] (L : Finset E) (y : W) :
    ((push G π ok).star L y).card =
      ∑ x ∈ univ.filter (fun x => π x = y), (G.star L x).card := by
  have eq := (push G π ok).sum_inc L {y}
  rw [sum_singleton] at eq
  rw [eq,G.sum_inc]
  simp [push]

variable [Fintype E]

theorem pull {p : ℕ} {c : E → Fin p}
    (hc : ∀ y, Set.InjOn c ((push G π ok).star univ y)) :
    ∀ x, Set.InjOn c (G.star univ x) :=
  fun x _ he _ hf eq => hc (π x) (push_star_subset G π ok univ x he)
    (push_star_subset G π ok univ x hf) eq

variable [Fintype V]

theorem push_deg (y : W) :
    (push G π ok).deg y = ∑ x ∈ univ.filter (fun x => π x = y), G.deg x :=
  push_star G π ok univ y

theorem push_boundary (S : Finset W) :
    (push G π ok).boundary S = G.boundary (univ.filter fun x => π x ∈ S) := by
  ext e
  simp only [Graph.boundary,mem_filter,mem_univ,true_and]
  rfl

theorem push_inside (S : Finset W) :
    (push G π ok).inside S = G.inside (univ.filter fun x => π x ∈ S) := by
  ext e
  simp only [Graph.inside,mem_filter,mem_univ,true_and]
  rfl

theorem push_boundary_star (S : Finset W) (y : W) :
    ((push G π ok).star ((push G π ok).boundary S) y).card =
      ∑ x ∈ univ.filter (fun x => π x = y),
        (G.star (G.boundary (univ.filter fun v => π v ∈ S)) x).card := by
  rw [push_boundary,push_star]

end
end MultiTotal.Attach
