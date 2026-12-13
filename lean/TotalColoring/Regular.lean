import Conformability.Statements

/-!
## Reduction to regular graphs (Section 2.1)

Double the graph and join the two copies of each vertex of degree less than
`d`. Each round raises the lower degree bound by one until it reaches `d`.
The original graph occurs in one layer at every step, so the final coloring
restricts to it with the same palette.
-/

namespace TotalColoring

open SimpleGraph Conformability

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Add one matching between two disjoint copies of the graph. -/
private def doubleGraph (d : ℕ) : SimpleGraph (V × Bool) where
  Adj x y := (G.Adj x.1 y.1 ∧ x.2 = y.2) ∨
    (y.1 = x.1 ∧ x.2 ≠ y.2 ∧ G.degree x.1 < d)
  symm := by
    constructor
    rintro x y (⟨h, e⟩ | ⟨e, h, hlt⟩)
    · exact Or.inl ⟨h.symm, e.symm⟩
    · exact Or.inr ⟨e.symm, h.symm, e.symm ▸ hlt⟩
  loopless := ⟨by intro x; simp⟩

private def layer (b : Bool) : V ↪ V × Bool :=
  ⟨fun v => (v, b), fun _ _ h => congrArg Prod.fst h⟩

private theorem degree_doubleGraph (d : ℕ) [DecidableRel (doubleGraph G d).Adj]
    (v : V) (b : Bool) :
    (doubleGraph G d).degree (v, b) = if G.degree v < d then G.degree v + 1 else G.degree v := by
  classical
  let S := (G.neighborFinset v).map (layer b)
  have layer_apply (a : Bool) (x : V) : layer a x = (x, a) := rfl
  have neighbors : (doubleGraph G d).neighborFinset (v, b) =
      if G.degree v < d then insert (v, !b) S else S := by
    ext ⟨w, c⟩
    rw [mem_neighborFinset]
    by_cases h : G.degree v < d <;> cases b <;> cases c <;>
      simp [doubleGraph, h, S, layer_apply]
  have twin : (v, !b) ∉ S := by cases b <;> simp [S, layer_apply]
  have size : S.card = G.degree v := by simp [S]
  rw [← card_neighborFinset_eq_degree, neighbors]
  split <;> simp [Finset.card_insert_of_notMem twin, size]

/-- After `n` rounds, all degrees lie in the interval from `n` to `d`. -/
private theorem exists_host_with_degree_bounds {d : ℕ} (h : ∀ v, G.degree v ≤ d)
    (n : ℕ) (hn : n ≤ d) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      (∀ w, n ≤ H.degree w ∧ H.degree w ≤ d) ∧ Occurs G H := by
  classical
  induction n with
  | zero =>
    exact ⟨V, inferInstance, G, inferInstance, fun v => ⟨Nat.zero_le _, h v⟩,
      Function.Embedding.refl V, fun {_ _} a => a⟩
  | succ n ih =>
    obtain ⟨W, _, H, _, bounds, f, hf⟩ := ih (by omega)
    refine ⟨W × Bool, inferInstance, doubleGraph H d, inferInstance, ?_,
      f.trans (layer false), fun {_ _} a => Or.inl ⟨hf a, rfl⟩⟩
    rintro ⟨w, b⟩
    rw [degree_doubleGraph]
    have := bounds w
    split <;> omega

/-- Every finite graph of maximum degree at most `d` occurs in a finite
`d`-regular graph. The vertex type may be empty. -/
theorem exists_regular_host {d : ℕ} (h : ∀ v, G.degree v ≤ d) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      H.IsRegularOfDegree d ∧ Occurs G H := by
  obtain ⟨W, _, H, _, bounds, copy⟩ := exists_host_with_degree_bounds G h d le_rfl
  exact ⟨W, inferInstance, H, inferInstance, fun w => le_antisymm (bounds w).2 (bounds w).1, copy⟩

/-- A fixed palette size that works for all finite `d`-regular graphs also
works for every finite graph with degrees bounded by `d`. -/
theorem totalColoring_of_regular {d k : ℕ}
    (regular : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.IsRegularOfDegree d → Nonempty (Conformability.TotalColoring H k))
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ v, G.degree v ≤ d) : Nonempty (Conformability.TotalColoring G k) := by
  obtain ⟨W, _, H, _, hH, copy⟩ := exists_regular_host G h
  obtain ⟨C⟩ := regular W H hH
  exact C.of_occurs copy

end TotalColoring
