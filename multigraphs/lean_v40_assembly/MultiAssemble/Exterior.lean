import MultiAssemble.ExteriorColors
import MultiType.Regions

/-!
# The family of retained cores for the extracted host

Index each later core just once. Its two sides give the same retained
edge set, including when both indices coincide. The first-family cores
retain all edges internal to their own vertex sets.
-/

namespace MultiTotal.Graph.Extraction

open Finset Selection
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J q : ℕ} {α : ℕ → ℝ} {β γ z a : ℝ} (X : G.Extraction D n N J α z a β γ)
    (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first

omit [Fintype V] [DecidableRel G.underlying.Adj] in
private theorem outside_kept {I : Type} (H : TotalColoring.Host.Parts I V) (d : E) :
    d ∉ G.keptEdges H ↔ ∃ i, d ∈ G.retainedPart H i := by
  simp [Graph.keptEdges]

private def retained_family (p : V → Finset (Fin q)) :
    ↥X.A ⊕ ↥X.later.cores → RetainedCore G q :=
  Sum.elim (fun S => G.first_retain S.val fun x => p x.val) (fun s => X.later.core (T) s p)

private theorem family_disjoint (p : V → Finset (Fin q)) :
    ∀ i j x, x ∈ (X.retained_family c p i).vertices →
      x ∈ (X.retained_family c p j).vertices → i = j := by
  have away (S : ↥X.A) (s : X.later.cores) :
      Disjoint S.val (X.later.L (T) s ∪ X.later.R (T) s) :=
    disjoint_union_right.mpr ⟨X.later.host_away (T) _ S.property (X.later.left s),
      X.later.host_away (T) _ S.property (X.later.pair (X.later.left s))⟩
  rintro (S | s) (U | t) x hx hy
  · have eq := (P).unique (i := .inl S) (j := .inl U) (x := x) hx hy
    exact congrArg Sum.inl (Sum.inl.inj eq)
  · exact (disjoint_left.mp (away S t) hx hy).elim
  · exact (disjoint_left.mp (away U s) hy hx).elim
  · apply congrArg Sum.inr
    exact by_contra fun ne =>
      disjoint_left.mp (X.later.core_disjoint (T) X.bound X.positive ne) hx hy

private theorem family_partition (p : V → Finset (Fin q)) (d : E) :
    d ∉ G.keptEdges (P) ↔ ∃ k, d ∈ (X.retained_family c p k).edges := by
  have first (S : ↥X.A) :
      G.retainedPart (P) (.inl S) = (X.retained_family c p (.inl S)).edges :=
    G.retained_ordinary (P) (.inl S) rfl
  have later (s : X.later.cores) (i : X.later.idx)
      (side : i = X.later.left s ∨ i = X.later.pair (X.later.left s)) :
      G.retainedPart (P) (.inr i) = (X.retained_family c p (.inr s)).edges := by
    have left : G.retainedPart (P) (.inr (X.later.left s)) =
        (X.retained_family c p (.inr s)).edges :=
      (Z).hostParts_later X.bound X.positive X.first (X.later.host_away (T)) (X.later.left s)
    rcases side with rfl | rfl
    · exact left
    · exact (G.retained_opposite (P) (.inr (X.later.left s))).trans left
  rw [outside_kept]
  constructor
  · rintro ⟨(S | i),hd⟩
    · exact ⟨.inl S,(first S).le hd⟩
    · exact ⟨.inr i.val.1,(later _ i (X.index_sides i)).le hd⟩
  · rintro ⟨(S | s),hd⟩
    · exact ⟨.inl S,(first S).ge hd⟩
    · exact ⟨.inr (X.later.left s),(later s _ (.inl rfl)).ge hd⟩

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Supply the exterior colors and the two families of local readiness
proofs to the simultaneous completion theorem. -/
theorem assemble (A : (G.spanning (G.keptEdges (P))).Painting C) (v u : V → C)
    (e : C ≃ Fin (D+2)) (proper : ∀ x y, G.underlying.Adj x y → v x ≠ v y)
    (free : ∀ x, ¬A.hit (v x) x)
    (first : ∀ S ∈ X.A, ∃ r : CoreScale,
      (G.first_retain S (fun x => Assemble.palette A v u e x.val)).Ready theorem_2_4 r)
    (later : ∀ s : X.later.cores, ∃ r : CoreScale,
      (X.later.core (T) s (Assemble.palette A v u e)).Ready theorem_2_4 r) :
    ∃ B : CoreAssembly G (D+2), B.Ready theorem_2_4 := by
  let p := Assemble.palette A v u e
  refine Assemble.of_painting A v u e proper free (X.retained_family c p)
    (X.family_disjoint c p) (X.family_partition c p) ?_ ?_
  · rintro (S | s) x <;> rfl
  · rintro (S | s)
    · exact first S.val S.property
    · exact later s

end
end MultiTotal.Graph.Extraction
