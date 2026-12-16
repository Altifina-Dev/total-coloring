import MultiMain.GeometryExtraction

/-! The two shores of a small core have the same test. For each
shore, the complement of the retained incidences gives the exact
load on the boundary names kept by the host. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host Selection
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E]

structure SmallBounds (G : Graph V E) (P : Parts I V) (small : I → Prop)
    (d : ℕ) (θ η : ℝ) : Prop where
  paired : ∀ i, small i → small (P.opposite i)
  order : ∀ i, small i → (P.part i).card ≤ d
  cap : ∀ i, small i → ∀ x ∈ P.part i, ((G.star (G.keptEdges P) x).card:ℝ) ≤ 2*θ*d
  mass : ∀ i, small i →
    (∑ x ∈ P.part i, ((G.star (G.keptEdges P) x).card:ℝ)) ≤ η*d^2
  exterior : ∀ i, small i → ∀ x, P.exterior x → G.edgeTo (P.part i) x ≤ (1-θ)*d

namespace Extraction

variable [Fintype V] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a θ : ℝ} (X : G.Extraction D n N J α r a β γ)
    (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first

theorem small_bounds (concl : X.Conclusions c θ) (reg : ∀ x, G.deg x = D) :
    G.SmallBounds (P) (X.smallPart c) D c.θ (3*Selection.rate N n) := by
  have kept (i : X.later.idx) (x : V) (hx : x ∈ (P).part (.inr i)) :
      ((G.star (G.keptEdges (P)) x).card:ℝ) =
        (D:ℝ) - (G.star ((Z).retained G D i) x).card := by
    rw [G.kept_missing (P) reg hx,
      (Z).hostParts_later X.bound X.positive X.first (X.later.host_away (T)) i]
  have low (i : X.later.idx) (hi : X.smallPart c (.inr i)) :=
    (concl.2.1 i).2.2.2.1 hi.1 hi.2
  constructor
  · rintro (s | i) hi
    · exact False.elim hi
    · change (T).test (X.later.pair i).val.1 ∧ ¬ (T).tight (X.later.pair i).val.1
      rw [X.later.pair_core]
      exact hi
  · rintro (s | i) hi
    · exact False.elim hi
    · have rho : 0 ≤ c.ρ :=
        (show 0 ≤ 4*Selection.rate N n by unfold Selection.rate; positivity).trans
          (c.scale.trans c.spread)
      apply Nat.cast_le (α := ℝ) |>.mp
      change (((Z).enlarged G D i).card:ℝ) ≤ D
      linarith only [(low i hi).2.1,mul_nonneg rho (Nat.cast_nonneg (α := ℝ) D)]
  · rintro (s | i) hi x hx
    · exact False.elim hi
    · rw [kept i x hx]
      linarith only [(low i hi).2.2.2 x hx]
  · rintro (s | i) hi
    · exact False.elim hi
    · rw [sum_congr rfl (kept i)]
      exact (concl.2.1 i).2.1
  · rintro (s | i) hi x hx
    · exact False.elim hi
    · exact (low i hi).2.2.1 x (((Z).hostParts_exterior X.bound X.positive X.first
        (X.later.host_away (T)) (X.later.host_exterior (T)) x).mp hx)

end Extraction
end
end MultiTotal.Graph
