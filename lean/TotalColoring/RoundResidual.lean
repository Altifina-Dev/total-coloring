import TotalColoring.RoundPick
import TotalColoring.RoundRemainder
import TotalColoring.RoundDensity

/-! The stage returns to the original graph before subtracting the
selected edges. In particular the discarded edges from the temporary
trim are available in the remainder. -/

namespace TotalColoring.Round

open Finset Split
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
  {d N j t r : ℕ} {g L : ℝ} {J : Fin r → SimpleGraph V}

def selected (J : Fin r → SimpleGraph V) : SimpleGraph V where
  Adj x y := ∃ i, (J i).Adj x y
  symm.symm _ _ h := h.imp fun _ he => he.symm
  loopless.irrefl _ h := by obtain ⟨_, e⟩ := h; exact e.ne rfl

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Picked.subgraph (h : Picked G T d N j t r L J) : selected J ≤ G := by
  rintro x y ⟨i, e⟩
  exact (h.1 i).1 e

theorem Picked.remaining (h : Picked G T d N j t r L J) (reg : G.IsRegularOfDegree t) (x : V) :
    ((G \ selected J).degree x : ℝ) + r = t + ∑ i, losses (J i) {x} := by
  have eq := degree_sub G (selected J) h.subgraph x
  rw [reg x, degree_union (selected J) J (fun _ _ => Iff.rfl) h.2.1] at eq
  have eq' := congrArg (Nat.cast (R := ℝ)) eq
  rw [Nat.cast_add, Nat.cast_sum] at eq'
  have matchEq := matched_degree J (fun i => (h.1 i).2) x
  rw [Fintype.card_fin] at matchEq
  linarith only [eq', matchEq]

theorem Picked.full (h : Picked G T d N j t r L J) (all : r = 2 ^ j)
    (reg : G.IsRegularOfDegree t) (np : 0 < N)
    (gn : 0 ≤ g) (gl : g ≤ 1) (gap : Gap G t N g) :
    ∃ k : ℕ, 0 < k ∧ r * k ≤ t ∧ t < r * (k + 2) ∧
      ∀ S : Finset V, S.card ≤ N →
        2 * edges (G \ selected J) S ≤
          ((1 - g) * ((t : ℝ) - r) + 2 * r / (k : ℝ) + r / (N : ℝ) +
            14 * Real.sqrt L * eighth d) * S.card := by
  obtain ⟨k, H, dh, pos, lo, hi, sub, rh, control⟩ := h.2.2.2
  rw [← all] at lo hi rh
  refine ⟨k, pos, lo, hi, ?_⟩
  intro S hs
  have trim := trim_loss G H sub reg rh hi.le S
  have take := control all S hs
  rw [← edges_union (selected J) J (fun _ _ => Iff.rfl) h.2.1 S] at take
  have num := density pos np lo gn gl (Nat.cast_nonneg _) (gap S hs) trim take
  have e := edges_sub G (selected J) h.subgraph S
  rw [eq_sub_of_add_eq e]
  convert num using 1
  ring

end
end TotalColoring.Round
