import TotalColoring.RelargeBoundary
import TotalColoring.Retain

/-! Section 11. Convert one retained pair into the input for the slot
construction. Either orientation gives the same signed discrepancy bound
in the paired case. Equal sides require only one boundary count. -/

namespace TotalColoring.Retained

open Finset SimpleGraph Host Overfull
open scoped Classical

variable {V I : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Parts I V} {U S T : Finset V} {A : Finset (Finset V)} {μ : ℝ}
    {d J : ℕ} {a : CoreAllowances} {L : ℝ} {α : ℕ → ℝ}

theorem large_input (R : Retained G S T) (reg : G.IsRegularOfDegree d)
    (h : RelargeScale a L α) (bound : RelargeBound a J d)
    (painted : F.Painted G d U A μ) (i : I)
    (ls : S = F.part i) (rt : T = F.part (F.opposite i))
    (t : LargeCoreType) (hi : t.j ≤ J)
    (first : (1 + 1 / (t.j:ℝ)) * d ≤ (S.card:ℝ))
    (second : (1 + 1 / (t.j:ℝ)) * d ≤ (T.card:ℝ))
    (left : (S.card:ℝ) ≤ (L+2)*d) (right : (T.card:ℝ) ≤ (L+2)*d)
    (degree : let _ := R.C.adj
              ∀ x, (1 - α t.j)*d ≤ (R.C.H.degree x : ℝ))
    (walks : let _ := R.C.adj
             ∀ x y, R.C.shape.admissible x y →
               (R.C.shape.size:ℝ)^(t.length - 1) / t.j ≤
                 ((R.C.H.finsetWalkLength t.length x y).card : ℝ)) :
    Nonempty (R.C.Large painted.paint a L J) := by
  let _ := R.C.adj
  have lo : 3 ≤ t.j := t.long.trans t.short
  have lorder : (R.X.card:ℝ) ≤ (L+2)*d := by rwa [R.left_card]
  have rorder : (R.Y.card:ℝ) ≤ (L+2)*d := by rwa [R.right_card]
  have lside := R.left.trans ls
  have rside := R.right.trans rt
  have lcount := h.boundary bound reg painted lo hi R.C R.X i lside lorder degree
  have leftPaid : ∀ c, (R.C.boundaryCount painted.paint R.X c : ℝ) +
      α t.j * (L+2) * d ≤ a.η t.j * d := by
    apply lcount
    intro x hx y adj
    rw [← rt, R.mem_right]
    rcases ((R.adj x y).mp adj).2 with e | e
    · exact e.2
    by_cases same : S = T
    · exact R.sides same ▸ e.2
    exact (disjoint_left.mp (R.apart same) hx e.1).elim
  by_cases same : S = T
  · refine ⟨.ordinary ⟨R.ordinary same, R.induced same, t, hi, α t.j, h.small _ lo,
      h.tiny _, h.save _ lo, ?_, ?_, degree, ?_, ?_⟩⟩
    · rw [R.order same]
      exact relarge_size lo first
    · rwa [R.order same]
    · intro _ x y
      have admissible := (R.admissible x y).mpr (by simp [R.left_univ same, R.right_univ same])
      simpa only [R.ordinary same, CoreShape.size, Fintype.card_fin] using walks x y admissible
    · intro c
      have nn : 0 ≤ α t.j * (L+2) * d := by
        rw [mul_assoc]
        exact mul_nonneg (h.positive _ lo).le ((Nat.cast_nonneg _).trans left)
      have cmp := (le_add_of_nonneg_right nn).trans (leftPaid c)
      rw [R.left_univ same] at cmp
      exact cmp
  have paired : F.opposite i ≠ i := fun eq => same (ls.trans (by rw [rt, eq]))
  refine ⟨.bipartite ⟨R.X, R.Y, R.paired same, R.cross, t, hi, α t.j, (h.positive _ lo).le,
    h.small _ lo, h.tiny _, h.thin _ lo, h.sparse _ lo, ?_, ?_, degree, walks,
    leftPaid, ?_, (painted.signed R.C R.X R.Y i lside rside paired).1⟩⟩
  · apply relarge_size lo
    rw [R.left_card, R.right_card, Nat.cast_min]
    exact le_min first second
  · rw [Nat.cast_max]
    exact max_le lorder rorder
  · apply h.boundary bound reg painted lo hi R.C R.Y (F.opposite i) rside rorder degree
    intro x hx y adj
    rw [F.inv, ← ls, R.mem_left]
    rcases ((R.adj x y).mp adj).2 with e | e
    · exact (disjoint_left.mp (R.apart same) e.1 hx).elim
    exact e.2

end TotalColoring.Retained
