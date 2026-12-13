import TotalColoring.SplitSelect
import TotalColoring.SplitSupport

/-! Simultaneous control of the signed contribution of the short
even sets. The degree k controls the sum of the squared coefficients. -/

namespace TotalColoring.Split

open Finset
open scoped Classical
noncomputable section

variable {V W : Type} [DecidableEq V] [Fintype V] {R : W → (V × V) → Prop}
    {A : Finset (V × V)} {m d k N : ℕ} {s : ℝ} (D : Pieces R A m)
    (G : SimpleGraph V) [DecidableRel G.Adj]

theorem Pieces.control (h : Orients G A) (deg : ∀ x, G.degree x ≤ k) (le : k ≤ d)
    (hd : 4 ≤ d) (one : 1 ≤ s) (scale : s ^ 4 = k) (pos : 0 < m) (tiny : m ≤ d)
    (rate : 10 * Real.log d + 2 ≤ s ^ 2 / (2 * m)) :
    ∃ f : Finset (V × V) → Bool, ∀ S ∈ connectedTests G N,
      |score D.blocks D.a f (within S)| ≤ s ^ 3 * S.card := by
  let a (S : Finset V) (b : Finset (V × V)) := D.a b (within S)
  have size (S) : (D.uses S).card ≤ d * S.card :=
    (D.uses_bound S).trans ((internal_cap G A h deg S).trans (Nat.mul_le_mul_right _ le))
  have small (S b) (hb : b ∈ D.uses S) : |a S b| ≤ m := by
    have old := (mem_filter.mp hb).1
    refine le_trans (D.bound _ old (within S)) ?_
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans (D.small _ old).2.2)
  have sum (S) : ∑ b ∈ D.uses S, |a S b| ≤ s ^ 4 * S.card := by
    rw [scale]
    refine le_trans (sum_le_sum fun b hb => D.bound b (mem_filter.mp hb).1 (within S))
      ((D.weight S).trans ?_)
    exact_mod_cast internal_cap G A h deg S
  obtain ⟨f, good⟩ := select (N := N) G (fun x => (deg x).trans le) hd rate one
    (by positivity) D.uses a D.scope (D.scope_bound tiny) D.read size small sum
  exact ⟨f, fun S hs => by rw [D.score_eq]; exact good S hs⟩

end
end TotalColoring.Split
