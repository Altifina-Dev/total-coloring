import TotalColoring.SplitGrowth

/-! Any excess of edges over twice the number of vertices forces
a short nonempty even subset. In its absence the ball around one
vertex of a minimum-degree-three subgraph doubles in two steps. -/

namespace TotalColoring.Split

open Finset
open scoped Classical
noncomputable section

variable {E W : Type} [DecidableEq E] [DecidableEq W] {R : W → E → Prop}
    {A : Finset E} {S : Finset W} {m : ℕ}

omit [DecidableEq E] in
theorem Sparse.large (short : Sparse R A m)
    (ends : ∀ e ∈ A, ∃ x y, Ends R e x y)
    (inside : ∀ e ∈ A, ∀ x, R x e → x ∈ S)
    (low : ∀ x ∈ S, 3 ≤ deg R A x) (occ : S.Nonempty)
    (n : ℕ) (len : 4 * n ≤ m) : 2 ^ n ≤ S.card := by
  obtain ⟨r, hr⟩ := occ
  suffices ∃ U F, Layer R A S r (2*n) U F ∧ 2 ^ n ≤ U.card by
    obtain ⟨_, _, h, le⟩ := this
    exact le.trans (card_le_card h.inside)
  induction n with
  | zero => exact ⟨_, _, first_layer R A hr, by simp⟩
  | succ n ih =>
    obtain ⟨U, F, h, le⟩ := ih (by omega)
    obtain ⟨V, P, a, g⟩ := h.grow ends inside low short (by omega)
    obtain ⟨T, Q, b, j⟩ := a.grow ends inside low short (by omega)
    rw [Nat.mul_succ, pow_succ]
    exact ⟨T, Q, b, by omega⟩

omit [DecidableEq E] in
theorem Sparse.density (short : Sparse R A m)
    (ends : ∀ e ∈ A, ∃ x y, Ends R e x y)
    (inside : ∀ e ∈ A, ∀ x, R x e → x ∈ S)
    {n : ℕ} (len : 4 * n ≤ m) (small : S.card < 2 ^ n) : A.card ≤ 2 * S.card := by
  by_contra! big
  obtain ⟨U, usub, B, bsub, occ, rest, low⟩ := dense_core R A S ends inside big
  have sparse : Sparse R B m := fun C sub => short C (sub.trans bsub)
  exact small.not_ge ((sparse.large (fun e he => ends e (bsub he)) rest low occ n len).trans
    (card_le_card usub))

end
end TotalColoring.Split
