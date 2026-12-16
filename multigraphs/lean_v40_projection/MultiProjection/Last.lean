import MultiProjection.Raw

/-! No degree repair is needed after the last selection. -/

namespace MultiTotal.Projection

open Finset Division Division.Frame Layers TotalColoring.Split Iteration
open scoped Classical
noncomputable section

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    {t s : ℕ} {δ : ℝ} {M : Fin t → Finset E} {D : Fin t → Finset (V × V)}
    [Fintype E] [Fintype J] [DecidableEq J] [Fintype I] {k : ℕ}
    (x : Batch T A L Z H N j t k b)

theorem last (gr : T.Ground j b η) (h : Regular P L Z H T.D N a)
    (shores : Shores T L Z w N) (dis : Disjoint A S) (dn : 0 ≤ δ) :
    Result T L Z w H A S N 1 b η δ x.sel.kept (pairs x.sel) := by
  refine ⟨first_pack x S,?_,?_,?_,?_,?_⟩
  · intro y
    rw [first_slots x dis]
    unfold err
    positivity
  · exact fun Y hy => (first_regular x h Y hy).trans (regular_last dn)
  · exact fun i => (first_side x h i).trans (side_last dn (shores.nonneg i))
  · intro i
    rw [Nat.cast_one,one_mul]
    exact first_total x i
  · intro i ne
    rw [Nat.cast_one,one_mul]
    exact first_gap x gr i ne

end
end MultiTotal.Projection
