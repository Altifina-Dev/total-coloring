import MultiTransition.Changed
import MultiTransition.Cell
import MultiRestore.Eligible
import MultiRestore.Residual
import MultiEntry.Origin

/-! The representative and high vertex estimates on the actual
selection and directed choices control all changes in a cell. -/

namespace MultiTotal.Transition

open Finset Division Division.Frame TotalColoring.Split
open scoped Classical
noncomputable section

open Restore Switch

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {k q g j N : ℕ} {b e z : ℝ} {A B : Finset E}
    [Fintype E] {F : Fin q → Finset E} {H : Finset (Finset V)} {W U : Finset (Finset E)}
    (sel : T.Selection F k N H W U)
    [DecidableEq J] {I : Type} {L Z : I → Finset V} {w : I → ℝ}
    {Q : V → Finset E} {r : V → ℕ} {S K X O : Finset E}
    {M : Finset (Restore.Request V E)} {δ η : ℝ}
    {V₀ E₀ : Type} {G₀ : Graph V₀ E₀} [Fintype V₀] [Fintype E₀]
    [DecidableRel G₀.underlying.Adj] {n m : ℕ} {α : ℕ → ℝ} {β γ ρ a θ : ℝ}
    {Y : G₀.Extraction T.D n N m α ρ a β γ} {Z₀ : Y.later.Tests}

theorem cell_change (h : T.Supply A F k)
    (lay : T.Layout Y Z₀ η θ) (gr : T.Ground j b η) (stock : Stock G O S L Z)
    (left : ∀ i, L i ⊆ T.pad) (right : ∀ i, Z i ⊆ T.pad)
    (sz : T.n = N*T.D) (es : 2*η ≤ 1) (dp : 0 < δ)
    (chosen : Chosen G (A \ univ.biUnion sel.kept) (A ∩ T.A) (P.X ∪ P.W) M
      (need G (P.X ∪ P.W) sel.kept) Q T.D N q T.μ δ)
    (s : let R := (A \ univ.biUnion sel.kept) \ univ.biUnion Q
         Switched G R O S (R ∩ (T.A ∩ T.virtual)) (P.X ∪ P.W) Q L Z w T.D q (g-q) δ K X r)
    (group : ∀ i, recv (A ∩ T.A) ((T.layer T.A T.D).B i) ∈ M)
    (high : ∀ i, recv (A ∩ T.A) (assigned P i) ∈ M)
    (test : ∀ i, assigned P i ∈ H) (i : J) :
    (∑ x ∈ univ.filter (fun x => P.cell x = some i),
      (((G.star (univ.biUnion Q ∪ K ∪ X) x).card:ℝ) + r x)) ≤ cellCost T.D N q T.μ δ η := by
  have off : ∀ x, x ∉ P.X ∪ P.W → need G (P.X ∪ P.W) sel.kept x = 0 :=
    fun x hx => by rw [need,ite_eq_right hx]
  have miss := need_sum sel h _ (test i) (assigned_sub P i)
  rw [sz] at miss
  refine le_trans (le_of_eq ?_) (cell_charge chosen s.low s.off off gr.eta es dp i
    (group i) (high i) (group_volume A lay i) (Entry.high_bound T lay gr.eta i) miss)
  refine sum_congr rfl fun x hx => ?_
  have out : x ∉ P.X := by
    intro hit
    have eq := (P.cells x).mpr hit
    rw [(mem_filter.mp hx).2] at eq
    contradiction
  rw [changed_off s gr stock left right x out]

end
end MultiTotal.Transition
