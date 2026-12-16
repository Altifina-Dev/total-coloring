import MultiTransition.Repair
import MultiTransition.CellChange
import MultiTransition.Selection

/-! One update of every normalized count for the selected matchings,
the same directed erasures and the same virtual switches. -/

namespace MultiTotal.Transition

open Finset Division Division.Frame TotalColoring.Split
open scoped Classical
noncomputable section

open Restore Switch Layers
open TotalColoring.Restore (Copies)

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
    {b' e' u v : ℝ} [NeZero T.D]

set_option maxHeartbeats 800000 in
theorem transition (h : T.Supply A F k)
    (tr : T.Track A g j b e) (gr : T.Ground j b η)
    (tracks : ∀ i, T.Track (F i) k j b' e')
    (trim : P.Good A (univ.biUnion F) g (q*k) T.n z)
    (kp : 0 < k) (post : q < g) (gd : g ≤ T.D) (np : 0 < N) (sz : T.n = N*T.D)
    (zp : 0 < z) (small : j*b+e ≤ 1) (bn' : 0 ≤ b') (small' : j*b'+e' ≤ 1)
    (cap : ∀ x, (G.star A x).card ≤ g)
    (star : Stars P A W) (parts : ∀ i, (part P i false).Nonempty →
      part P i true ∈ H ∧ part P i false ∈ H)
    (test : ∀ I : Finset J, I.Nonempty → I.card ≤ j → Joined P I → boundary P A I ∈ U)
    (pay : Payment p j k N T.D q g z η u v)
    (lay : T.Layout Y Z₀ η θ) (stock : Stock G O S L Z)
    (left : ∀ i, L i ⊆ T.pad) (right : ∀ i, Z i ⊆ T.pad)
    (es : 2*η ≤ 1) (dp : 0 < δ)
    (chosen : Chosen G (A \ univ.biUnion sel.kept) (A ∩ T.A) (P.X ∪ P.W) M
      (need G (P.X ∪ P.W) sel.kept) Q T.D N q T.μ δ)
    (s : let R := (A \ univ.biUnion sel.kept) \ univ.biUnion Q
         Switched G R O S (R ∩ (T.A ∩ T.virtual)) (P.X ∪ P.W) Q L Z w T.D q (g-q) δ K X r)
    (group : ∀ i, recv (A ∩ T.A) ((T.layer T.A T.D).B i) ∈ M)
    (high : ∀ i, recv (A ∩ T.A) (assigned P i) ∈ M)
    (highTest : ∀ i, assigned P i ∈ H)
    (low : ∀ x, r x ≤ T.D) (en : 0 ≤ e+u)
    (idx : V → Option (Fin p)) :
    let R := (A \ univ.biUnion sel.kept) \ univ.biUnion Q
    let B' := active (Copies T.D) ((R \ K) ∪ X) (univ : Finset (JoinName T.D r))
    (enlarge T (artificial T.D r) idx).Track B' (g-q) j
      (b+v+(e+u)+cellCost T.D N q T.μ δ η/((g-q:ℕ):ℝ))
      (e+u+(22*err T.D+2)/((g-q:ℕ):ℝ)) := by
  have residual := selection sel h tr gr tracks trim kp post gd np sz zp small bn'
    small' cap star parts test pay
  have charge := cell_change sel h lay gr stock left right sz es dp chosen s group high highTest
  exact repaired residual s low en charge idx

end
end MultiTotal.Transition
