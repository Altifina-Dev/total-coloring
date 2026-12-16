import MultiRestore.Theorem
import MultiRestore.Install
import MultiComparison.Theorem

/-! Division, full selection and the directed erasures for one
nonfinal stage. The result retains the same selection and trim
for updating the comparison estimates. -/

namespace MultiTotal.Restore

open Finset Division Division.Frame Stage
open scoped Classical
noncomputable section

variable {V E J C U B : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    [Fintype U] (H : Graph U B)

variable {T H} {c : C} {I : Finset J} {X : Finset V}
    [Fintype B] [DecidableRel H.underlying.Adj]
    {d n N m : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ}
    [Fintype E] [Fintype J] {j : ℕ} {b η : ℝ}
    {Y : H.Extraction T.D n N m α r a β γ} {L : Y.later.Tests}


open TotalColoring.Round TotalColoring.Split

variable [Fintype C] [DecidableEq C] {θ z : ℝ} {u l : ℕ}
    {M : Finset (Finset V)} {W R : Finset (Finset E)}

variable [DecidableEq J] {A D : Finset E} {K : Finset (Request V E)} {α₀ : ℝ}

set_option maxHeartbeats 600000 in
theorem full_stage (h : T.Layout Y L η θ) (v : T.Values N j b η β)
    (s : Parameters T.μ N j T.g b η θ z β γ)
    (q : StageScale p (u+2) T.μ N j T.D l T.g b η θ z β)
    (degree : H.delta = T.D) (reg : ∀ x, H.deg x = T.D) (odd : H.OddCuts)
    (legal : T.Legal A) (entry : T.Track A d j b (tolerance T.D))
    (start : 10*z*T.D ≤ (d:ℝ)) (high : d ≤ T.D) (de : Even d)
    (base : T.Tests u N M W R) (big : 2 ≤ T.D)
    (sc : Scale T.D N (2^l) T.μ d u (20*z))
    (fam : Family G D (P.X ∪ P.W) K T.D N T.μ d u)
    (one : ∀ x ∈ P.X ∪ P.W, {x} ∈ M)
    (few : ∀ x ∈ P.X ∪ P.W, ((G.star (A \ D) x).card:ℝ) ≤ α₀)
    (small : ((2^l:ℕ):ℝ)+α₀ ≤ (d:ℝ)/4) :
    let k := stageDegree d (2^l)
    let M' := M ∪ tests G (P.X ∪ P.W) K T.D
    0 < k ∧ Even k ∧ (Real.log T.D)^5 ≤ k ∧ 6*z*stageCount T.D ≤ (k:ℝ) ∧
      k ≤ 2*stageCount T.D ∧ 2^l*k + 2*(2^l) ≤ d ∧ d < 2^l*k + 4*(2^l) ∧
      ∃ F : Fin (2^l) → Finset E, T.Supply A F k ∧
        (∀ i, T.Track (F i) k j b T.ε) ∧
        P.Good A (univ.biUnion F) d (2^l*k) T.n z ∧
        P.Good A (A \ univ.biUnion F) d (d-2^l*k) T.n z ∧
        ∃ sel : T.Selection F k N M' W R,
          let A' := A \ univ.biUnion sel.kept
          let m' := need G (P.X ∪ P.W) sel.kept
          ∃ Q, Chosen G A' D (P.X ∪ P.W) K m' Q T.D N (2^l) T.μ (20*z) ∧
            univ.biUnion Q ⊆ A' ∩ D ∧
            (∀ x, ((G.star (univ.biUnion Q) x).card:ℝ) ≤ 20*err T.D) ∧
            ∀ x ∈ P.X ∪ P.W, (G.star (A' \ univ.biUnion Q) x).card +
              (incoming G Q x \ Q x).card = d-2^l := by
  have installed := install big s.np v.size fam base
  obtain ⟨kp,ke,kl,ks,kh,dc,dl,F,supply,track,trim,spare,⟨sel⟩,_⟩ :=
    h.stage v s q degree reg odd legal entry start high de installed
  refine ⟨kp,ke,kl,ks,kh,dc,dl,F,supply,track,trim,spare,sel,?_⟩
  exact delete_after_stage sel supply sc v.size fam (fun x hx => mem_union_left _ (one x hx))
    subset_union_right (fun x hx => entry.regular x (mem_union.mp hx)) few (by omega) small

end
end MultiTotal.Restore
