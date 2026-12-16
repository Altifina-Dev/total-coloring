import MultiIteration.Ready
import MultiComparison.Theorem

/-! A final stage can use any positive or zero number of the
temporary factors. The matching selection is carried out on those
factors together, preserving the simultaneous bounds. -/

namespace MultiTotal.Iteration

open Finset Division Division.Frame Layers TotalColoring.Split
open scoped Classical
noncomputable section

open Transition

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    [Fintype E] [Fintype J] {l i : ℕ} {θ z : ℝ}
    {V₀ E₀ : Type} {G₀ : Graph V₀ E₀} [Fintype V₀] [Fintype E₀]
    [DecidableRel G₀.underlying.Adj] {n m : ℕ} {α : ℕ → ℝ} {β γ ρ ξ : ℝ}
    [DecidableEq J] [Fintype I]

variable {Y : G₀.Extraction T.D n N m α ρ ξ β γ} {Z₀ : Y.later.Tests}

structure Batch (T : Frame P C) (A : Finset E) (L Z : I → Finset V)
    (H : Finset (Finset V)) (N j q k : ℕ) (b : ℝ) where
  F : Fin q → Finset E
  supply : T.Supply A F k
  tracks : ∀ i, T.Track (F i) k j b T.ε
  sel : T.Selection F k N (completeTests T A L Z H) (localTests P A) (cutTests P A j)

variable [Fintype C] [DecidableEq C]

set_option maxHeartbeats 600000 in
theorem batches (h : Setting T Y Z₀ L Z w H j a l b η θ z)
    (u : Working T L Z A O S g i j l N b η z)
    (r : Window T A g i j l N b η z) (v : Ready T L Z w A H g j N a) :
    let k := stageDegree g (2^l)
    0 < k ∧ k ≤ 2*stageCount T.D ∧
      (∃ x : Batch T A L Z H N j (2^l) k b,
        P.Good A (univ.biUnion x.F) g (2^l*k) T.n z) ∧
      ∀ t ≤ 2^l, Nonempty (Batch T A L Z H N j t k b) := by
  intro k
  obtain ⟨kp,_,_,_,kh,_,_,F,sup,tr,trim,_,⟨sel⟩,last⟩ :=
    h.lay.stage h.v h.s h.sc.stage h.deg h.reg h.odd (u.ok.mono subset_union_left)
      r.entry u.low r.gd u.even v.tests
  refine ⟨kp,kh,⟨⟨F,sup,tr,sel⟩,trim⟩,?_⟩
  intro t ht
  obtain ⟨f,⟨y⟩⟩ := last t ht
  exact ⟨⟨F ∘ f,sup.take f,fun c => tr (f c),y⟩⟩

theorem final_batch (h : Setting T Y Z₀ L Z w H j a l b η θ z)
    (u : Working T L Z A O S g i j l N b η z) {t : ℕ} (ht : t ≤ 2^l) :
    Nonempty (Batch T A L Z H N j t (stageDegree g (2^l)) b) := by
  have r := window h u
  exact (batches h u r (ready h u r)).2.2.2 t ht

end
end MultiTotal.Iteration
