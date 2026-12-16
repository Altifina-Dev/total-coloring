import MultiIteration.Effect

/-! The estimates after the switches have the same form as at
entry with one more stage charged and the working degree reduced. -/

namespace MultiTotal.Iteration

open Finset Division Division.Frame Layers TotalColoring.Split
open scoped Classical
noncomputable section

open Transition Switch Restore
open TotalColoring.Restore (Copies)

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    [Fintype E] [Fintype J] {l i : ℕ} {θ z : ℝ}
    {V₀ E₀ : Type} {G₀ : Graph V₀ E₀} [Fintype V₀] [Fintype E₀]
    [DecidableRel G₀.underlying.Adj] {n m : ℕ} {α : ℕ → ℝ} {β γ ρ ξ : ℝ}
    [DecidableEq J] [Fintype I]

variable {Y : G₀.Extraction T.D n N m α ρ ξ β γ} {Z₀ : Y.later.Tests}
variable {k : ℕ} (x : Batch T A L Z H N j (2^l) k b)
variable {Q : V → Finset E} {K U : Finset E} {r : V → ℕ} [NeZero T.D]

set_option maxHeartbeats 800000 in
theorem update [Fintype C] (h : Setting T Y Z₀ L Z w H j a l b η θ z)
    (u : Working T L Z A O S g i j l N b η z)
    (d : Window T A g i j l N b η z) (v : Ready T L Z w A H g j N a)
    (kp : 0 < k) (kh : k ≤ 2*stageCount T.D)
    (trim : P.Good A (univ.biUnion x.F) g (2^l*k) T.n z)
    (c : Effect T L Z w A O S H g j l N k b z x Q K U r)
    (idx : V → Option (Fin p)) :
    let R := (A \ univ.biUnion x.sel.kept) \ univ.biUnion Q
    let B := active (Copies T.D) ((R \ K) ∪ U) (univ : Finset (JoinName T.D r))
    (enlarge T (artificial T.D r) idx).Track B (g-2^l) j
      (cellFee T.D (2^l) (i+1) b (drift T.μ N η (20*z))) (pointFee T.D (i+1)) := by
  have pay := h.sc.limits.pay k _ _ kh d.left
  obtain ⟨parts,points⟩ := h.sc.limits.restore (2^l) _ d.left
  have en := add_nonneg (point_nonneg T.D i)
    (show 0 ≤ localFee T.D by unfold localFee; positivity)
  have old := transition x.sel x.supply u.tr d.ground x.tracks trim kp d.post d.gd
    h.s.np h.v.size h.s.zp d.small h.s.bn (small h.s h.ground) d.cap v.stars
    (fun j _ => ⟨complete_part T A L Z H j true,complete_part T A L Z H j false⟩)
    v.cut pay h.lay u.stock h.shore.left h.shore.right (double h.s)
    (show 0 < 20*z from mul_pos (by norm_num) h.s.zp)
    c.chosen c.switched (tasks_group T A L Z H)
    (fun j => tasks_recv T A L Z (h.tests.high j))
    (fun j => complete_sub T A L Z H (h.tests.high j)) c.low en idx
  exact next_fees old parts points

end
end MultiTotal.Iteration
