import MultiIteration.Setting
import MultiTransition.FullStock

/-! The numerical conditions at entry to a full stage use only the
spent degree and the prescribed minimum remaining degree. -/

namespace MultiTotal.Iteration

open Finset Division Division.Frame Layers TotalColoring.Split
open scoped Classical
noncomputable section

open Transition

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    [Fintype E] {l i : ℕ} {θ z : ℝ}
    {V₀ E₀ : Type} {G₀ : Graph V₀ E₀} [Fintype V₀] [Fintype E₀]
    [DecidableRel G₀.underlying.Adj] {n m : ℕ} {α : ℕ → ℝ} {β γ ρ ξ : ℝ}
variable {Y : G₀.Extraction T.D n N m α ρ ξ β γ} {Z₀ : Y.later.Tests}

structure Window (T : Frame P C) (A : Finset E) (g i j l N : ℕ) (b η z : ℝ) : Prop where
  gp : 0 < g
  gd : g ≤ T.D
  start : 20*z*T.D/2 ≤ (g:ℝ)
  post : 2^l < g
  left : 20*z*T.D/3 ≤ ((g-2^l:ℕ):ℝ)
  budget : ((2^l:ℕ):ℝ)+earlierCost T.D i ≤ (g:ℝ)/4
  tiny : 20*err T.D ≤ (g:ℝ)/20
  past : earlierCost T.D i ≤ T.D
  en : pointFee T.D i ≤ T.ε
  ground : T.Ground j (cellFee T.D (2^l) i b (drift T.μ N η (20*z))) η
  small : j*cellFee T.D (2^l) i b (drift T.μ N η (20*z)) + pointFee T.D i ≤ 1
  cap : ∀ x, (G.star A x).card ≤ g
  entry : T.Track A g j b (tolerance T.D)

theorem window [Fintype C] (h : Setting T Y Z₀ L Z w H j a l b η θ z)
    (u : Working T L Z A O S g i j l N b η z) :
    Window T A g i j l N b η z := by
  have gr := h.ground
  have zp := h.s.zp
  have dp := gr.dp
  have en := gr.eta
  have start : 20*z*T.D/2 ≤ (g:ℝ) := by linarith only [u.low]
  have spent := u.spent
  have gd : g ≤ T.D := by omega
  have count : i ≤ 2*stageCount T.D+1 := by
    have cap : 2^l*i < 2^l*(2*stageCount T.D) :=
      lt_of_le_of_lt (show 2^l*i ≤ T.D by omega) (by rw [← mul_assoc,mul_comm (2^l)]; exact h.sc.stage.width.upper)
    exact (Nat.lt_of_mul_lt_mul_left cap).le.trans (by omega)
  obtain ⟨bf,ef⟩ := h.sc.limits.fit (2^l) i (by omega) count
  obtain ⟨bd,tiny,left⟩ := h.sc.limits.past _ g i h.sc.stage.width.lower start count
  have post : 2^l < g := by
    have t : 0 < g-2^l := Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) left)
    omega
  have gp : 0 < g := lt_of_le_of_lt (Nat.zero_le _) post
  have past : earlierCost T.D i ≤ T.D := by
    linarith only [bd,Nat.cast_le (α := ℝ) |>.mpr gd,Nat.cast_nonneg (α := ℝ) (2^l),
      Nat.cast_nonneg (α := ℝ) g]
  have tol := ef.trans (show tolerance T.D ≤ T.ε by linarith only [h.v.scale,gr.en])
  have ground := lower gr (cell_nonneg _ _ _ h.s.bn (by unfold drift; positivity)) bf
  have ok := (add_le_add (mul_le_mul_of_nonneg_left bf (Nat.cast_nonneg (α := ℝ) j)) tol).trans
    (small h.s gr)
  exact ⟨gp,gd,start,post,left,bd,tiny,past,tol,ground,ok,current_bound u.tr ground tol gp,
    u.tr.weaken bf ef⟩

end
end MultiTotal.Iteration
