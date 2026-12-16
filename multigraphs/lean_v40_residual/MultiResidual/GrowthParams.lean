import MultiEarly.Scale

/-! Degree-independent conditions for the two selections and the
restored host. The menu threshold is chosen before the entry bound. -/

namespace MultiTotal.Residual

open Filter Shortcut TotalColoring.Selection TotalColoring.Flow TotalColoring.Oriented.System

noncomputable def entryCap {w q ν : ℝ} (base : TailBase w q ν) : ℝ :=
  (Holder.prices base).choose

theorem entryCap_pos {w q ν : ℝ} (base : TailBase w q ν) : 0 < entryCap base :=
  (Holder.prices base).choose_spec.1

structure CostBounds (N μ j : ℕ)
    (θ ξ η z₀ b n k β α ε κ δ τ τ₁ w q z ν L A H : ℝ) : Prop where
  mp : 0 < μ
  np : 1 ≤ N
  zp : 0 < z₀
  ztop : 20*z₀ ≤ 1/2
  palette : 20*z₀ ≤ Graph.gain w/4
  bp : 0 < b
  en : 0 ≤ η
  grouped : 2*θ ≤ 0.004*z₀
  paired : ξ ≤ 0.0005
  rep : 2*b ≤ 1/(10*(μ:ℝ))
  gain : 4*η/(20*z₀) < 5*b
  mass : 2*η < b
  area : 0 < n
  kp : 0 ≤ k
  beta : 0 < β
  alpha : 0 < α
  param : 1000*(μ:ℝ)*β = k*α
  tiny : 82*(μ:ℝ)*β ≤ k/4
  first : n+67*(μ:ℝ)*β ≤ N
  second : n+67*(μ:ℝ)*β ≤ 8*n
  fourth : 2*b*(n/(1/(10*(μ:ℝ)))) ≤ k/4
  few : n/(1/(10*(μ:ℝ))) ≤ j
  big : 1000*μ*(1+L)/(20*z₀)^2 ≤ N
  cap : κ*(1/(10*(μ:ℝ))) ≤ 1
  small : 4*b ≤ 8*(1/(10*(μ:ℝ)))*z
  ep : 0 < ε
  eb : 4*b ≤ ε
  bound : 4*(4*b/ε) < κ*(1/(10*(μ:ℝ)))
  spare : (μ:ℝ)*(2*b) ≤ ε*(4*z₀)/2
  lp : 0 < L
  ap : 0 < A
  enough : 4/A ≤ n
  budget : A + 2*(100/(20*z₀/μ))^2*k + 200*(n/(1/(10*(μ:ℝ))))*ε/(20*z₀/μ) ≤ 1/L
  dp : 0 < δ
  stop : 0 < z
  top : z ≤ 1
  hp : 0 < H
  tail : Real.exp (-(H*z)) ≤ τ/4
  base : 10*(H+1)*A ≤ τ₁
  stopCost : 10*(H+1)*k*(100*(μ:ℝ)/(20*z₀)) ≤ τ
  target : Walk.Targets τ (2048*10^8/L) κ ν q (100*w)
  menu : TailBase w q ν
  entry : τ₁ ≤ entryCap menu
  row : τ + 5*τ₁ ≤ 1/2
  room : 2*τ+(selectionError (Holder.duration w) ((w^2)^2) (Graph.gain w)+1)*τ₁ ≤ (w^2)^2/6
  price : lambdaBeta ((w^2)^2) (Graph.gain w)*z ≤ δ/μ/20
  light : (lambdaBeta ((w^2)^2) (Graph.gain w))^2*(3*z) ≤ (w^2)^2/400

variable {N μ j : ℕ} {θ ξ η z₀ b n k β α ε κ δ τ τ₁ w q z ν L A H : ℝ}
    (s : CostBounds N μ j θ ξ η z₀ b n k β α ε κ δ τ τ₁ w q z ν L A H)

include s in
theorem CostBounds.selection (m a : ℕ) (ha : 0 < a) :
    ∀ᶠ d : ℕ in atTop, SelectionScale N d m (Walk.flowLength (20*z₀/μ) L a) μ
      (20*z₀) ε κ δ τ τ₁ (2048*10^8/L) w q z ν := by
  have gp : 0 < 20*z₀ := mul_pos (by norm_num) s.zp
  have pos := div_pos gp (Nat.cast_pos.mpr s.mp)
  have cp : 0 < τ₁ :=
    (mul_pos (mul_pos (by norm_num) (add_pos s.hp zero_lt_one)) s.ap).trans_le s.base
  obtain ⟨D,schedule⟩ := (Holder.prices s.menu).choose_spec.2 τ₁ cp s.entry
  exact selection_scale gp s.ep s.mp s.dp s.np (Walk.flowLength_pos pos s.lp ha) s.target
    (eventually_atTop.2 ⟨D,schedule⟩) s.row s.menu.mean s.stop s.top s.room s.price s.light
    s.menu.wp

include s in
theorem CostBounds.palette_size (d : ℕ) :
    let r := ⌈(1-20*z₀)*d⌉₊
    (1-Graph.gain w/4)*d ≤ (r:ℝ) ∧ r ≤ d ∧ d ≤ 2*r ∧ (r:ℝ) ≤ (1-20*z₀)*d+2 := by
  intro r
  have lo : (1-20*z₀)*d ≤ (r:ℝ) := Nat.le_ceil _
  have dn : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have pos : 0 ≤ (1-20*z₀)*d := mul_nonneg (by linarith only [s.ztop]) dn
  have hi : (r:ℝ) < (1-20*z₀)*d+1 := Nat.ceil_lt_add_one pos
  refine ⟨?_,Nat.ceil_le.mpr ?_,?_,by linarith only [hi]⟩
  · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left s.palette 1) dn).trans lo
  · linarith only [mul_nonneg s.zp.le dn]
  · have half : (d:ℝ) ≤ 2*r := by
      linarith only [mul_le_mul_of_nonneg_right s.ztop dn,lo]
    exact_mod_cast half

end MultiTotal.Residual
