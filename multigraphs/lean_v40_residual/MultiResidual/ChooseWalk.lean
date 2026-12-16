import MultiResidual.GrowthChoice
import MultiResidual.GrowthParams

/-! The selection and stopping parameters can be chosen before the
test sizes, the extraction gap and the degree. -/

namespace MultiTotal.Residual

open TotalColoring.Selection TotalColoring.Flow TotalColoring.Oriented.System

structure WalkChoice (μ : ℕ) (w q ν κ δ z₀ τ τ₁ z L H A n k ε : ℝ) : Prop where
  mp : 0 < μ
  menu : TailBase w q ν
  cap : κ*(1/(10*(μ:ℝ))) ≤ 1
  dp : 0 < δ
  zp : 0 < z₀
  wide : 40*z₀ ≤ Graph.gain w/4
  stop : 0 < z
  top : z ≤ 1
  entry : τ₁ ≤ entryCap menu
  row : τ + 5*τ₁ ≤ 1/2
  room : 2*τ+(selectionError (Holder.duration w) ((w^2)^2) (Graph.gain w)+1)*τ₁ ≤ (w^2)^2/6
  price : lambdaBeta ((w^2)^2) (Graph.gain w)*z ≤ δ/μ/20
  light : (lambdaBeta ((w^2)^2) (Graph.gain w))^2*(3*z) ≤ (w^2)^2/400
  lp : 0 < L
  target : Walk.Targets τ (2048*10^8/L) κ ν q (100*w)
  hp : 0 < H
  tail : Real.exp (-(H*z)) ≤ τ/4
  ap : 0 < A
  area : 1 ≤ n
  enough : 4/A ≤ n
  kp : 0 < k
  few : k*μ ≤ 0.004
  ep : 0 < ε
  base : 10*(H+1)*A ≤ τ₁
  stopCost : 10*(H+1)*k*(100*(μ:ℝ)/(20*z₀)) ≤ τ
  budget : A + 2*(100/(20*z₀/μ))^2*k + 200*(n/(1/(10*(μ:ℝ))))*ε/(20*z₀/μ) ≤ 1/L

private theorem target_choice {w q ν τ κ : ℝ} (menu : TailBase w q ν)
    (tp : 0 < τ) (kp : 0 < κ) :
    ∃ L : ℝ, 0 < L ∧ Walk.Targets τ (2048*10^8/L) κ ν q (100*w) := by
  let t := min (1/100) (min (κ/100) (τ/200))
  have pos : 0 < t := by unfold t; positivity
  have lim : t ≤ 1/100 ∧ t ≤ κ/100 ∧ t ≤ τ/200 := by
    rw [← le_min_iff,← le_min_iff]
  let C : ℝ := 2048*10^8
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C/t,div_pos cp pos,?_⟩
  rw [show 2048*10^8/(C/t) = t by change C/(C/t) = t; field_simp]
  refine ⟨tp,pos.le,lim.1,by linarith only [lim.2.1],kp,by linarith only [lim.2.2],
    menu.ht,menu.few,menu.close,?_⟩
  linarith only [menu.mean,menu.wp,mul_le_mul_of_nonneg_left lim.1 menu.wp.le]

private theorem walk_budget {μ : ℕ} {z₀ τ τ₁ L H : ℝ}
    (mp : 0 < μ) (zp : 0 < z₀) (tp : 0 < τ) (cp : 0 < τ₁)
    (lp : 0 < L) (hp : 0 < H) :
    ∃ A n k ε : ℝ, 0 < A ∧ 1 ≤ n ∧ 4/A ≤ n ∧ 0 < k ∧ k*μ ≤ 0.004 ∧ 0 < ε ∧
      10*(H+1)*A ≤ τ₁ ∧ 10*(H+1)*k*(100*(μ:ℝ)/(20*z₀)) ≤ τ ∧
      A + 2*(100/(20*z₀/μ))^2*k + 200*(n/(1/(10*(μ:ℝ))))*ε/(20*z₀/μ) ≤ 1/L := by
  let c := 1/L/3
  let X := 10*(H+1)
  have xc : 0 < X := by unfold X; positivity
  have pos : 0 < c := by unfold c; positivity
  let A := min c (τ₁/X)
  have ap : 0 < A := by unfold A; positivity
  let n := max 1 (4/A)
  have np : 0 < n := zero_lt_one.trans_le (le_max_left _ _)
  let Y := 2*(100/(20*z₀/μ))^2
  let Z := 100*(μ:ℝ)/(20*z₀)
  let W := 200*(n/(1/(10*(μ:ℝ))))/(20*z₀/μ)
  have yp : 0 < Y := by unfold Y; positivity
  have zp' : 0 < Z := by unfold Z; positivity
  have wp : 0 < W := by unfold W; positivity
  let k := min (0.004/(μ:ℝ)) (min (c/Y) (τ/(X*Z)))
  have kp : 0 < k := by unfold k; positivity
  have bounds : k ≤ 0.004/(μ:ℝ) ∧ k ≤ c/Y ∧ k ≤ τ/(X*Z) := by
    rw [← le_min_iff,← le_min_iff]
  refine ⟨A,n,k,c/W,ap,le_max_left _ _,le_max_right _ _,kp,
    (le_div_iff₀ (Nat.cast_pos.mpr mp)).mp bounds.1,div_pos pos wp,
    (le_div_iff₀' xc).mp (min_le_right _ _),?_,?_⟩
  · rw [mul_right_comm]
    exact (le_div_iff₀' (mul_pos xc zp')).mp bounds.2.2
  · have hh : A ≤ c := min_le_left _ _
    have hY : Y*k ≤ c := (le_div_iff₀' yp).mp bounds.2.1
    rw [mul_div_right_comm (200*(n/(1/(10*(μ:ℝ))))) (c/W)]
    change A + Y*k + W*(c/W) ≤ 1/L
    rw [mul_div_cancel₀ _ wp.ne']
    unfold c at hh hY ⊢
    linarith only [hh,hY]

theorem walk_choices {μ : ℕ} {w q ν κ δ z₀ : ℝ} (mp : 0 < μ)
    (menu : TailBase w q ν) (kp : 0 < κ) (cap : κ*(1/(10*(μ:ℝ))) ≤ 1)
    (dp : 0 < δ) (zp : 0 < z₀) (wide : 40*z₀ ≤ Graph.gain w/4) :
    ∃ τ τ₁ z L H A n k ε : ℝ, WalkChoice μ w q ν κ δ z₀ τ τ₁ z L H A n k ε := by
  have wp := menu.wp
  have gp : 0 < Graph.gain w := by unfold Graph.gain; positivity
  obtain ⟨z,τ,τ₁,sp,top,tp,cp,entry,row,room,price,light⟩ :=
    Walk.tolerances (Holder.duration w) ((w^2)^2) (Graph.gain w) (δ/μ)
      (entryCap menu) (by positivity) gp (by positivity) (entryCap_pos menu)
  obtain ⟨L,lp,target⟩ := target_choice menu tp kp
  obtain ⟨H,hp,tail⟩ := stopping_time sp tp
  obtain ⟨A,n,k,ε,ap,area,enough,kpos,few,ep,base,stopCost,budget⟩ :=
    walk_budget mp zp tp cp lp hp
  exact ⟨τ,τ₁,z,L,H,A,n,k,ε,mp,menu,cap,dp,zp,wide,sp,top,entry,row,room,
    price,light,lp,target,hp,tail,ap,area,enough,kpos,few,ep,base,stopCost,budget⟩

end MultiTotal.Residual
