import MultiResidual.ChooseWalk
import MultiResidual.ChooseWindows

/-! The selection bounds and the host bounds can be imposed in a
common order. In particular the density α can be chosen after all
sizes and small error allowances have been fixed. -/

namespace MultiTotal.Residual

open Division.Frame

structure Prepared (N μ j : ℕ) (θ ξ η z₀ b n k α ε κ δ τ τ₁ w q z ν L A H : ℝ) : Prop where
  costs : CostBounds N μ j θ ξ η z₀ b n k (k*α/(1000*(μ:ℝ))) α ε κ δ τ τ₁ w q z ν L A H
  host : Parameters μ N j (α/8) (3*b) η θ z₀ α k
  many : 8 ≤ N
  area : 8 ≤ (N:ℝ)*(20*z₀)
  tp : 0 < θ
  tl : θ ≤ 1
  ep : 0 < η
  el : η ≤ 1
  wide : 40*z₀ ≤ Graph.gain w/4
  room : 10^5*(μ:ℝ)*Real.sqrt η/θ ≤ b
  allowance : Entry.allowanceLimit μ η θ < 2*(3*b)/3
  drift : Transition.drift μ N η (20*z₀) ≤ (3*b)/6
  gap : 4*η ≤ b

variable {μ N j : ℕ} {w q ν κ δ z₀ τ τ₁ z L H A n k ε θ b η ξ α : ℝ}
    (h : WalkChoice μ w q ν κ δ z₀ τ τ₁ z L H A n k ε)

include h in
theorem WalkChoice.build (bags : 2*z₀ < 3/(32*(μ:ℝ)))
    (many : 8 ≤ N) (area : 8 ≤ (N:ℝ)*(20*z₀)) (large : n+1 ≤ N)
    (big : 1000*μ*(1+L)/(20*z₀)^2 ≤ N)
    (count : 4*μ ≤ j) (few : n/(1/(10*(μ:ℝ))) ≤ j)
    (tp : 0 < θ) (width : WidthBounds μ z₀ θ)
    (bp : 0 < b) (packing : PackingBounds μ j n k ε z₀ z κ b)
    (ep : 0 < η) (mass : MassBounds N μ j z₀ θ b η)
    (paired : ξ ≤ 0.0005) (ap : 0 < α) (al : α ≤ 1) :
    Prepared N μ j θ ξ η z₀ b n k α ε κ δ τ τ₁ w q z ν L A H := by
  let β := k*α/(1000*(μ:ℝ))
  have mp := h.mp
  have kp := h.kp
  have bp' : 0 < β := by unfold β; positivity
  have param : 1000*(μ:ℝ)*β = k*α :=
    mul_div_cancel₀ _ (by positivity : 1000*(μ:ℝ) ≠ 0)
  have kl : k ≤ 1 := by
    have one : 1 ≤ (μ:ℝ) := Nat.one_le_cast.mpr mp
    linarith only [mul_le_mul_of_nonneg_left one kp.le,h.few]
  have low : 1000*(μ:ℝ)*β ≤ k :=
    param.le.trans (mul_le_of_le_one_right kp.le al)
  have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) μ) bp'.le
  have small : Graph.gain w ≤ 1/100 := by
    unfold Graph.gain
    linarith only [h.menu.small]
  have stop : 20*z₀ ≤ 1/2 := by linarith only [small,h.wide]
  have pal : 20*z₀ ≤ Graph.gain w/4 := by linarith only [h.wide,h.zp]
  refine ⟨?_,?_,many,area,tp,width.tl,ep,mass.el,h.wide,mass.sqrt,mass.allowance,
    mass.drift,mass.gap⟩
  · exact ⟨mp,by omega,h.zp,stop,pal,bp,ep.le,width.grouped,paired,packing.rep,mass.gain,
      by linarith only [mass.gap,ep],zero_lt_one.trans_le h.area,kp.le,bp',ap,param,
      by linarith only [low,nn],by linarith only [low,nn,kl,large],
      by linarith only [low,nn,kl,h.area],packing.fourth,few,big,h.cap,packing.small,h.ep,
      packing.eb,packing.bound,packing.spare,h.lp,h.ap,h.enough,h.budget,h.dp,h.stop,h.top,
      h.hp,h.tail,h.base,h.stopCost,h.target,h.menu,h.entry,h.row,h.room,h.price,h.light⟩
  · exact ⟨mp,by omega,count,by positivity,by linarith only [al],by linarith only [ap],
      by positivity,ep.le,h.zp,by linarith only [stop],mass.room,width.cap,bags,mass.light,
      mass.tiny,h.few⟩

include h in
theorem WalkChoice.prepare (bags : 2*z₀ < 3/(32*(μ:ℝ))) :
    ∃ (N₀ j₀ : ℕ) (T : ℝ), 0 < T ∧ ∀ j : ℕ, j₀ ≤ j →
      ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ θ : ℝ, 0 < θ → θ ≤ T → ∀ b : ℝ, 0 < b → b ≤ B →
          ∃ E : ℝ, 0 < E ∧ ∀ η : ℝ, 0 < η → η ≤ E →
            ∀ ξ : ℝ, ξ ≤ 0.0005 → ∀ α : ℝ, 0 < α → α ≤ 1 →
              Prepared N μ j θ ξ η z₀ b n k α ε κ δ τ τ₁ w q z ν L A H := by
  obtain ⟨u,hu⟩ := exists_nat_ge (n+1)
  obtain ⟨v,hv⟩ := exists_nat_ge (1000*μ*(1+L)/(20*z₀)^2)
  obtain ⟨r,hr⟩ := exists_nat_ge (8/(20*z₀))
  obtain ⟨i,hi⟩ := exists_nat_ge (n/(1/(10*(μ:ℝ))))
  obtain ⟨T,pt,width⟩ := width_interval h.mp h.zp
  refine ⟨max (max u v) (max 8 r),max (4*μ) i,T,pt,?_⟩
  intro j hj
  obtain ⟨B,pb,packing⟩ := packing_interval j n h.mp h.kp h.ep h.zp h.stop h.target.kp
  refine ⟨B,pb,?_⟩
  intro N hN θ tp tl b bp bl
  have pack := packing b bp bl
  obtain ⟨E,pe,mass⟩ := mass_interval (z₀ := z₀) (θ := θ) N bp pack.room pack.cost
  refine ⟨E,pe,?_⟩
  intro η ep el ξ paired α ap al
  have pos : 0 < 20*z₀ := mul_pos (by norm_num) h.zp
  exact h.build bags (by omega)
    ((div_le_iff₀ pos).mp (hr.trans (Nat.cast_le.mpr (by omega : r ≤ N))))
    (hu.trans (Nat.cast_le.mpr (by omega))) (hv.trans (Nat.cast_le.mpr (by omega)))
    (by omega) (hi.trans (Nat.cast_le.mpr (by omega))) tp (width θ tp tl) bp pack ep
    (mass η ep el) paired ap al

end MultiTotal.Residual
