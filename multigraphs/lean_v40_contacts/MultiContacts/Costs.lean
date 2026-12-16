import MultiContacts.Budget
import MultiContacts.ExteriorCount
import MultiContacts.Small
import MultiResidual.VirtualScale

/-! One degree threshold gives the costs used at each retained
part, each selected part and each dominated bipartite core. -/

namespace MultiTotal.Contacts

open Filter Graph Division

structure Costs (p μ d : ℕ) (z θ : ℝ) : Prop where
  large : 10 ≤ d
  zp : 0 < z
  tp : 0 < θ
  tl : θ ≤ 1
  rate : 0 < fixedScale μ
  test : θ*(20*z)/100 ≤ 2*fixedScale μ
  dom : θ*(20*z)/100 ≤ 2*(θ/4)
  size : 2*θ*d ≤ (20*z)*d/200
  virtual : 4*(d:ℝ)^((7:ℝ)/8) + (a₁ p z+5) ≤ z*d/2
  exterior : 2*(a₁ p z+5) + 2 + 2*(d:ℝ)^((7:ℝ)/8) ≤ θ*(20*z)*d/40
  boundary : 2*fixedScale μ+(a₁ p z+5) + 2*(d:ℝ)^((7:ℝ)/8) ≤ fixedScale μ*(20*z)*d/10
  trade : 2*(θ/4)+(a₁ p z+5) + 2*(d:ℝ)^((7:ℝ)/8) ≤ (θ/4)*(20*z)*d/10

theorem costs (p : ℕ) {μ : ℕ} {θ z : ℝ} (mp : 4 ≤ μ) (zp : 0 < z)
    (tiny : 20*z ≤ 1/2) (tp : 0 < θ) (tl : θ ≤ 1)
    (room : 2*θ ≤ fixedScale μ*(20*z)/100) :
    ∀ᶠ d : ℕ in atTop, Costs p μ d z θ := by
  obtain ⟨hp,hl,_⟩ := fixedScale_bounds mp
  filter_upwards [eventually_ge_atTop 10,Residual.virtual_cost p zp,
    exterior_scale p tp zp,contact_scale p hp zp,
    contact_scale p (show 0 < θ/4 by positivity) zp] with d large virt ext bd side
  refine ⟨large,zp,tp,tl,hp,?_,?_,?_,virt,ext,bd,side⟩
  · have one := mul_le_mul_of_nonneg_left tiny hp.le
    have two := mul_le_mul_of_nonneg_left tiny tp.le
    linarith only [one,two,room,hp]
  · linarith only [mul_le_mul_of_nonneg_left tiny tp.le,tp]
  · have bound : 2*θ ≤ 20*z/200 := by
      linarith only [room,zp,mul_le_mul_of_nonneg_right hl (show 0 ≤ 20*z by positivity)]
    linarith only [mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg d)]

end MultiTotal.Contacts
