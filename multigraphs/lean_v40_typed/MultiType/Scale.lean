import MultiType.LargePairs
import MultiSlot.Scale

/-! Common bounds for Section 13. The small coefficients depend on
the type. The degree threshold absorbs constants uniformly. -/

namespace MultiTotal.Typed

open Slots
noncomputable section

def cap (N : ℕ) := charge*(N+2)
def limit (N : ℕ) (b : ℝ) := 6*(charge:ℝ)*((N:ℝ)+3)^3/b
def uses (N : ℕ) (b : ℝ) := 5*((N:ℝ)+2)^3/b

structure Small (N : ℕ) (a q b ρ : ℝ) : Prop where
  positive : 0 < a
  col : ((N:ℝ)+3)*a < q/100
  fee : q ≤ 1/10
  save : 4*a ≤ saving ((N:ℝ)+2) b
  floor : 2000*((N:ℝ)+3)*a ≤ ρ
  pair : 2400*((N:ℝ)+2)^2*(cap N:ℝ)*a ≤ ρ
  degree : (cap N:ℝ)*a ≤ 1/1000
  row : ((N:ℝ)+5)*a ≤ 1/10000

structure Size (N d : ℕ) (b ρ : ℝ) : Prop where
  bp : 0 < b
  bs : b ≤ 1/100
  rp : 0 < ρ
  rs : ρ ≤ 1/100
  big : 1000 ≤ d
  large : 100 ≤ (d:ℝ)*ρ
  high : 20 ≤ saving ((N:ℝ)+2) b*d
  grow : (N:ℝ)+2 ≤ (saving ((N:ℝ)+2) b/150)^3*d
  tail : limit N b ≤ (d:ℝ)/100

variable {N d : ℕ} {a q b ρ : ℝ}

theorem enough (N : ℕ) (b : ℝ) (bp : 0 < b) (bs : b ≤ 1/100) :
    2 ≤ uses N b ∧ uses N b + ((N:ℝ)+5) ≤ limit N b ∧
    2*(cap N:ℝ) + 80*((N:ℝ)+2) + 1 ≤ limit N b := by
  have K : 0 ≤ (N:ℝ) := by positivity
  have v : (100:ℝ) ≤ charge := by exact_mod_cast (show 100 ≤ charge by decide)
  have f : 100*((N:ℝ)+3)^3 ≤ (charge:ℝ)*((N:ℝ)+3)^3 :=
    mul_le_mul_of_nonneg_right v (by positivity)
  have g : (charge:ℝ)*((N:ℝ)+2) ≤ (charge:ℝ)*((N:ℝ)+3)^3 :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (N:ℝ),show 0 ≤ (N:ℝ)^3 by positivity])
      (by positivity)
  unfold uses limit cap
  push_cast
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ bp]
    linarith only [bs,K,sq_nonneg (N:ℝ),show 0 ≤ (N:ℝ)^3 by positivity]
  · rw [le_div_iff₀ bp,add_mul,div_mul_cancel₀ _ bp.ne']
    have h := mul_le_mul_of_nonneg_left bs (by positivity : 0 ≤ (N:ℝ)+5)
    linarith only [h,f,K,sq_nonneg (N:ℝ),show 0 ≤ (N:ℝ)^3 by positivity]
  · rw [le_div_iff₀ bp]
    have h := mul_le_mul_of_nonneg_left bs (by positivity :
      0 ≤ 2*((charge:ℝ)*((N:ℝ)+2))+80*((N:ℝ)+2)+1)
    linarith only [h,f,g,K,sq_nonneg (N:ℝ),show 0 ≤ (N:ℝ)^3 by positivity]

namespace Small
variable (h : Small N a q b ρ) (s : Size N d b ρ)
include h

theorem tiny : a ≤ 1/10000 := by
  linarith only [h.row,h.positive,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) h.positive.le]

include s in
theorem room :
    q*d + (cap N:ℝ) + 40*((N:ℝ)+2) + 1 + (40*((N:ℝ)+2))*(a*d+1) ≤ 0.15*d ∧
    q*d + uses N b + ((N:ℝ)+5)*(a*d+1) ≤ 0.49*d := by
  have dn := Nat.cast_nonneg (α := ℝ) d
  obtain ⟨lo,up,cost⟩ := enough N b s.bp s.bs
  have fee := mul_le_mul_of_nonneg_right h.fee dn
  have row := mul_le_mul_of_nonneg_right h.row dn
  have one := mul_nonneg h.positive.le dn
  constructor <;> linarith only [fee,row,one,s.tail,up,cost,dn,
    Nat.cast_nonneg (α := ℝ) (cap N)]

end Small

end
end MultiTotal.Typed
