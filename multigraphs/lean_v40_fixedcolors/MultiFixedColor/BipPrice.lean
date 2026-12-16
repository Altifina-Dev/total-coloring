import MultiType.Budget

/-! Each cancelled designation uses one nonedge. The small coefficient
of a type pays for these cancellations and for the greedy choices of
vertices of any designated color. -/

namespace MultiTotal.FixedColor.Bip

open Finset Typed Slots

variable {N d m n k : ℕ} {a q b ρ t : ℝ} {C : Type} [Fintype C]
    {s : C → ℤ} {F H : Finset C} {X Y : C → ℕ}

theorem price (sc : Small N a q b ρ) (sz : Size N d b ρ)
    (sel : Designation s F H m n (cap N) X Y k)
    (fewA : (F.card:ℝ) ≤ 2*((N:ℝ)+2)*a*d/(t/4))
    (fewB : (H.card:ℝ) ≤ 2*((N:ℝ)+2)*a*d/(t/4))
    (sizeA : (m:ℝ) ≤ ((N:ℝ)+2)*d) (sizeB : (n:ℝ) ≤ ((N:ℝ)+2)*d)
    (tp : 0 < t) (rho : ρ ≤ t/100)
    (tiny : 10^6*((N:ℝ)+5)^2*(cap N:ℝ)*a ≤ ρ*t) :
    (k:ℝ) ≤ t/100*d ∧ (k:ℝ)*((m:ℝ)+n) ≤ ρ/3*d^2 ∧ (cap N:ℝ)*a ≤ t/100 := by
  have lost := (Nat.cast_le (α := ℝ)).mpr sel.lost
  rw [Nat.cast_mul,Nat.cast_add] at lost
  have pay : (k:ℝ)*(t/4) ≤ (cap N:ℝ)*(4*((N:ℝ)+2)*a*d) := by
    refine (mul_le_mul_of_nonneg_right lost (by positivity : 0 ≤ t/4)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      linarith only [(le_div_iff₀ (by positivity : 0 < t/4)).mp fewA,
        (le_div_iff₀ (by positivity : 0 < t/4)).mp fewB]) (by positivity)
  have dn := Nat.cast_nonneg (α := ℝ) d
  have pos := mul_nonneg (Nat.cast_nonneg (α := ℝ) (cap N)) sc.positive.le
  have bound : 96*((N:ℝ)+2)^2*(cap N:ℝ)*a ≤ ρ*t := by
    refine le_trans ?_ tiny
    rw [mul_assoc _ (cap N:ℝ),mul_assoc _ (cap N:ℝ)]
    exact mul_le_mul_of_nonneg_right (by
      linarith only [sq_nonneg (N:ℝ),Nat.cast_nonneg (α := ℝ) N]) pos
  have cost : 6*((N:ℝ)+2)*k ≤ ρ*d := by
    apply le_of_mul_le_mul_right _ tp
    linarith only [mul_le_mul_of_nonneg_left pay (by positivity : 0 ≤ 24*((N:ℝ)+2)),
      mul_le_mul_of_nonneg_right bound dn]
  refine ⟨?_,?_,?_⟩
  · linarith only [cost,mul_le_mul_of_nonneg_right rho dn,Nat.cast_nonneg (α := ℝ) k,
      show 0 ≤ (N:ℝ)*k by positivity]
  · linarith only [mul_le_mul_of_nonneg_left (add_le_add sizeA sizeB) (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right cost dn]
  · linarith only [bound,mul_le_mul_of_nonneg_right sz.rs tp.le,pos,
      mul_nonneg (sq_nonneg (N:ℝ)) pos,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) pos]

theorem fit (sel : Designation s F H m n (cap N) X Y k)
    (hm : 7*t*d ≤ (m:ℝ)) (hn : 7*t*d ≤ (n:ℝ))
    (diff : |(m:ℝ)-n| ≤ t/100*d)
    (shape : half s ≤ 1.5*max (m:ℝ) n ∨
      (0.52*d ≤ max (m:ℝ) n ∧ half s ≤ 0.55*d + 0.01*max (m:ℝ) n))
    (pair : (k:ℝ) ≤ t/100*d) (ts : t ≤ 1/40) (large : 100 ≤ t*d) :
    (k:ℝ) + ((∑ c, X c:ℕ):ℝ) + 0.75*t*d ≤ m ∧
    (k:ℝ) + ((∑ c, Y c:ℕ):ℝ) + 0.75*t*d ≤ n := by
  have xa : 2*(∑ c, X c) + n ≤ k + (∑ c, X c) + (∑ c, Y c) + m := by
    have := sel.floor
    have := sel.countA
    omega
  have yb : 2*(∑ c, Y c) + m ≤ k + (∑ c, X c) + (∑ c, Y c) + n + 1 := by
    have := sel.ceil
    have := sel.countB
    omega
  have ca := (Nat.cast_le (α := ℝ)).mpr xa
  have cb := (Nat.cast_le (α := ℝ)).mpr yb
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_add,Nat.cast_add] at ca
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_add,Nat.cast_add,
    Nat.cast_add,Nat.cast_one] at cb
  obtain ⟨le,ge⟩ := abs_le.mp diff
  have u : max (m:ℝ) n ≤ m + t/100*d :=
    max_le (by linarith only [large]) (by linarith only [le])
  have v : max (m:ℝ) n ≤ n + t/100*d :=
    max_le (by linarith only [ge]) (by linarith only [large])
  rcases shape with grouped | ⟨wide,loose⟩
  · constructor
    · linarith only [grouped,hm,u,ge,pair,sel.sum,ca,large]
    · linarith only [grouped,hn,v,le,pair,sel.sum,cb,large]
  · have high := mul_le_mul_of_nonneg_right ts (Nat.cast_nonneg (α := ℝ) d)
    constructor <;> linarith only [wide,loose,u,v,le,ge,pair,sel.sum,ca,cb,large,high]

theorem unused (sc : Small N a q b ρ) (sz : Size N d b ρ)
    (fee : q ≤ t/10) (tail : limit N b ≤ t*d/10) :
    q*d + (cap N:ℝ) + 40*((N:ℝ)+2) + 1 + (40*((N:ℝ)+2))*(a*d+1) ≤ 0.6*t*d := by
  have dn := Nat.cast_nonneg (α := ℝ) d
  linarith only [mul_le_mul_of_nonneg_right fee dn,
    mul_le_mul_of_nonneg_right sc.col.le dn,mul_nonneg sc.positive.le dn,
    (enough N b sz.bp sz.bs).2.2,tail,Nat.cast_nonneg (α := ℝ) (cap N)]

end MultiTotal.FixedColor.Bip
