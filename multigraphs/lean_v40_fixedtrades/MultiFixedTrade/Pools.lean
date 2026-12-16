import MultiFixedTrade.Choose
import MultiFixedTrade.Eligible

/-! Each loss to repeated endpoints is charged at the
multiplicity bound. The parameter b pays for coverage, the
excluded vertices, and the number of late colors at each
remaining vertex of the first shore. -/

namespace MultiTotal.FixedTrade

open Finset Bits Trade
open scoped Classical
noncomputable section

variable {V E C L : Type} [Fintype L] [Fintype E] {G : Graph V E} {M : G.Painting (C ⊕ L)}
    {A B : Finset V} {x : V} {p d μ : ℕ} {θ γ η b : ℝ}

private theorem indices {a f h : ℕ} (sc : Attach.Scale p d θ γ η)
    (bp : 0 ≤ b) (tiny : ((μ:ℝ)+1)*b ≤ θ*γ) (nz : (a:ℝ) ≤ 2*(θ*p))
    (left : 5000*θ*p ≤ (f:ℝ) + μ*(b*d)) (right : 5000*θ*p ≤ (h:ℝ)) :
    a + ⌊θ*p⌋₊ ≤ f ∧ a + (⌊b*d⌋₊ + μ*⌊2*b*d⌋₊) + ⌊θ*p⌋₊ ≤ h := by
  have pay : ((μ:ℝ)+1)*b*d ≤ θ*p := by
    linarith only [mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg (α := ℝ) d),
      mul_le_mul_of_nonneg_left sc.pal sc.pos.le]
  have z := mul_nonneg bp (Nat.cast_nonneg (α := ℝ) d)
  have w := Nat.floor_le (show 0 ≤ θ*p by linarith only [sc.room])
  constructor
  · rw [← Nat.cast_le (α := ℝ),Nat.cast_add]
    linarith only [nz,left,pay,w,sc.room,z]
  · rw [← Nat.cast_le (α := ℝ)]
    push_cast
    linarith only [nz,right,pay,w,sc.room,z,Nat.floor_le z,
      mul_le_mul_of_nonneg_left (Nat.floor_le (show 0 ≤ 2*b*d by linarith only [z]))
        (Nat.cast_nonneg (α := ℝ) μ)]

variable [Fintype C]

theorem select (h : Supply G M A B x p d θ γ b) (sc : Attach.Scale p d θ γ η)
    (mult : ∀ y, (G.bundle x y).card ≤ μ)
    (bp : 0 ≤ b) (tiny : ((μ:ℝ)+1)*b ≤ θ*γ) (error : 2 + (d:ℝ)^((9:ℝ)/10)/γ ≤ b*d)
    (s : C ⊕ L → ℤ)
    (low : halfSum (fun c => (s (.inl c):ℝ)) (fun l => s (.inr l)) < θ*p)
    (dis : Disjoint A B) (xa : x ∉ A) (xb : x ∉ B) :
    ∃ (P Q : Finset (C ⊕ L)) (σ : (C ⊕ L) ≃ (C ⊕ L)), Swap G M A B x P Q σ ∧
      P ⊆ late C L ∧ Q ⊆ late C L ∧ P.card = ⌊θ*p⌋₊ ∧ Q.card = ⌊θ*p⌋₊ ∧
      ∀ c ∈ P ∪ Q, s c = 0 := by
  obtain ⟨U,small,few⟩ := h.absorbed
  obtain ⟨D,large,all⟩ := h.left
  obtain ⟨F,_,first,loss⟩ :=
    FixedTrade.eligible G M A U x (late C L) D xa (fun y _ => mult y) all few
  have left : 5000*θ*p ≤ (F.card:ℝ) + μ*(b*d) := by
    have le := (Nat.cast_le (α := ℝ)).mpr loss
    push_cast at le
    exact large.trans (le.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _))))
  obtain ⟨H,right,second⟩ := h.right
  have nz := late_nonzero s (fun c => (s (.inl c):ℝ))
  have sizes := indices sc bp tiny (nz.trans (by linarith only [low])) left right
  refine FixedTrade.choose_swap G M A B x (late C L) F H s dis xa xb ?_ second
    (fun y _ => mult y) ?_ le_rfl sizes.1 sizes.2
  · intro e he
    obtain ⟨hx,hl,y,hy,inc,cap⟩ := first e he
    exact ⟨hx,hl,y,hy,inc,Nat.le_floor cap⟩
  · intro c hc
    obtain ⟨l,_,rfl⟩ := mem_map.mp hc
    apply Nat.le_floor
    change (M.coverage B (.inr l):ℝ) ≤ _
    linarith only [h.cap l,error]

end
end MultiTotal.FixedTrade
