import MultiTrade.Palette
import MultiTrade.ChooseEdges

/-! Sufficient edge counts at a single dominated core. A swap uses
only late colors with initial signed discrepancy zero. -/

namespace MultiTotal.Trade

open Finset Bits
open scoped Classical
noncomputable section

variable {V E C L : Type} [Fintype L] [Fintype E] {G : Graph V E} {M : G.Painting (C ⊕ L)}
    {A B : Finset V} {x : V} {p d : ℕ} {θ γ η : ℝ}

structure Pools (G : Graph V E) (M : G.Painting (C ⊕ L)) (A B : Finset V)
    (x : V) (p d : ℕ) (θ η : ℝ) : Prop where
  mult : ∀ y ∈ B, (G.bundle x y).card ≤ 2
  covered : ∀ c ∈ late C L, (M.coverage B c:ℝ) ≤ 2*η*d
  first : ∃ F : Finset E, 5000*θ*p ≤ F.card + 2*η*d ∧
    ∀ e ∈ F, G.Inc x e ∧ M.color e ∈ late C L ∧
      ∃ y ∈ A, G.Inc y e ∧ (((late C L).filter (fun c => M.hit c y)).card:ℝ) ≤ η*d
  second : ∃ H : Finset E, 5000*θ*p ≤ (H.card:ℝ) ∧
    ∀ e ∈ H, G.Inc x e ∧ M.color e ∈ late C L ∧ ∃ y ∈ B, G.Inc y e

private theorem indices {a f h : ℕ} (sc : Attach.Scale p d θ γ η)
    (tiny : η ≤ θ*γ) (nz : (a:ℝ) ≤ 2*(θ*p))
    (left : 5000*θ*p ≤ (f:ℝ) + 2*η*d) (right : 5000*θ*p ≤ (h:ℝ)) :
    a + ⌊θ*p⌋₊ ≤ f ∧ a + (⌊η*d⌋₊ + 2*⌊2*η*d⌋₊) + ⌊θ*p⌋₊ ≤ h := by
  have pay : η*d ≤ θ*p := by
    linarith only [mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg (α := ℝ) d),
      mul_le_mul_of_nonneg_left sc.pal sc.pos.le]
  have z := mul_nonneg sc.en (Nat.cast_nonneg (α := ℝ) d)
  have w := Nat.floor_le (show 0 ≤ θ*p by linarith only [sc.room])
  constructor
  · rw [← Nat.cast_le (α := ℝ),Nat.cast_add]
    linarith only [nz,left,pay,w,sc.room]
  · rw [← Nat.cast_le (α := ℝ)]
    push_cast
    linarith only [nz,right,pay,w,sc.room,Nat.floor_le z,
      Nat.floor_le (show 0 ≤ 2*η*d by linarith only [z])]

variable [Fintype C]

theorem Pools.select (h : Pools G M A B x p d θ η) (sc : Attach.Scale p d θ γ η)
    (tiny : η ≤ θ*γ) (s : C ⊕ L → ℤ)
    (low : halfSum (fun c => (s (.inl c):ℝ)) (fun l => s (.inr l)) < θ*p)
    (dis : Disjoint A B) (xa : x ∉ A) (xb : x ∉ B) :
    ∃ (P Q : Finset (C ⊕ L)) (σ : (C ⊕ L) ≃ (C ⊕ L)), Swap G M A B x P Q σ ∧
      P ⊆ late C L ∧ Q ⊆ late C L ∧ P.card = ⌊θ*p⌋₊ ∧ Q.card = ⌊θ*p⌋₊ ∧
      ∀ c ∈ P ∪ Q, s c = 0 := by
  obtain ⟨F,left,first⟩ := h.first
  obtain ⟨H,right,second⟩ := h.second
  have nz := late_nonzero s (fun c => (s (.inl c):ℝ))
  have sizes := indices sc tiny (nz.trans (by linarith only [low])) left right
  refine choose_swap G M A B x (late C L) F H s dis xa xb ?_ second h.mult ?_
    le_rfl sizes.1 sizes.2
  · intro e he
    obtain ⟨hx,hl,y,hy,inc,cap⟩ := first e he
    exact ⟨hx,hl,y,hy,inc,Nat.le_floor cap⟩
  · exact fun c hc => Nat.le_floor (h.covered c hc)

end
end MultiTotal.Trade
