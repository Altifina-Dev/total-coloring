import MultiTotalNext.SelectedBounds

/-! Classify the selected cores and choose the two simultaneous tests.
The predicate few will be the missing-pair test. Untested cores keep
all the original vertices and only those vertices. -/

namespace MultiTotal.Graph.Selection

open Finset TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] {G : Graph V E}
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ : ℝ} {Y : Finset V}
    (P : G.Selection D n N J α β γ Y)

structure Cutoffs (N n : ℕ) where
  ρ : ℝ
  lam : ℝ
  θ : ℝ
  width : ρ ≤ 1/100
  scale : 4*rate N n ≤ θ
  spread : θ ≤ ρ
  order : ρ ≤ lam
  high : 2*lam ≤ 1/10000
  loss : 1/(n:ℝ) ≤ 2*θ

variable (c : Cutoffs N n) (few : P.cores → Prop)

def classify : P.Tests where
  test s := few s ∧ ((P.data s).m : ℝ) ≤ (1+c.ρ)*D
  tight s := (1-c.ρ)*D ≤ ((P.data s).m : ℝ)
  threshold s := if (1-c.ρ)*D ≤ ((P.data s).m : ℝ) then c.lam else c.θ
  low _ _ := by split <;> linarith only [c.high,c.spread,c.order]

theorem threshold (s : P.cores) : c.θ ≤ (P.classify c few).threshold s ∧
    2*(P.classify c few).threshold s ≤ 1/10000 := by
  dsimp only [classify]
  split <;> constructor <;> linarith only [c.high,c.spread,c.order]

theorem initial_small (c : Cutoffs N n) : 1/(n:ℝ) ≤ 1/10000 := by
  linarith only [c.loss,c.spread,c.order,c.high]

theorem small_rate (c : Cutoffs N n) : rate N n ≤ 1 := by
  linarith only [c.scale,c.spread,c.width]

variable [Fintype V] [DecidableRel G.underlying.Adj]

local notation "B" => P.absorb (P.classify c few)

theorem tight_control (hG : G.delta ≤ D) (dp : 0 < D) (i : P.idx)
    (test : (B).tested i) (tight : (B).tight i) :
    |(((B).enlarged G D i).card:ℝ)-D| ≤ 2*c.ρ*D ∧
    ∀ x ∈ (B).exterior G D, degreeTo G.underlying ((B).enlarged G D i) x ≤ (1-c.lam)*D := by
  have above : ((P.data i.val.1).m : ℝ) ≤ (1+c.ρ)*D := test.2
  have low : (1-c.ρ)*D ≤ ((P.data i.val.1).m : ℝ) := tight
  have eq : (B).threshold i = c.lam := ite_eq_left low
  have zero : 0 ≤ rate N n := by unfold rate; positivity
  constructor
  · have own : ((P.part i).card:ℝ) ≤ ((P.data i.val.1).m : ℝ) :=
      Nat.cast_le.mpr ((P.data i.val.1).m_le _)
    have diff := P.m_bound (P.classify c few) hG dp i
    have grow : ((P.part i).card:ℝ) ≤ ((B).enlarged G D i).card :=
      Nat.cast_le.mpr (card_le_card ((B).old_sub G D i))
    have cap : (((B).enlarged G D i).card:ℝ) ≤ (P.part i).card + 2*rate N n*D :=
      (B).enlarged_size hG dp (P.budget _ ) i
    have scale := mul_le_mul_of_nonneg_right
      (show 2*rate N n ≤ c.ρ by linarith only [c.scale,c.spread,zero]) (Nat.cast_nonneg D (α := ℝ))
    apply abs_le.mpr
    constructor <;> linarith only [above,low,own,diff,grow,cap,scale,
      mul_nonneg zero (Nat.cast_nonneg D (α := ℝ))]
  · intro x hx
    rw [← eq]
    apply (B).tight_score hG dp (P.budget _) test tight _ hx
    rw [eq]
    change 2*rate N n ≤ _
    linarith only [c.scale,c.spread,c.order,zero]

theorem small_control (hG : G.delta ≤ D) (dp : 0 < D) (mu : G.mu ≤ 2) (i : P.idx)
    (test : (B).tested i) (small : ¬ (B).tight i) :
    (49/100:ℝ)*D ≤ ((B).enlarged G D i).card ∧
    (((B).enlarged G D i).card:ℝ) ≤ (1-c.ρ/2)*D ∧
    (∀ x ∈ (B).exterior G D, G.edgeTo ((B).enlarged G D i) x ≤ (1-c.θ)*D) ∧
    ∀ x ∈ (B).enlarged G D i, (1-2*c.θ)*D ≤ ((G.star ((B).retained G D i) x).card:ℝ) := by
  have low : ((P.data i.val.1).m : ℝ) < (1-c.ρ)*D := lt_of_not_ge small
  have eq : (B).threshold i = c.θ := ite_eq_right low.not_ge
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨x,hx⟩ := card_pos.mp ((P.data (P.pair i).val.1).positive (P.pair i).val.2)
    have h := P.initial_degree (P.pair i) x hx
    rw [P.invol] at h
    have count := h.trans (G.edgeTo_le_multiple mu _ _)
    rw [Nat.cast_ofNat] at count
    have high := (degreeTo_le_card G.underlying (P.part i) x).trans
      (Nat.cast_le.mpr (card_le_card ((B).old_sub G D i)))
    linarith only [count,high,mul_le_mul_of_nonneg_right (initial_small c)
      (Nat.cast_nonneg D (α := ℝ)),Nat.cast_nonneg (α := ℝ) D]
  · have own : ((P.part i).card:ℝ) ≤ ((P.data i.val.1).m : ℝ) :=
      Nat.cast_le.mpr ((P.data i.val.1).m_le _)
    have cap : (((B).enlarged G D i).card:ℝ) ≤ (P.part i).card + 2*rate N n*D :=
      (B).enlarged_size hG dp (P.budget _) i
    linarith only [low,own,cap,mul_le_mul_of_nonneg_right (c.scale.trans c.spread)
      (Nat.cast_nonneg D (α := ℝ))]
  · intro x hx
    rw [← eq]
    exact (B).small_score hG dp mu (P.budget _) test small (by rw [eq]; exact c.scale) hx
  · intro x hx
    apply (B).minimum_degree hG dp _ _ x hx
    · intro z hz
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_left c.loss _) (Nat.cast_nonneg D)).trans
        (P.initial_degree i z hz)
    · intro _
      have h : (B).threshold ((B).paired i) = (B).threshold i :=
        congrArg (P.classify c few).threshold (P.pair_core i)
      rw [h,eq]

end
end MultiTotal.Graph.Selection
