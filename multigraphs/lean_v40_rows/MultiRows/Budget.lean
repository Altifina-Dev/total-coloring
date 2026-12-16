import MultiShortcut.Data
import Mathlib.Tactic.FieldSimp

/-! A proportional split on each shore controls both total reserve
mass and signed deficit. In the signed estimate the main terms
cancel by regularity of the original graph. -/

namespace MultiTotal.Rows

open Finset Walk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {R : Finset E} {d k t L b : ℝ} {μ : ℕ}

def load (G : Graph V E) (R : Finset E) (S : Finset V) :=
  ∑ x ∈ S, ((G.star R x).card:ℝ)

def Split (G : Graph V E) (R : Finset E) (S : Finset V) (w d k t : ℝ) :=
  |load G R S - k/d*w| ≤ t

variable {A B : Finset V} {a c : ℝ}

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem Split.upper (h : Split G R A a d k t) (dp : 0 < d) (kp : 0 < k)
    (small : a ≤ b*d^2) (cap : t ≤ b*k*d) :
    (∑ x ∈ A, ((G.star R x).card:ℝ)/k) ≤ 2*b*d := by
  rw [← sum_div,div_le_iff₀ kp]
  have bound : k/d*a ≤ b*k*d := by
    refine (mul_le_mul_of_nonneg_left small (div_nonneg kp.le dp.le)).trans_eq ?_
    field_simp
  have top := (abs_le.mp h).2
  unfold load at top
  linarith only [top,bound,cap]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem Split.total (h : Split G R A a d k t) (g : Split G R B c d k t)
    (dp : 0 < d) (kp : 0 < k) (s : a ≤ b*d^2) (r : c ≤ b*d^2)
    (cap : t ≤ b*k*d) (dis : Disjoint A B) :
    (∑ x ∈ A ∪ B, ((G.star R x).card:ℝ)/k) ≤ 4*b*d := by
  rw [sum_union dis]
  linarith only [h.upper dp kp s cap,g.upper dp kp r cap]

omit [DecidableEq V] in
theorem Split.gap (h : Split G R A a d k t) (g : Split G R B c d k t)
    (dp : 0 < d) (kp : 0 < k) (eq : a-c = d*((A.card:ℝ)-B.card)) (cap : 2*t ≤ L*k) :
    |(∑ x ∈ A, remain (actual G R k) x) - ∑ x ∈ B, remain (actual G R k) x| ≤ L := by
  have main : k/d*a-k/d*c = k*((A.card:ℝ)-B.card) := by
    rw [← mul_sub,eq,← mul_assoc,div_mul_cancel₀ _ dp.ne']
  have diff : |k*((A.card:ℝ)-B.card) - (load G R A - load G R B)| ≤ L*k := by
    obtain ⟨hl,hu⟩ := abs_le.mp h
    obtain ⟨gl,gu⟩ := abs_le.mp g
    apply abs_le.mpr
    constructor <;> linarith only [hl,hu,gl,gu,cap,main]
  simp only [remain,actual_row,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_div]
  unfold load at diff
  rw [← mul_le_mul_iff_left₀ kp]
  conv_lhs => rhs; rw [← abs_of_pos kp]
  rw [← abs_mul]
  refine Eq.trans_le (congrArg abs ?_) diff
  field_simp
  ring

theorem data [Fintype I] {A B : I → Finset V} {S : Finset V} {γ : ℝ}
    (dp : 0 < d) (gp : 0 < γ) (gl : γ ≤ 1) (mp : 0 < μ) (large : 1 ≤ L)
    (base : γ*d/5 ≤ k) (mult : ∀ x y, (R ∩ G.bundle x y).card ≤ μ)
    (live : ∀ x ∈ S, k-1 ≤ ((G.star R x).card:ℝ) ∧ ((G.star R x).card:ℝ) ≤ k)
    (zones : Zones A B S)
    (size : ∀ i, 8*(1/(10*(μ:ℝ)))*d ≤ width (A i) (B i))
    (ratio : ∀ i, (B i).Nonempty → 0.9*width (A i) (B i) ≤ min ((A i).card:ℝ) (B i).card)
    (low : ∀ i, ∀ x ∈ A i ∪ B i, ((G.star R x).card:ℝ) ≤ 0.001*k)
    (gap : ∀ i, (B i).Nonempty →
      |(∑ x ∈ A i, remain (actual G R k) x) - ∑ x ∈ B i, remain (actual G R k) x| ≤ L) :
    Shortcut.Data G R A B S d γ k L μ := by
  have kp : 0 < k := lt_of_lt_of_le (by positivity) base
  refine ⟨dp,gp,gl,mp,large,base,mult,?_,fun x hx => (live x hx).1,zones,size,ratio,?_,gap⟩
  · intro x
    by_cases mem : x ∈ S
    · exact (live x mem).2
    obtain ⟨i,hi⟩ := zones.cover x mem
    exact (low i x hi).trans (mul_le_of_le_one_left kp.le (by norm_num))
  · intro i x hx
    rw [remain,actual_row,le_sub_comm,div_le_iff₀ kp]
    linarith only [low i x hx]

end
end MultiTotal.Rows
