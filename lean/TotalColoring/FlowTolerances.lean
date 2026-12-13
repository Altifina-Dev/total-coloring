import TotalColoring.FlowPathBudget
import TotalColoring.FlowTail

/-! Choose the entry tolerance and stopping fraction before choosing
the core length scale, the path length or the degree. -/

namespace TotalColoring.Flow

open Oriented.System Selection
noncomputable section

def waiting (w : ℝ) := (w^2)^2

def gain (w : ℝ) := w^2/10000000000000

def rounds (w : ℝ) := MenuData.stepsAfterFirst (waiting w) (gain w) + 1

structure PathConstants (w θ ν δ τ₁ τ t : ℝ) : Prop where
  base : TailBase w θ ν
  step : 0 < τ₁
  tp : 0 < τ
  row : τ + 5*τ₁ ≤ 1/2
  stop : 0 < t
  cap : t ≤ 1
  ready : ∀ {L γ : ℝ}, 1 ≤ L → 0 < γ → ∀ n : ℕ, ∃ D : ℕ, ∀ d ≥ D,
    PathInputs γ L ν δ (waiting w) (gain w) τ₁ τ w θ t n d (rounds w)

variable {w θ ν δ : ℝ}

theorem TailBase.wait_pos (h : TailBase w θ ν) : 0 < waiting w :=
  pow_pos (pow_pos h.wp _) _

theorem TailBase.wait_le (h : TailBase w θ ν) : waiting w ≤ 1 :=
  pow_le_one₀ (sq_nonneg _) h.small

theorem path_constants (h : TailBase w θ ν) (dp : 0 < δ) :
    ∃ τ₁ τ t, PathConstants w θ ν δ τ₁ τ t := by
  let ε := waiting w
  let g := gain w
  let A := selectionError (rounds w) ε g
  let u := lambdaBeta ε g
  have ep : 0 < ε := h.wait_pos
  have gp : 0 < g := div_pos (pow_pos h.wp _) (by norm_num)
  have up : 0 < u := by unfold u lambdaBeta; positivity
  obtain ⟨entry,pos,allowed⟩ := h.entries (rounds w)
  let τ₁ := min entry (min (1/100) (ε/(12*(|A|+1))))
  have op : 0 < τ₁ := by unfold τ₁; positivity
  let τ := ε/24
  let t := min 1 (min (ε/(1200*u^2)) (δ/(10*u)))
  have tp : 0 < τ := by unfold τ; positivity
  have fp : 0 < t := by unfold t; positivity
  obtain ⟨le,small⟩ := le_min_iff.mp (show τ₁ ≤ min entry _ from le_rfl)
  obtain ⟨one,cost⟩ := le_min_iff.mp small
  obtain ⟨fl,both⟩ := le_min_iff.mp (show t ≤ min 1 _ from le_rfl)
  obtain ⟨fit,fee⟩ := le_min_iff.mp both
  have tiny : u^2 * (3*t) ≤ ε/400 := by
    linarith only [(le_div_iff₀ (by positivity)).mp fit]
  have budget : u*t ≤ δ/10 := by linarith only [(le_div_iff₀ (by positivity)).mp fee]
  have row : τ + 5*τ₁ ≤ 1/2 := by
    have el : ε ≤ 1 := h.wait_le
    unfold τ
    linarith only [one,el]
  have scale : 2*τ+(A+1)*τ₁ ≤ ε/6 := by
    unfold τ
    linarith only [(le_div_iff₀ (by positivity)).mp cost,
      mul_le_mul_of_nonneg_right (le_abs_self A) op.le]
  obtain ⟨B,contacts⟩ := allowed τ₁ op le
  refine ⟨τ₁,τ,t,h,op,tp,row,fp,fl,?_⟩
  intro L γ lp gamma n
  obtain ⟨C,screen⟩ := screen_budget n gamma ep tiny
  obtain ⟨F,tests⟩ := run_budget ν ε g n (rounds w) lp h.ht dp
  obtain ⟨M,large⟩ := exists_nat_ge (20*((n:ℝ)+2)^2/γ)
  refine ⟨max (max B C) (max F M),?_⟩
  intro d hd
  simp only [ge_iff_le,max_le_iff] at hd
  obtain ⟨⟨b,c⟩,f,m⟩ := hd
  refine ⟨tp.le,scale,screen d c,h.mean,contacts d b,tests d f,budget,?_⟩
  rw [mul_comm γ]
  exact (div_le_iff₀ gamma).mp (large.trans (Nat.cast_le.mpr m))

end
end TotalColoring.Flow
