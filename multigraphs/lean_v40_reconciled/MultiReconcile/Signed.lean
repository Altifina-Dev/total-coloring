import MultiReconcile.PackResult
import MultiInputs.Scale

/-! In Proposition 14.3(6), the signed error uses exactly
5 times the printed representative fraction times the degree.
The allowance and the drift both fit that fraction before any graph
is chosen. The degree threshold includes padding readiness. -/

namespace MultiTotal.Graph.Extraction

open Accounting Finset Division Division.Frame Inputs Selection TotalColoring.Host
open scoped Classical
noncomputable section

variable {μ N j : ℕ} {η θ z β γ g b τ : ℝ}

local notation "b₀" => (10^5*(μ:ℝ)*Real.sqrt η/θ)

private theorem signed_parameters (s : Parameters μ N j g (3*b) η θ z β γ)
    (room : b₀ ≤ b) (ep : 0 < η) (tp : 0 < θ) :
    Parameters μ N j g (3*b₀) η θ z β γ := by
  have le : 3*b₀ ≤ 3*b := by linarith only [room]
  exact ⟨s.mp,s.np,s.many,s.gp,s.small,s.gap,by positivity,s.en,s.zp,s.zn,
    (add_le_add le le_rfl).trans_lt s.room,s.cap,s.bags,s.light,
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))).trans_lt s.tiny,s.few⟩

private theorem signed_costs (mp : 0 < μ) (ep : 0 < η) (el : η ≤ 1)
    (tp : 0 < θ) (width : θ ≤ 20*z) (top : 20*z ≤ 1) (area : 8 ≤ (N:ℝ)*(20*z)) :
    Entry.allowanceLimit μ η θ < 2*(3*b₀)/3 ∧
    Transition.drift μ N η (20*z) ≤ (3*b₀)/6 ∧ 4*η ≤ b₀ := by
  have one : (1:ℝ) ≤ μ := Nat.one_le_cast.mpr mp
  have low : η ≤ Real.sqrt η := Real.le_sqrt_of_sq_le (by nlinarith only [ep,el])
  have root : (μ:ℝ)*Real.sqrt η ≤ (μ:ℝ)*Real.sqrt η/θ :=
    (le_div_iff₀ tp).mpr (mul_le_of_le_one_right (by positivity) (width.trans top))
  have mass := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) μ)
  have pay := mass.trans root
  have base := (le_mul_of_one_le_left ep.le one).trans pay
  have debt := div_le_div_of_nonneg_right mass tp.le
  have pos : 0 < (μ:ℝ)*Real.sqrt η/θ := by positivity
  refine ⟨?_,?_,?_⟩
  · unfold Entry.allowanceLimit Entry.numberRate
    simp only [div_eq_mul_inv] at root pay base debt pos ⊢
    linarith only [root,pay,base,debt,pos]
  · have den : 8*θ ≤ (N:ℝ)*(20*z)^2 := by
      rw [sq,← mul_assoc]
      exact (mul_le_mul_of_nonneg_left width (by norm_num : (0:ℝ) ≤ 8)).trans
        (mul_le_mul_of_nonneg_right area (tp.trans_le width).le)
    calc
      Transition.drift μ N η (20*z) ≤ 256*(μ:ℝ)*η/(8*θ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) den
      _ ≤ 256*(μ:ℝ)*Real.sqrt η/(8*θ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left low (by positivity)) (by positivity)
      _ = 32*((μ:ℝ)*Real.sqrt η/θ) := by ring
      _ ≤ (3*b₀)/6 := by
        simp only [div_eq_mul_inv] at pos ⊢
        linarith only [pos]
  · simp only [div_eq_mul_inv] at base pos ⊢
    linarith only [base,pos]

set_option maxHeartbeats 3200000 in
/-- A common degree threshold for the printed counts, size and signed
estimate, with the reserve preceding the choice of tests. The larger
input allowance b may have been chosen for the later path estimates. -/
theorem proposition_14_3_exact (e : ℕ) (s : Parameters μ N j g (3*b) η θ z β γ)
    (room : b₀ ≤ b) (ep : 0 < η) (el : η ≤ 1) (tp : 0 < θ) (width : θ ≤ 20*z)
    (top : 20*z ≤ 1) (many : 8 ≤ N) (area : 8 ≤ (N:ℝ)*(20*z)) (hp : 0 < τ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
      [DecidableEq V] [DecidableRel G.underlying.Adj] {n m : ℕ} {α : ℕ → ℝ} {r a : ℝ}
      (Y : G.Extraction d n N m α r a β γ) (L : Y.later.Tests) (c : Cutoffs N n) (t : ℕ),
      Y.later.FixedPartBounds c L a (fixedScale μ) → 3*rate N n ≤ η →
      G.delta = d → (∀ x, G.deg x = d) → G.OddCuts → G.mu ≤ μ →
      100*r ≤ 1 → a ≤ 1/10000 → a ≤ 1/(100*μ:ℝ) → 2*c.θ ≤ 1/(100*μ:ℝ) → c.θ ≤ θ →
      (t:ℝ) ≤ (1-20*z)*d+2 →
      ∃ Z : Y.Host L μ j g (3*b₀) θ η τ,
        Z.built.setup.ExactLabels ∧
        (∀ i, PrintedChoice G (C := Y.grouping L) i (Z.packing.label i)) ∧
        (∀ i, Z.packing.PrintedSizes ((Y.grouping L).Aux G N d) i) ∧
        (∀ i, (((Z.packing.fullShore ((Y.grouping L).Aux G N d) i true).card +
          (Z.packing.fullShore ((Y.grouping L).Aux G N d) i false).card : ℕ) : ℝ) ≤ b₀*d) ∧
        PrintedConclusion Z.built.setup t j e z η b₀ := by
  have params := signed_parameters s room ep tp
  obtain ⟨allowance,drift,gap⟩ := signed_costs s.mp ep el tp width top area
  have mp := s.mp
  have small : θ ≤ 1/2 := by linarith only [(lt_min_iff.mp s.cap).1]
  obtain ⟨A,scale⟩ := Inputs.threshold (⌈400/τ⌉₊+8) (exponent e j) params tp
    (by linarith only [top]) allowance drift many area ep (by positivity) gap
  obtain ⟨R,ready⟩ := eventually_ready (Nat.one_le_cast.mpr s.np)
  obtain ⟨U,high⟩ := exists_nat_ge (4/Real.sqrt η)
  refine ⟨max (max A R) (max U (100*μ)),?_⟩
  intro d hd V E fv fe G dv adj n m α r a Y L c t parts rate_bound degree reg odd mult
    hr ha bound tiny tc target
  obtain ⟨left,right⟩ := max_le_iff.mp hd
  obtain ⟨general,pad⟩ := max_le_iff.mp left
  obtain ⟨big,large⟩ := max_le_iff.mp right
  have root : 4 ≤ Real.sqrt η*d := (div_le_iff₀' (Real.sqrt_pos.mpr ep)).mp
    (high.trans (Nat.cast_le.mpr big))
  obtain ⟨Z,labels,choice,sizes,conclusion⟩ := proposition_14_3_printed Y L c parts t params
    many tp rate_bound (scale d general) degree reg odd mult (ready d pad) large hr ha
    bound tiny tc hp target
  exact ⟨Z,labels,choice,sizes,fun i => Z.packing.full_global _ i (sizes i) mp Y.positive tp
    (width.trans top) ep el (.inl small) (Y.group_weight L rate_bound i) root,conclusion⟩

end
end MultiTotal.Graph.Extraction
