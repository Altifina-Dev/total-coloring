import MultiStep.Reserve
import MultiStep.Free
import TotalColoring.Damping

/-! The two matrices for the same reserve, matching and family of cores. -/

namespace MultiTotal.Walk.ReserveData

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R U : Finset E}
    {D : V → ℝ} {A B : I → Finset V} {S : Finset V}
    {d N γ η u t l b σ z : ℝ} (p : ReserveData G R D A B S d N γ η u t l)

local notation "T" => actual G R u
local notation "K" => short A B (remain (T))
local notation "δ" => 400 * l / (t * γ^2 * d)

include p

omit [Fintype I] [Fintype V] in
theorem loss_nn : 0 ≤ (δ) :=
  div_nonneg (mul_nonneg (by norm_num) (le_trans zero_le_one p.ll)) (mul_pos (mul_pos p.tp (pow_pos p.scale.gp _)) p.scale.dp).le

theorem matching (hm : G.Matching U) (o : ∀ i, Occupied G U (A i) (B i) η d) :
    MatchLaw G U A B S (δ) := by
  have f (i : I) := free_pair p.scale (p.pairs i) hm (o i)
  apply match_law G U A B S hm p.zones.ab p.zones.dis p.zones.cover p.zones.out p.loss_nn
  · intro i
    have := p.scale.dp
    exact lt_of_lt_of_le (by positivity) (f i).1
  · intro i
    exact (f i).2.trans (p.scale.match_loss p.tp p.tl p.ll (f i).1)

theorem jump (hm : G.Matching U) (o : ∀ i, Occupied G U (A i) (B i) η d)
    (sp : 0 < σ) (sl : σ ≤ 1) (zn : 0 ≤ z) (zl : z ≤ 1) (bn : 0 ≤ b)
    (few : ∀ x, ∃ Z : Finset V, (Z.card : ℝ) ≤ b ∧
      ∀ y, ¬ matchGood G U S y → y ∉ Z → (T) x y = 0) :
    JumpData S (matchMatrix G U A B) (T) (K) (matchGood G U S)
      σ z (δ) b (100 / (γ * d)) := by
  have m := p.matching hm o
  have k := short_nonneg A B (remain (T)) (fun x => sub_nonneg.mpr (p.kbase.row x))
  refine ⟨sp, sl, zn, zl, p.loss_nn, bn,
    div_nonneg (by norm_num) (mul_pos p.scale.gp p.scale.dp).le,
    m.kernel.nn, p.kbase.nn, k, m.kernel.sym, p.kbase.sym, short_sym _ _ _,
    m.kernel.row, m.lower, ?_, ?_, fun x hx => short_outside A B _ (p.zones.out x hx),
    fun y bad => by_contra fun ny => bad fun hy => (ny hy).elim, ?_, few⟩
  · intro x
    simpa only [step, Matrix.add_apply, sum_add_distrib] using p.loss.1.row x
  · intro x
    simpa only [step, Matrix.add_apply, sum_add_distrib] using p.loss.2 x
  · exact fun x y => (le_add_of_nonneg_right (k x y)).trans (p.cap x y)

end
end MultiTotal.Walk.ReserveData
