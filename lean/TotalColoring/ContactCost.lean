import TotalColoring.ContactAttempts

/-! The forced-trial contact estimate follows from upper tails for
the predictable round costs. The latter depend only on earlier
selections. All trial and thinning randomness is from the bit table. -/

namespace TotalColoring.Selection

open Finset
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] {R : ℕ}

namespace Tests

variable (T : Tests P) (B : BitTable P R) (a : P → ℝ) (p : P) (i : Fin R) (M : Fin R → ℝ)

theorem counted_tail {w ν h m : ℝ} (hw : 0 < w) (hν : 0 < ν)
    (bounds : ∀ q, 0 ≤ a q ∧ a q ≤ 2 * w)
    (mn : ∀ j, 0 ≤ M j) (hm : 0 < m) (ms : ∑ j, M j ≤ m)
    (hh : h = Real.log (ν / (16 * m))) (half : 1 / 2 ≤ h) :
    (B.force p i).source.law.prob (fun x => ν / 4 < T.counted B a p i M x) ≤
      Real.exp (-(h * ν) / (16 * w)) := by
  apply Law.tally_tail _ _ hw hν hm hh half
  have hn : 0 ≤ h := by linarith only [half]
  have pos : 0 ≤ Real.exp h - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hn)
  refine le_trans ((B.force p i).total_moment (fun _ => univ) (T.credit B a p i M)
    (T.credit_past B a p i M) M hn hw
    (fun j x q _ => T.credit_bounds B a p i M hw bounds j x q)
    (T.credit_budget B a p i M (fun q => (bounds q).1) mn)) ?_
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ms (by positivity))

theorem selected_tail {w ν h m err : ℝ} (hw : 0 < w) (hν : 0 < ν)
    (bounds : ∀ q, 0 ≤ a q ∧ a q ≤ 2 * w)
    (mn : ∀ j, 0 ≤ M j) (hm : 0 < m) (ms : ∑ j, M j ≤ m)
    (hh : h = Real.log (ν / (16 * m))) (half : 1 / 2 ≤ h) (tiny : 2 * w ≤ ν / 4)
    (bad : ∀ j, (B.force p i).source.law.prob (fun x => M j < T.cost B a j x) ≤ err) :
    (B.force p i).source.law.prob (fun x =>
      ν / 2 < ∑ q, if (T.schedule R R).selected R x q then a q else 0) ≤
        Real.exp (-(h * ν) / (16 * w)) + R * err := by
  let excess (n : ℕ) (x : Run P R) :=
    if hn : n < R then T.cost B a ⟨n, hn⟩ x - M ⟨n, hn⟩ else 0
  refine Law.contact_tail _ R (T.counted B a p i M) _ excess (B := 0) tiny ?_
    (T.counted_tail B a p i M hw hν bounds mn hm ms hh half) ?_
  · intro x good
    apply T.counted_cover B a p i M hw bounds x
    intro j
    simpa [excess, j.isLt, sub_nonpos] using good j.val j.isLt
  · intro n hn
    simpa [excess, hn, sub_pos] using bad ⟨n, hn⟩

end Tests

namespace ContactData

variable {V S Z C : Type} [DecidableEq Z] [Fintype C] [DecidableEq C]
    (D : ContactData P V C S) (W : VacancyData P Z C R)
    (B : BitTable P R) (p : P)

theorem forced_of_cost (M : Fin R → ℝ) {h m : ℝ} (ht : 0 ≤ D.t)
    (pos : 0 < D.ν) (mn : ∀ j, 0 ≤ M j) (hm : 0 < m) (ms : ∑ j, M j ≤ m)
    (hh : h = Real.log (D.ν / (16 * m))) (half : 1 / 2 ≤ h)
    (tiny : 2 * D.θ ≤ D.ν / 4) (scale : D.θ ≤ h * D.ν / 16)
    (exp : Real.exp (-(h * D.ν) / (16 * D.θ)) / D.θ ≤ W.epsilon / (200 * W.budgetConstant))
    (bad : ∀ i, ∀ v ∈ D.ends p, ∀ s, D.medium s v →
      ∃ err : ℝ, R * err ≤ W.epsilon * D.weight s v / (200 * W.budgetConstant) ∧
        ∀ j, (B.force p i).source.law.prob (fun x =>
          M j < W.process.tests.cost B (D.charge (D.col p) s (D.weight s v)) j x) ≤ err) :
    D.ForcedTail W (fun q y => W.schedule.selected R y q) B p := by
  intro i v hv s hs
  obtain ⟨err, bound, risk⟩ := bad i v hv s hs
  have hw := ht.trans_lt hs.1
  refine contact_linear_bound hw hs.2 scale ?_ exp bound
  exact W.process.tests.selected_tail B _ p i M hw pos
    (fun q => ⟨D.charge_nonneg _ _ _ q, D.charge_le _ _ hw.le q⟩)
    mn hm ms hh half (by linarith only [hs.2, tiny]) risk

end ContactData
end
end TotalColoring.Selection
