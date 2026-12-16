import MultiHolder.Ordinary

/-! Claim 10.3. Apply the predictable budget to the original law
as well as the forced one. The excluded trial in the original law
is arbitrary, and contributes at most one path weight. Adapted from
v66 ContactCost. -/

namespace TotalColoring.Selection

open Finset
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] {R : ℕ}

namespace Tests

variable (T : Tests P) (B : BitTable P R) (a : P → ℝ) (p : P) (i : Fin R) (M : Fin R → ℝ)

theorem ordinary_credit (nn : ∀ q, 0 ≤ a q) (mn : ∀ j, 0 ≤ M j)
    (j : Fin R) (x : Run P R) :
    ∑ q, B.rate q j * T.credit B a p i M j x q ≤ M j := by
  by_cases counted : T.cost B a j x ≤ M j
  · refine le_trans ?_ counted
    unfold cost
    refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (B.hrate q j).1
    unfold credit
    split
    · rename_i h
      rw [ite_eq_left h.2.1]
    split
    · exact nn q
    · exact le_rfl
  · simpa [credit, counted] using mn j

theorem ordinary_counted {w ν h m : ℝ} (hw : 0 < w) (hν : 0 < ν)
    (bounds : ∀ q, 0 ≤ a q ∧ a q ≤ 2 * w)
    (mn : ∀ j, 0 ≤ M j) (hm : 0 < m) (ms : ∑ j, M j ≤ m)
    (hh : h = Real.log (ν / (16 * m))) (half : 1 / 2 ≤ h) :
    B.source.law.prob (fun x => ν / 4 < T.counted B a p i M x) ≤
      Real.exp (-(h * ν) / (16 * w)) := by
  apply Law.tally_tail _ _ hw hν hm hh half
  have hn : 0 ≤ h := by linarith only [half]
  have pos : 0 ≤ Real.exp h - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hn)
  refine le_trans (B.total_moment (fun _ => univ) (T.credit B a p i M)
    (T.credit_past B a p i M) M hn hw
    (fun j x q _ => T.credit_bounds B a p i M hw bounds j x q)
    (T.ordinary_credit B a p i M (fun q => (bounds q).1) mn)) ?_
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ms (by positivity))

include p i in
theorem ordinary_selected {w ν h m err : ℝ} (hw : 0 < w) (hν : 0 < ν)
    (bounds : ∀ q, 0 ≤ a q ∧ a q ≤ 2 * w)
    (mn : ∀ j, 0 ≤ M j) (hm : 0 < m) (ms : ∑ j, M j ≤ m)
    (hh : h = Real.log (ν / (16 * m))) (half : 1 / 2 ≤ h) (tiny : 2 * w ≤ ν / 4)
    (bad : ∀ j, B.source.law.prob (fun x => M j < T.cost B a j x) ≤ err) :
    B.source.law.prob (fun x =>
      ν / 2 < ∑ q, if (T.schedule R R).selected R x q then a q else 0) ≤
        Real.exp (-(h * ν) / (16 * w)) + R * err := by
  let excess (n : ℕ) (x : Run P R) :=
    if hn : n < R then T.cost B a ⟨n, hn⟩ x - M ⟨n, hn⟩ else 0
  refine Law.contact_tail _ R (T.counted B a p i M) _ excess (B := 0) tiny ?_
    (T.ordinary_counted B a p i M hw hν bounds mn hm ms hh half) ?_
  · intro x good
    apply T.counted_cover B a p i M hw bounds x
    intro j
    simpa [excess, j.isLt, sub_nonpos] using good j.val j.isLt
  · intro n hn
    simpa [excess, hn, sub_pos] using bad ⟨n, hn⟩

end Tests
end
end TotalColoring.Selection
