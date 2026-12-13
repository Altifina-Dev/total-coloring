import TotalColoring.StagesClasses

/-! All tests on a replacement host. The extra family can be
specified after the reserved graph is known. Its incidence
exponent is fixed before the large-degree threshold. -/

namespace TotalColoring.Stages

open Finset Split Round Restore Reserve Host
open scoped Classical
noncomputable section

def Supports {I V : Type} [Fintype I] [Fintype V] (P : Host.Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {L : ℝ} (R : P.Rows G L d)
    (p j : ℕ) (γ s : ℝ) :=
  ∃ (Q : SimpleGraph (P.Vertex G L d)) (_ : DecidableRel Q.Adj),
    Jump (P.host G R) Q (P.lab G R) d (window L d) j ∧
    ∀ (T : Finset (Finset (P.Vertex G L d))) (r : ℕ), (∀ S ∈ T, S.card ≤ d) →
      (∀ x, (T.filter fun S => x ∈ S).card ≤ d^p) →
      r ≤ d → (r : ℝ) + γ*d ≤ d + 2 →
      ∃ J : Fin r → SimpleGraph (P.Vertex G L d), P.Classes G R Q T J γ s

theorem on_host (p j : ℕ) (β γ L s : ℝ) (hj : 2 ≤ j) (share_eq : share j = γ / 4)
    (bp : 0 < β) (gp : 0 < γ) (gl : γ ≤ 1) (lp : 1 ≤ L) (sp : 0 < s)
    (room : 8 ≤ L * γ) :
    ∃ B : ℕ, ∀ d ≥ B, ∀ {I V : Type} [Fintype I] [Fintype V]
      (P : Host.Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj] (R : P.Rows G L d),
      G.IsRegularOfDegree d → P.Bounds G d L → P.Realized G R β →
      (∀ i, P.opposite i ≠ i → (P.load G i : ℝ) ≤ L / s * (d : ℝ)^2) →
      Supports P G R p j γ s := by
  have pos := zero_lt_one.trans_le lp
  have enough : 2 / L + 6 / (L * γ) ≤ 1 := by
    rw [← mul_div_mul_right (2:ℝ) L gp.ne', ← add_div, div_le_iff₀ (by positivity)]
    linarith only [room, gl]
  have gap_pos : 0 < min β (9/10) := lt_min bp (by norm_num)
  have gap_le : min β (9/10) ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨B, offer⟩ := supply Bool (p+5) j (min β (9/10)) γ L (by omega) hj share_eq
    gap_pos gap_le gp pos
  obtain ⟨C, odds⟩ := EvenHost.odd_hosts L lp
  obtain ⟨D, large⟩ := Host.eventually_ready lp
  obtain ⟨E, big⟩ := exists_nat_ge (3003 * L)
  obtain ⟨F, control⟩ := Stages.bounds L γ lp gp gl enough
  obtain ⟨M, diff⟩ := Stages.imbalance L γ s lp gp gl sp
  obtain ⟨W, incs⟩ := incidence_scale
  refine ⟨max (max (max B C) (max D E)) (max (max F M) W), ?_⟩
  intro d hd I V _ _ P G _ R reg parts realized load
  simp only [ge_iff_le, max_le_iff] at hd
  obtain ⟨⟨⟨db, dc⟩, dd, de⟩, ⟨df, dm⟩, dw⟩ := hd
  have ready := large d dd
  have win := window_ready ready (big.trans (Nat.cast_le.mpr de))
  have gap : Split.Gap (P.host G R) d (window L d) (min β (9/10)) :=
    fun S hs => realized.gap S ((Nat.cast_le.mpr hs).trans win.hi)
  obtain ⟨Q, adj, fixed, run⟩ :=
    offer d db (P.host G R) (P.samples G R) (P.lab G R) win.dn win.hi realized.regular
      gap (fun odd => odds d dc odd G P R β realized)
  refine ⟨Q, adj, fixed, ?_⟩
  intro T r size few rd count
  obtain ⟨A, inc, left, right, lay⟩ := P.layout G R reg ready parts realized win room gp T size few
  obtain ⟨n, J, a, w, _, stages, out⟩ := run lay count
  have limits := control d df _ r n stages rd win.dn win.lo win.hi
  refine ⟨J, P.classes G R realized out fixed.sub inc size left right lay limits
    (incs d dw n stages) ?_⟩
  intro i ne
  obtain ⟨offset, cap⟩ := P.imbalance_inputs G reg ready parts i ne (load i ne)
  let k : P.Paired := ⟨i, ne⟩
  exact diff d dm out stages rd win.dn win.lo win.hi k (lay.sides.sep k k)
    (left i) (right i) (P.sample_block G R i) (lay.size k) offset cap

end
end TotalColoring.Stages
