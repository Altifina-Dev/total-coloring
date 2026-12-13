import TotalColoring.RestoreStep

/-! Section 5, Step 3. For any full stage, replace the graph by a
regular graph on copies. All estimates use a common threshold
independent of the vertex count and of the number of blocks. -/

namespace TotalColoring.Restore

open Finset Split Round SimpleGraph
open scoped Classical
noncomputable section

def Ready (d p : ℕ) (β γ L : ℝ) :=
  ∀ {V K : Type} [Fintype V] [DecidableEq V] [Fintype K]
    (G D F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel D.Adj] [DecidableRel F.Adj]
    {A : Finset (Finset V)} {Y Z U : K → Finset V} {X : V → Finset V}
    {N t r j : ℕ} {J : Fin r → SimpleGraph V} {g : ℝ},
    Layout D A Y Z U X d p N γ → Picked G A d N j t r L J →
    r = 2 ^ j → (r : ℝ) * (Real.log d) ^ 6 ≤ d → d ≤ N → (N : ℝ) ≤ L * d →
    r ≤ t → t ≤ d → γ*d/2 ≤ ((t-r : ℕ) : ℝ) →
    G.IsRegularOfDegree t → Gap G t N g → 0 ≤ g → g ≤ 1 →
    G ≤ F → (∀ x, F.degree x ≤ 2*d) → (∀ x, (excess G D x : ℝ) ≤ allowance d) →
    ∃ (H : SimpleGraph (Copies d × V)) (_ : DecidableRel H.Adj), Step G F H A Y Z U X J t N g β γ

theorem restore (p : ℕ) (β γ L : ℝ) (three : 3 ≤ p) (bp : 0 < β) (gp : 0 < γ) (lp : 0 < L) :
    ∃ D : ℕ, ∀ d ≥ D, Ready d p β γ L := by
  obtain ⟨B, growth⟩ := Restore.scale L γ lp gp
  obtain ⟨C, loss⟩ := gap_scale β γ L bp gp lp
  obtain ⟨M, prune⟩ := stage_prune p L γ lp gp
  obtain ⟨E, high⟩ := exists_nat_ge (1001 * L)
  refine ⟨max (max B C) (max M (max 2 E)), ?_⟩
  intro d hd V K _ _ _ G D F _ _ _ A Y Z U X N t r j J g layout pick full width dn cap
    rt td remaining_deg reg gap gn gl sub low spent
  obtain ⟨bc, me⟩ := max_le_iff.mp hd
  obtain ⟨db, dc⟩ := max_le_iff.mp bc
  obtain ⟨dm, de⟩ := max_le_iff.mp me
  obtain ⟨two, large⟩ := max_le_iff.mp de
  have dp : 0 < d := by omega
  have np := dp.trans_le dn
  have rd := rt.trans td
  obtain ⟨one, small, total, _, room⟩ := growth d db N r dn cap rd width
  have few : 1001 * N ≤ d ^ 2 := by
    have budget := mul_le_mul_of_nonneg_right (high.trans (Nat.cast_le.mpr large))
      (Nat.cast_nonneg (α := ℝ) d)
    have z : 1001 * (N : ℝ) ≤ (d : ℝ) ^ 2 := by linarith only [budget, cap]
    exact_mod_cast z
  have space (x : V) : (excess G D x : ℝ) + 2 * err d + γ * d / 3 ≤ ((t-r : ℕ) : ℝ) := by
    have le := spent x
    unfold allowance at le
    linarith only [remaining_deg, le, room]
  obtain ⟨R, cut⟩ := prune d dm G D pick reg rt np (rd.trans dn) cap layout.fam
    (layout.tests dn few two three) layout.low layout.orig
    (fun x => by linarith only [space x, one])
  have side {S : Finset V} (hs : S ∈ A) := cut.side layout.fam (rate_nonneg _ _ _ gp) total hs
  have available (k) (z) (hz : z ∈ Z k) :=
    cut.neighbors layout.fam small D (Y k) z (layout.pure k z hz) (by
      have le := excess_mono G (G \ selected J) D (fun _ _ h => h.1) z
      linarith only [space z, Nat.cast_le (α := ℝ) |>.mpr le])
  have inc : Restore.remaining (G \ selected J) R ≤ F := fun _ _ h => sub h.1.1
  obtain ⟨H, adj, done⟩ := fill _ F Y Z (deficit R) dp (by omega : t-r ≤ d) inc low
    cut.2.1 layout.sides layout.large available (fun k => side (layout.left k))
    (fun k => side (layout.right k))
  refine ⟨H, adj, finish_step layout pick cut done (by positivity) one small ?_⟩
  obtain ⟨k, kp, _, hi, bound⟩ := pick.full full reg np gn gl gap
  have budget := loss d dc N k t r dn width remaining_deg hi kp
  intro S hs
  apply (bound S hs).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Nat.cast_sub rt] at budget ⊢
  unfold dropGap
  linarith only [budget]

end
end TotalColoring.Restore
