import MultiGroup.Degrees
import MultiGroup.Signed

/-! On the actual finite representative sets, choose the degree of the
extra vertex, the slack and the residual degrees in one step. The weights
are the numbers of boundary names assigned to the representatives. -/

namespace MultiTotal.Group
noncomputable section

variable {p b bA bB : ℕ} {s : ℤ} {θ : ℝ}

theorem ordinary_budget (w : Fin (count b p 0) → ℕ)
    (sum : ∑ x, w x = b) (load : ∀ x, (w x : ℝ) ≤ p/100)
    (even : Even p) (size : 100 * count b p 0 ≤ p) (pos : 0 < θ) (small : θ ≤ 1/100) :
    ∃ z τ arcs slack need rest, Slack p b θ z τ ∧
      Degrees p (count b p 0) (count b p 0 - 1) z τ w arcs slack need rest ∧
      Even (∑ x, rest x) := by
  have large := count_lower b p 0
  obtain ⟨z,τ,budget⟩ := slack_exists p b (by omega) pos small
  obtain ⟨arcs,slack,need,rest,h⟩ := budget.ordinary w load
    (by rw [Fintype.card_fin]; exact large) (by rwa [Fintype.card_fin])
  exact ⟨z,τ,arcs,slack,need,rest,budget,by simpa only [Fintype.card_fin] using h,
    h.parity budget even sum⟩

theorem paired_budget (w : Fin (leftCount (bA+bB) p s) → ℕ)
    (u : Fin (rightCount (bA+bB) p s) → ℕ)
    (sumA : ∑ x, w x = bA) (sumB : ∑ y, u y = bB)
    (loadA : ∀ x, (w x : ℝ) ≤ p/100) (loadB : ∀ y, (u y : ℝ) ≤ p/100)
    (even : Even p) (size : 100 * count (bA+bB) p s.natAbs ≤ p)
    (signed : 100 * |signedLate p bA bB s| ≤ p) (pos : 0 < θ) (small : θ ≤ 1/100) :
    ∃ z τ zA zB τA τB arcsA slackA needA restA arcsB slackB needB restB,
      Slack p (bA+bB) θ z τ ∧ Sides p z τ (signedLate p bA bB s) zA zB τA τB ∧
      Degrees p (count (bA+bB) p s.natAbs) (rightCount (bA+bB) p s)
        zA τA w arcsA slackA needA restA ∧
      Degrees p (count (bA+bB) p s.natAbs) (leftCount (bA+bB) p s)
        zB τB u arcsB slackB needB restB ∧
      ∑ x, restA x = ∑ y, restB y := by
  have large := count_lower (bA+bB) p s.natAbs
  obtain ⟨diff,_,min⟩ := side_counts (bA+bB) p s
  obtain ⟨z,τ,budget⟩ := slack_exists p (bA+bB) (by omega) pos small
  obtain ⟨zA,zB,τA,τB,sides⟩ := budget.sides (s := s) even rfl signed
  obtain ⟨a,b⟩ := side_neighbors (bA+bB) p s
  obtain ⟨⟨arcsA,slackA,needA,restA,left⟩,⟨arcsB,slackB,needB,restB,right⟩⟩ :=
    budget.paired sides w u loadA loadB (by rw [Fintype.card_fin]; omega)
      (by rw [Fintype.card_fin]; omega) size
      (by rw [Fintype.card_fin]; exact a) (by rw [Fintype.card_fin]; exact b)
  refine ⟨z,τ,zA,zB,τA,τB,arcsA,slackA,needA,restA,arcsB,slackB,needB,restB,
    budget,sides,by simpa only [Fintype.card_fin] using left,
    by simpa only [Fintype.card_fin] using right,?_⟩
  apply left.agree right sides (s := s)
  · simpa only [Fintype.card_fin] using diff
  · rw [sumA,sumB]

end
end MultiTotal.Group
