import TotalColoring.BalanceGrouping
import TotalColoring.KernelRoundSets

/-! Section 7. Round the paired original cores while leaving every
other vertex unchanged. -/

namespace TotalColoring.Host.Parts

open Finset StoppedWalk
open scoped symmDiff Classical

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {L : ℝ} {d : ℕ} [DecidableEq (P.Vertex G L d)]
    (F : Matrix (P.Vertex G L d) (P.Vertex G L d) ℝ)

theorem round_cut (hF : Kernel F) (m : I → ℝ)
    (pos : ∀ i, P.opposite i ≠ i → 0 < m i)
    (size : ∀ i, P.opposite i ≠ i →
      0.9 * m i ≤ (P.part i).card ∧ 0.9 * m i ≤ (P.part (P.opposite i)).card)
    (entry : ∀ i, P.opposite i ≠ i → ∀ x ∈ P.originalPart G L d i,
      ∀ y ∈ P.originalPart G L d (P.opposite i), 0.99 / m i ≤ F x y)
    (U : Finset (P.Vertex G L d)) :
    ∃ U' : Finset (P.Vertex G L d),
      (∀ x, (∀ i, P.opposite i ≠ i → x ∉ P.originalPart G L d i) → (x ∈ U' ↔ x ∈ U)) ∧
      (∀ i, P.opposite i ≠ i → P.originalCore G L d i ⊆ U' ∨ Disjoint (P.originalCore G L d i) U') ∧
      ((U ∆ U').card : ℝ) ≤ 2.5 * cut F U ∧ cut F U' ≤ 3.5 * cut F U := by
  have cost (S) (hs : S ∈ P.pairedCores G L d) :
      ((S ∩ U).card : ℝ) ≤ 2.5 * ∑ x ∈ S, cutRow F U x ∨
      ((S \ U).card : ℝ) ≤ 2.5 * ∑ x ∈ S, cutRow F U x := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    obtain ⟨a, b⟩ := size i.val i.property
    exact hF.round_pair U _ _ (P.paired_disjoint G L d i.val i.property)
      (pos i.val i.property) (by rwa [originalPart, card_map])
      (by rwa [originalPart, card_map]) (entry i.val i.property)
  obtain ⟨T, same, whole, changes, bound⟩ :=
    hF.round_blocks U (P.pairedCores G L d) (P.grouping G L d).cores cost
  refine ⟨T, ?_, fun i ne => whole _ (P.originalCore_mem G L d i ne), changes, bound⟩
  intro x away
  apply same x
  intro S hs hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hs
  rcases mem_union.mp hx with left | right
  · exact away i.val i.property left
  · exact away _ (P.inv.injective.ne i.property) right

end TotalColoring.Host.Parts
