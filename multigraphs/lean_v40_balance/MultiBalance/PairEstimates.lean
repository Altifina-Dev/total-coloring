import MultiBalance.Estimates
import MultiTotal.Balance

/-! The two totals at a paired core do not change under a proper
recoloring of the fixed union. The bound on a single boundary count
uses the load of the part, with each incidence counted separately. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N r : ℕ} (Q : G.PadGraphs P N d)
    (C : Finset (G.padHost P Q).EdgeType) (J : SimpleGraph (G.PadVertex P N d))
    [DecidableRel J.Adj] (U L : Fin r → Finset (↥C ⊕ J.edgeSet)) {γ η : ℝ}

local notation "hPart" => boundaryCount G P Q C J L
local notation "delta" => signedCount G P Q C J L

structure PairedBalance (η : ℝ) : Prop where
  bound : ∀ i, P.opposite i ≠ i → ∀ j,
    ((hPart) i j : ℝ) ≤ 2 + density G P d i * (d:ℝ)^2 / r
  discrepancy : ∀ i, P.opposite i ≠ i →
    (∀ j, |(delta) i j| ≤ 2) ∧ (∑ j, |(delta) i j|) ≤ r ∧
      |∑ j, (delta) i j| ≤ 20*η*d + 2*(d:ℝ)^((9:ℝ)/10)

theorem paired_balance {D : Type} {H : Graph (G.PadVertex P N d) D}
    (A : H.Painting (Fin r)) (F : PairedParts (G.PadVertex P N d))
    (parts : ∀ i, P.opposite i ≠ i → ((P.part i).map Function.Embedding.inl) ∈ F.parts ∧ F.mate (((P.part i).map Function.Embedding.inl)) = ((P.part (P.opposite i)).map Function.Embedding.inl))
    (good : F.Balanced A)
    (agree : ∀ i, P.opposite i ≠ i → ∀ j, (hPart) i j = A.coverage (((P.part i).map Function.Embedding.inl)) j)
    (tot : ∀ i, P.opposite i ≠ i →
      (∑ j, (hPart) i j) = ∑ j, boundaryCount G P Q C J U i j)
    (cap : ∀ i, (∑ j, boundaryCount G P Q C J U i j) ≤ G.partLoad P i)
    (counts : Counts G P Q C J U γ η) (dp : 0 < d) (half : d ≤ 2*r)
    (scale : BalanceScale N d γ η) : PairedBalance G P Q C J L η := by
  constructor
  · intro i hi j
    rw [← density_eq G P dp]
    refine within_mean _ ?_ _ ((tot i hi).trans_le (cap i)) j
    intro k t
    rw [agree i hi,agree i hi]
    exact good.1 _ (parts i hi).1 k t
  intro i hi
  have other : P.opposite (P.opposite i) ≠ P.opposite i := by
    rw [P.inv]
    exact Ne.symm hi
  have same (a) (ha : P.opposite a ≠ a) :
      (∑ j, ((hPart) a j : ℝ)) = ∑ j, (boundaryCount G P Q C J U a j : ℝ) := by
    exact_mod_cast tot a ha
  have final : |∑ j, (delta) i j| ≤ 20*η*d + 2*(d:ℝ)^((9:ℝ)/10) := by
    have le := counts.pair i hi
    simp only [signedCount,sum_sub_distrib] at le ⊢
    rw [same i hi,same _ other]
    exact le
  have half' : (d:ℝ) ≤ 2*r := by exact_mod_cast half
  have small := final.trans_lt (scale.small.trans_le (show (d:ℝ)/2 ≤ r by linarith only [half']))
  have bound (j) : (hPart) (P.opposite i) j ≤ (P.part (P.opposite i)).card := by
    rw [agree _ other]
    exact (card_filter_le _ _).trans_eq (card_map _)
  have interval := signed_range ((hPart) i) ((hPart) (P.opposite i))
    (P.part i).card _ bound (by
      intro k t
      simp only [agree i hi,agree _ other]
      have h := good.2 _ (parts i hi).1 k t
      rw [(parts i hi).2] at h
      exact h) small
  exact ⟨interval.1,interval.2,final⟩

end
end MultiTotal.Stage
