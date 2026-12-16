import MultiWalk.EdgeCut
import MultiWalk.Rounded
import MultiWalk.Return

/-! The reserve cut and the return bound under the structural
hypotheses of Section 9. Inputs refer to a single choice of host,
edge sets, weights and paired cores. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype I] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable {G : Graph V E} {H Z K R : Finset E} {L O : Finset V}
    {Q : Matrix V V ℝ} {d : ℕ} {N k β α u w a b η : ℝ}

theorem paper_cut (h : Kernel Q) (W : Finset V)
    (A B : I → Finset V) (ab : ∀ i, Disjoint (A i) (B i))
    (dis : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j))
    (size : ∀ i, 0.99 * max ((A i).card : ℝ) (B i).card ≤ min ((A i).card : ℝ) (B i).card)
    (lower : ∀ i x, x ∈ A i → ∀ y, y ∈ B i →
      0.99 ≤ max ((A i).card : ℝ) (B i).card * Q x y)
    (p : CutData G H Z K R L O (fun i => A i ∪ B i) Q d N k β α u w a b)
    (cover : ∀ y ∈ W, y ∈ L ∨ ∃ i, y ∈ A i ∪ B i)
    (en : 0 ≤ η) (tiny : 2.5 * β ≤ 0.9 * N)
    (budget : 40 * N * η < k / 4)
    (large : ∀ i, 0.49 * (d : ℝ) ≤ (A i ∪ B i).card)
    (occupied : ∀ i, (((A i ∪ B i) ∩ W).card : ℝ) ≤ 6 * η * d)
    (U : Finset V) (small : (U.card : ℝ) ≤ N * d)
    (many : k * d ≤ ((U ∩ W).card : ℝ)) : β * d ≤ cut Q U := by
  by_contra! low
  have pay : 24 * N * η + 2.5 * β ≤ k / 2 := by
    linarith only [budget,p.bp,p.tiny]
  obtain ⟨T,ts,whole,active,bound⟩ :=
    rounded h W L A B ab dis size lower cover p.dp en tiny pay large occupied U small many low
  exact p.no_small T ts whole active bound

theorem return_of_cut_data (h : Kernel Q)
    (A B : I → Finset V) (ab : ∀ i, Disjoint (A i) (B i))
    (dis : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j))
    (size : ∀ i, 0.99 * max ((A i).card : ℝ) (B i).card ≤ min ((A i).card : ℝ) (B i).card)
    (lower : ∀ i x, x ∈ A i → ∀ y, y ∈ B i →
      0.99 ≤ max ((A i).card : ℝ) (B i).card * Q x y)
    (p : CutData G H Z K R L O (fun i => A i ∪ B i) Q d N k β α u w a b)
    (cover : ∀ y, y ∈ L ∨ ∃ i, y ∈ A i ∪ B i)
    (live : ∀ i, Disjoint (A i ∪ B i) L) (tiny : 2.5 * β ≤ 0.9 * N)
    (large : ∀ i, 0.49 * (d : ℝ) ≤ (A i ∪ B i).card)
    {γ l ε t : ℝ} (gp : 0 < γ) (lp : 0 < l) (tp : 0 < t) (en : 0 ≤ ε)
    (enough : 4 / t ≤ N)
    (budget : t + 2 * (100 / γ) ^ 2 * k + 600 * N * ε / γ ≤ 1 / l)
    (cap : ∀ i j, Q i j ≤ 100 / (γ * d))
    (x : V) (plain : ∀ i, ∑ y ∈ A i ∪ B i, Q x y ≤ ε) :
    (Q ^ (2 * duration γ ((t * β)^2 / (16 * N)))) x x ≤ 1 / (l * d) := by
  have occ (i) : (((A i ∪ B i) ∩ L).card : ℝ) ≤ 6 * (0 : ℝ) * d := by
    simp [disjoint_iff_inter_eq_empty.mp (live i)]
  have cuts := paper_cut h L A B ab dis size lower p (fun y _ => cover y) le_rfl tiny
    (by linarith only [p.bp,p.tiny]) large occ
  exact paper_return h L A B ab dis size lower cover p.dp p.bp gp lp tp en
    (by linarith only [p.bp,p.tiny]) enough budget large cap cuts x plain

end
end MultiTotal.Walk
