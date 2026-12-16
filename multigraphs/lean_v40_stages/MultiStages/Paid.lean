import MultiStages.ReserveEdits
import MultiStages.PruneApply
import MultiStages.FeeScale

/-! Common data for a split in one layer and the split on the doubled host. -/

namespace MultiTotal.Protect

open Finset Replacements TotalColoring.Split TotalColoring.Restore
open scoped Classical
noncomputable section

variable {V E I U : Type} {G : Graph V E} {W R F : Finset E}
    {H L : Finset V} {A : ↥H → Finset E} {S : I → Finset V}
    {k d N : ℕ} {f : V → ℕ} {θ θ₁ β γ z η a : ℝ}

structure Paid (G : Graph V E) (W R F : Finset E) (H L : Finset V) (S : I → Finset V)
    (f : V → ℕ) (d : ℕ) (z η : ℝ) (A : ↥H → Finset E) : Prop where
  moves : Replacements G W R F H L A
  charge : ∀ x, (G.star F x).card ≤ f x
  single : ∀ x, (f x:ℝ) ≤ 2*(Real.log d)^2
  arrive : ∀ x, (receipts G H L A x:ℝ) ≤ 64*((Real.log d)^2/z)
  budget : ∀ i, ∑ x ∈ S i, (receipts G H L A x:ℝ) ≤ (24*η*d+9*err d)/z

namespace Paid

variable (h : Paid G W R F H L S f d z η A)
include h

theorem edit (zp : 0 < z) (zs : z ≤ 1) :
    ReserveEdit G R F (incoming H A) H L ((Real.log d)^2/z) := by
  refine h.moves.edit h.charge ?_ h.arrive
  intro x
  refine (h.single x).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [le_div_iff₀ zp]
  simpa using mul_le_mul_of_nonneg_left zs (sq_nonneg (Real.log d))

variable [Fintype E]

theorem counts (scale : FeeScale d N θ θ₁ z β γ a) (zp : 0 < z) (zs : z ≤ 1)
    {B : Finset E} {σ : ℝ} (X : Finset V)
    (before : |Factor.count G R X - σ * Factor.count G B X| ≤ 23*err d*X.card) :
    |Factor.count G (R \ incoming H A) X - σ * Factor.count G B X| ≤ 24*err d*X.card :=
  reserve_counts (h.moves.names.trans sdiff_subset) (by positivity) scale.change
    (h.edit zp zs).cost X before

variable [Fintype V] [Fintype U] [NeZero d]

theorem regular (scale : FeeScale d N θ θ₁ z β γ a)
    (zp : 0 < z) (zs : z ≤ 1) (bp : 0 < β)
    (block : V → U) (short : Finset V) (Z : Finset E)
    (reg : ∀ x, (G.star W x).card = k) (kd : k ≤ d) (lower : γ*d ≤ k) (mu : G.mu ≤ 2)
    (gap : ∀ X : Finset V, X.card ≤ N * d →
      2 * (((G.spanning W).inside X).card : ℝ) ≤ (1 - β / 2) * k * X.card)
    (untouched : ∀ x ∈ short, x ∉ L ∧ lost G W F x = 0)
    (keep : Z ⊆ W \ F)
    (target : ∀ x ∈ L, ∀ e ∈ G.star Z x,
      G.other x e ∈ short ∧ G.other x e ∉ H ∧ block (G.other x e) = block x)
    (simple : ∀ x ∈ L, Set.InjOn (G.other x) ↑(G.star Z x))
    (together : ∀ x ∈ L, ∃ i, ∀ y ∈ L, block y = block x → y ∈ S i)
    (degree : ∀ x ∈ L, (24 * η * d + 9 * err d) / z ≤ (G.star Z x).card) :
    ∃ P : PruneData U G ((W \ F) ∪ incoming H A) Z k f,
      P.block = block ∧ P.short = (· ∈ short) ∧ P.high = (· ∈ H) ∧ P.undersized = (· ∈ L) ∧
      ∃ D' ⊆ Z, ∃ T : Finset V, ∃ q : V → ℕ,
      let Y := ((W \ F) ∪ incoming H A) \ D'
      let J := (G.spanning Y).restored (d := d) q
      P.Pruned D' T q ∧ Disjoint Y ((R \ incoming H A) ∪ F) ∧
        (∀ x, (edits G W Y q x : ℝ) ≤ 200 * ((Real.log d)^2 / z)) ∧
        (∀ v, J.deg v = k) ∧ J.mu ≤ 2 ∧
        ∀ X : Finset (Copies d × V), X.card ≤ N * d →
          2 * ((J.inside X).card : ℝ) ≤ (1 - β / 3) * k * X.card := by
  have small := scale.small.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lower bp.le) (by norm_num))
  exact h.moves.prune_apply S block short Z reg kd mu h.charge h.single h.arrive
    h.budget zp zs scale.logs small gap untouched keep target simple together degree

end Paid
end
end MultiTotal.Protect
