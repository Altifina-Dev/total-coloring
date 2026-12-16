import MultiTotalNext.ProtectHost

/-!
# Pruning after replacement on the padded host

Group all receipts at undersized vertices by block. Only receipts at
these vertices count, so a block may also contain auxiliary vertices.
The pruning data retain the block and vertex classes for the later
incidence estimates.
-/

namespace MultiTotal.Protect.Replacements

open Finset TotalColoring.Split TotalColoring.Restore
open scoped Classical
noncomputable section

variable {V E I U : Type} [Fintype V] {G : Graph V E} {W R F : Finset E}
    {H L : Finset V} {A : ↥H → Finset E} {k d N : ℕ} {f : V → ℕ} {β z η : ℝ}

theorem receipt_budget (S : I → Finset V) (block : V → U) {c : ℝ}
    (budget : ∀ i, ∑ x ∈ S i, (receipts G H L A x : ℝ) ≤ c)
    (together : ∀ x ∈ L, ∃ i, ∀ y ∈ L, block y = block x → y ∈ S i)
    (x : V) (hx : x ∈ L) :
    (load (receipts G H L A) block (block x) : ℝ) ≤ c := by
  obtain ⟨i, hi⟩ := together x hx
  let T := univ.filter fun y => block y = block x
  have sub : T ∩ L ⊆ S i := by
    intro y hy
    obtain ⟨ht, hl⟩ := mem_inter.mp hy
    exact hi y hl (mem_filter.mp ht).2
  have eq : ∑ y ∈ T ∩ L, (receipts G H L A y : ℝ) =
      ∑ y ∈ T, (receipts G H L A y : ℝ) := by
    apply sum_subset inter_subset_left
    intro y hy hyl
    have out : y ∉ L := fun hl => hyl (mem_inter.mpr ⟨hy, hl⟩)
    simp [receipts, out]
  unfold load
  rw [Nat.cast_sum, ← eq]
  exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)).trans (budget i)

variable [Fintype E] [Fintype U] [NeZero d]

theorem prune_apply (a : Replacements G W R F H L A)
    (S : I → Finset V) (block : V → U) (short : Finset V) (Z : Finset E)
    (reg : ∀ x, (G.star W x).card = k) (kd : k ≤ d) (mu : G.mu ≤ 2)
    (charge : ∀ x, (G.star F x).card ≤ f x)
    (single : ∀ x, (f x : ℝ) ≤ 2 * (Real.log d) ^ 2)
    (arrive : ∀ x, (receipts G H L A x : ℝ) ≤ 64 * ((Real.log d)^2 / z))
    (budget : ∀ i, ∑ x ∈ S i, (receipts G H L A x : ℝ) ≤ (24 * η * d + 9 * err d) / z)
    (zp : 0 < z) (zl : z ≤ 1) (logs : 6 ≤ (Real.log d)^2)
    (small : 200 * ((Real.log d)^2 / z) ≤ β * k / 6)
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
  have loss (x) : lost G W F x ≤ f x :=
    (card_le_card (show G.star (W ∩ F) x ⊆ G.star F x from
      filter_subset_filter _ inter_subset_right)).trans (charge x)
  have many (x) (hx : x ∈ L) :
      load (receipts G H L A) block (block x) ≤ (G.star Z x).card :=
    Nat.cast_le.mp ((receipt_budget S block budget together x hx).trans (degree x hx))
  have ratio : (Real.log d)^2 ≤ (Real.log d)^2 / z := by
    rw [le_div_iff₀ zp]
    simpa using mul_le_mul_of_nonneg_left zl (sq_nonneg (Real.log d))
  have up : 1 ≤ 2 * ((Real.log d)^2 / z) := by linarith only [ratio, logs]
  have fx (x) : (f x : ℝ) ≤ 2 * ((Real.log d)^2 / z) :=
    (single x).trans (mul_le_mul_of_nonneg_left ratio (by norm_num))
  let P := a.pruning block short Z reg loss untouched keep target simple many
  exact ⟨P, rfl, rfl, rfl, rfl, a.restore P reg kd mu loss up fx arrive small gap⟩

end
end MultiTotal.Protect.Replacements
