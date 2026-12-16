import MultiMain.RestoreData
import MultiTotalNext.PruneTests

/-!
# Incidence tests after restoration

Only vertices in the undersized sets can contribute receipts. For a block
meeting one of these sets, its receipts are charged to a single budget.
For every other block they vanish. The label of a short vertex therefore
determines which estimates the pruning step needs on a test set.
-/

namespace MultiTotal.Protect.Restoration

open Finset Replacements TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I B : Type} [Fintype V] {G : Graph V E} {D : PadLayout G B}
    {W R F : Finset E} {H L : Finset V} {S : I → Finset V} {f : V → ℕ}
    {A : ↥H → Finset E} {d N h : ℕ} [NeZero d] {θ θ₁ z β γ η : ℝ}

theorem receipt_free (G : Graph V E) (H L : Finset V) (A : ↥H → Finset E)
    (block : V → B) (i : B) (away : ∀ y ∈ L, block y ≠ i) :
    load (receipts G H L A) block i = 0 := by
  apply sum_eq_zero
  intro y hy
  have out : y ∉ L := fun hl => away y hl (mem_filter.mp hy).2
  simp [receipts, out]

variable (r : Restoration D W R F H L S f d N h z η β A)

/-- A bound for the receipts of every block, allowing empty blocks and
labels also used on vertices outside the undersized sets. -/
theorem block_cost (together : ∀ x ∈ L, ∃ i, ∀ y ∈ L, D.block y = D.block x → y ∈ S i)
    (zp : 0 < z) (en : 0 ≤ η) (i : B) :
    (load (receipts G H L A) r.P.block i : ℝ) ≤ (24*η*d + 9*err d)/z := by
  rw [r.block]
  by_cases active : ∃ x ∈ L, D.block x = i
  · obtain ⟨x, hx, rfl⟩ := active
    exact receipt_budget S D.block r.paid.budget together x hx
  · have away : ∀ x ∈ L, D.block x ≠ i := fun x hx he => active ⟨x, hx, he⟩
    rw [receipt_free G H L A _ _ away, Nat.cast_zero]
    unfold err
    positivity

theorem block_clear (Y : Finset V)
    (clear : ∀ x ∈ Y, x ∈ D.short → ∀ y ∈ L, D.block y ≠ D.block x)
    (x : V) (hx : x ∈ Y) (hs : r.P.short x) :
    load (receipts G H L A) r.P.block (r.P.block x) = 0 := by
  rw [r.block]
  rw [r.short] at hs
  exact receipt_free G H L A _ _ (clear x hx hs)

theorem neighborhood (r : Restoration D W R F H L S f d N h (θ*γ) η β A)
    (reg : ∀ x, (G.star W x).card = h)
    (together : ∀ x ∈ L, ∃ i, ∀ y ∈ L, D.block y = D.block x → y ∈ S i)
    (Y : Finset V) (same : ∃ i, ∀ x ∈ Y, x ∈ D.short → D.block x = i)
    (low : ∑ x ∈ Y.filter (fun x => x ∉ H ∧ x ∉ L), (f x : ℝ) ≤ 4 * θ * d)
    (small : ∑ x ∈ Y.filter (fun x => x ∈ L), (f x : ℝ) ≤ 13 * θ₁ * d)
    (zp : 0 < θ*γ) (en : 0 ≤ η) :
    ∑ x ∈ Y, (r.q x : ℝ) ≤ (4 * θ + 13 * θ₁) * d +
      (24 * η * d + 10 * err d) / (θ * γ) := by
  refine r.pruned.neighborhood Y (receipts G H L A)
    (r.paid.moves.excess_load reg r.P.block) ?_ ?_ ?_ (r.block_cost together zp en) zp
  · rw [r.short, r.block]
    exact same
  · simpa only [r.high, r.undersized] using low
  · simpa only [r.undersized] using small

theorem small_pad_of_load (reg : ∀ x, (G.star W x).card = h)
    (Y : Finset V) (same : ∃ i, ∀ x ∈ Y, x ∈ D.short → D.block x = i)
    (cap : ∑ x ∈ Y, (f x : ℝ) ≤ 6 * η * d + err d) (es : η ≤ 1)
    (bound : ∀ i, load (receipts G H L A) D.block i ≤ d) :
    ∑ x ∈ Y, (r.q x : ℝ) ≤ 7 * ((N : ℝ) + 2) * d := by
  obtain ⟨i, hi⟩ := same
  refine r.pruned.ordinary Y (receipts G H L A) (NeZero.pos d) es
    (r.paid.moves.excess_load reg r.P.block) (.inr ⟨i, ?_, ?_, cap⟩)
  · rw [r.short, r.block]
    exact hi
  · rw [r.block]
    exact bound i

theorem small_pad (reg : ∀ x, (G.star W x).card = h)
    (together : ∀ x ∈ L, ∃ i, ∀ y ∈ L, D.block y = D.block x → y ∈ S i)
    (Y : Finset V) (same : ∃ i, ∀ x ∈ Y, x ∈ D.short → D.block x = i)
    (cap : ∑ x ∈ Y, (f x : ℝ) ≤ 6 * η * d + err d) (es : η ≤ 1)
    (budget : (24*η*d + 9*err d)/z ≤ d) :
    ∑ x ∈ Y, (r.q x : ℝ) ≤ 7 * ((N : ℝ) + 2) * d := by
  refine r.small_pad_of_load reg Y same cap es fun i => ?_
  by_cases active : ∃ x ∈ L, D.block x = i
  · obtain ⟨x, hx, rfl⟩ := active
    exact Nat.cast_le.mp ((receipt_budget S D.block r.paid.budget together x hx).trans budget)
  · have away : ∀ x ∈ L, D.block x ≠ i := fun x hx he => active ⟨x, hx, he⟩
    rw [receipt_free G H L A _ _ away]
    exact Nat.zero_le _

/-- It suffices to have the degree bound at vertices in the undersized
sets. No positivity or size constraint on the budget is used when these
sets are empty. -/
theorem small_pad_degree (reg : ∀ x, (G.star W x).card = h)
    (together : ∀ x ∈ L, ∃ i, ∀ y ∈ L, D.block y = D.block x → y ∈ S i)
    (Y : Finset V) (same : ∃ i, ∀ x ∈ Y, x ∈ D.short → D.block x = i)
    (cap : ∑ x ∈ Y, (f x : ℝ) ≤ 6 * η * d + err d) (es : η ≤ 1) (hd : h ≤ d)
    (degree : ∀ x ∈ L, (24*η*d + 9*err d)/z ≤ (G.star (W.filter D.virtualEdge) x).card) :
    ∑ x ∈ Y, (r.q x : ℝ) ≤ 7 * ((N : ℝ) + 2) * d := by
  rcases L.eq_empty_or_nonempty with empty | ⟨x, hx⟩
  · refine r.small_pad_of_load reg Y same cap es fun i => ?_
    have away : ∀ x ∈ L, D.block x ≠ i := by simp [empty]
    rw [receipt_free G H L A _ _ away]
    exact Nat.zero_le _
  · refine r.small_pad reg together Y same cap es ((degree x hx).trans (Nat.cast_le.mpr ?_))
    have sub : G.star (W.filter D.virtualEdge) x ⊆ G.star W x :=
      filter_subset_filter _ (filter_subset _ _)
    exact (card_le_card sub).trans ((reg x).le.trans hd)

theorem large_pad (reg : ∀ x, (G.star W x).card = h) (Y : Finset V)
    (clear : ∀ x ∈ Y, x ∈ D.short → ∀ y ∈ L, D.block y ≠ D.block x)
    (cap : ∑ x ∈ Y, (f x : ℝ) ≤ 7 * ((N : ℝ) + 2) * d) :
    ∑ x ∈ Y, (r.q x : ℝ) ≤ 7 * ((N : ℝ) + 2) * d :=
  (r.pruned.clear Y (receipts G H L A) (r.paid.moves.excess_load reg r.P.block)
    (r.block_clear Y clear)).trans cap

theorem paired_pad (reg : ∀ x, (G.star W x).card = h) (Y : Finset V)
    (clear : ∀ x ∈ Y, x ∈ D.short → ∀ y ∈ L, D.block y ≠ D.block x)
    (cap : ∑ x ∈ Y, (f x : ℝ) ≤ 6 * η * d + err d) :
    ∑ x ∈ Y, (r.q x : ℝ) ≤ 6 * η * d + err d :=
  r.pruned.bipartite Y (receipts G H L A) (r.paid.moves.excess_load reg r.P.block)
    (r.block_clear Y clear) cap

theorem exceptional (Y : Finset V) (away : ∀ x ∈ Y, x ∉ D.short)
    (cap : ∑ x ∈ Y, (f x : ℝ) ≤ 6 * Y.card + err d) :
    ∑ x ∈ Y, (r.q x : ℝ) ≤ 6 * Y.card + err d := by
  refine r.pruned.exceptional Y ?_ cap
  rw [r.short]
  exact away

end
end MultiTotal.Protect.Restoration
