import TotalColoring.ExtractionGrowth
import Overfull.ExpansionWalks

/-!
# Counting odd walks in the retained graph

The projection of a double cover identifies the two copies of a vertex,
but is injective on each individual neighborhood. We count walks directly
in the projected graph by its first-step recurrence. Thus a lower bound
propagates through one update without any loss at projection.
-/

namespace TotalColoring.Extraction

open SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {X : Finset V}
  {a s : ℝ} {d : ℕ} {π : V → W}

/-- The projection preserves edges in the cell and separates neighbors. -/
structure Projection (G : SimpleGraph V) (X : Finset V) (H : SimpleGraph W) (π : V → W) : Prop where
  edge : ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → H.Adj (π x) (π y)
  local_inj : ∀ x y z, y ∈ X → z ∈ X → G.Adj x y → G.Adj x z → π y = π z → y = z

variable [DecidableRel G.Adj] [Fintype W] [DecidableEq W] [DecidableRel H.Adj]

theorem Projection.propagate (h : Projection G X H π)
    {S : Finset V} (sub : S ⊆ X) {x z : V} {n : ℕ} {m : ℝ} (pos : 0 ≤ m)
    (hx : x ∈ expand G X a S)
    (count : ∀ y ∈ S, m ≤ ((H.finsetWalkLength n (π y) (π z)).card : ℝ)) :
    a * m ≤ ((H.finsetWalkLength (n + 1) (π x) (π z)).card : ℝ) := by
  let A := S.filter (G.Adj x)
  obtain ⟨xin, high⟩ := mem_filter.mp hx
  have inj : Set.InjOn π (A : Set V) := by
    intro y hy w hw
    exact h.local_inj x y w (sub (mem_filter.mp hy).1) (sub (mem_filter.mp hw).1)
      (mem_filter.mp hy).2 (mem_filter.mp hw).2
  have card : a ≤ ((A.image π).card : ℝ) := by
    rw [card_image_of_injOn inj]
    exact high
  have into : A.image π ⊆ H.neighborFinset (π x) := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    obtain ⟨yin, adj⟩ := mem_filter.mp hy
    exact (H.mem_neighborFinset _ _).mpr (h.edge x xin y (sub yin) adj)
  rw [Overfull.Expansion.walk_count_rec, Nat.cast_sum]
  calc
    _ ≤ (A.image π).card * m := mul_le_mul_of_nonneg_right card pos
    _ = ∑ _u ∈ A.image π, m := by simp
    _ ≤ ∑ u ∈ A.image π, ((H.finsetWalkLength n u (π z)).card : ℝ) := by
      apply sum_le_sum
      intro u hu
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
      exact count y (mem_filter.mp hy).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg into fun _ _ _ => by positivity

omit [Fintype W] [DecidableEq W] [DecidableRel H.Adj] in
theorem expand_flips (side : V → Bool) (across : ∀ x y, G.Adj x y → side x = !side y)
    (ha : 0 < a) {S : Finset V} {bit : Bool} (one : ∀ y ∈ S, side y = bit)
    (x : V) (hx : x ∈ expand G X a S) : side x = !bit := by
  have pos : 0 < ((S.filter (G.Adj x)).card : ℝ) := ha.trans_le (mem_filter.mp hx).2
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (S.filter (G.Adj x)).card by exact_mod_cast pos)
  obtain ⟨yin, adj⟩ := mem_filter.mp hy
  rw [across x y adj, one y yin]

variable [Fintype V]

/-- After `k` pairs of updates every vertex in the opposite shore has
the claimed number of walks of length `2k+1` to the chosen end. -/
theorem WalkCell.walks (cell : WalkCell G X d s a) (proj : Projection G X H π)
    (side : V → Bool) (across : ∀ x y, G.Adj x y → side x = !side y)
    (k : ℕ) (time : (X.card : ℝ) ≤ k * (s * d / 4))
    {x z : V} (hx : x ∈ X) (hz : z ∈ X) (diff : side x ≠ side z) :
    a ^ (2 * k) ≤ ((H.finsetWalkLength (2 * k + 1) (π x) (π z)).card : ℝ) := by
  obtain ⟨B, sub, stable, large⟩ := cell.seed G hz
  have inside := sub.trans (filter_subset _ _)
  let R := iterate G X a B
  have contained (n : ℕ) : R n ⊆ X := by
    cases n
    · exact inside
    · exact filter_subset _ _
  have parity (n : ℕ) : ∀ y ∈ R n, side y = !side z := by
    induction n with
    | zero =>
      intro y hy
      exact across _ _ (mem_filter.mp (sub hy)).2.symm
    | succ n ih =>
      have first := expand_flips (X := X) side across cell.threshold ih
      have second := expand_flips (X := X) side across cell.threshold first
      rw [Bool.not_not] at second
      exact second
  have many (n : ℕ) : ∀ y ∈ R n,
      a ^ (2 * n) ≤ ((H.finsetWalkLength (2 * n + 1) (π y) (π z)).card : ℝ) := by
    induction n with
    | zero =>
      intro y hy
      have adj := proj.edge z hz y (inside hy) (mem_filter.mp (sub hy)).2
      have pos : 0 < (H.finsetWalkLength 1 (π y) (π z)).card :=
        card_pos.mpr ⟨adj.symm.toWalk, mem_finsetWalkLength_iff.mpr adj.symm.length_toWalk⟩
      simpa using (show (1 : ℝ) ≤ (H.finsetWalkLength 1 (π y) (π z)).card by exact_mod_cast pos)
    | succ n ih =>
      have first (y : V) (hy : y ∈ expand G X a (R n)) :=
        proj.propagate (contained n) (pow_nonneg cell.threshold.le (2 * n)) hy ih
      intro y hy
      have second := proj.propagate (show expand G X a (R n) ⊆ X from filter_subset _ _)
        (mul_nonneg cell.threshold.le (pow_nonneg cell.threshold.le (2 * n))) hy first
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, pow_succ, pow_succ]
      convert second using 1
      ac_rfl
  have all := cell.full G inside stable large k time
  have hx' : x ∈ reached G X a (R k) := all.symm ▸ hx
  rcases mem_union.mp hx' with yes | no
  · exact many k x yes
  · have eq := expand_flips side across cell.threshold (parity k) x no
    rw [Bool.not_not] at eq
    exact (diff eq).elim

end

end TotalColoring.Extraction
