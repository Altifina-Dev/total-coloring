import MultiMain.StageNames

/-!
# The next regular working graph

Apply the induced estimate to each copy before the joins. Each virtual
insertion costs at most one unit per incidence in twice the induced count.
The remaining deficits pay for the joins. The bound also keeps track of
all earlier non-original incidences, for use at the next erasure.
-/

namespace MultiTotal.Stage

open Finset TotalColoring.Split TotalColoring.Restore
open scoped Classical
noncomputable section

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq E]
    {G : Graph V E} {C K A D : Finset E} {X : Graph V F} {q : V → ℕ}
    {d N t p j l : ℕ} [NeZero d] {θ β γ : ℝ} {a : ℝ}

omit [NeZero d] [Fintype V] in
private theorem insertion (sub : C ⊆ A)
    (bound : ∀ S : Finset V, S.card ≤ N*d → 2 * Factor.count G A S ≤ a * S.card)
    (cost : ∀ x, (X.deg x : ℝ) ≤ 3 * err d) (S : Finset V) (hs : S.card ≤ N*d) :
    2 * (((repaired G C K X).inside S).card : ℝ) ≤ (a + 3 * err d) * S.card := by
  have kept : 2 * (((G.spanning (C \ K)).inside S).card : ℝ) ≤ a * S.card := by
    rw [Graph.spanning_inside]
    have mono : G.inside S ∩ (C \ K) ⊆ G.inside S ∩ A :=
      inter_subset_inter Subset.rfl (sdiff_subset.trans sub)
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card mono))
      (by norm_num : (0 : ℝ) ≤ 2)).trans (bound S hs)
  have extra : 2 * ((X.inside S).card : ℝ) ≤ 3 * err d * S.card := by
    calc
      _ ≤ ∑ v ∈ S, (X.deg v : ℝ) := by
        rw [← Nat.cast_sum, X.sum_inside, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        exact le_add_of_nonneg_right (by positivity)
      _ ≤ ∑ _v ∈ S, 3 * err d := sum_le_sum fun v _ => cost v
      _ = _ := by simp [mul_comm]
  rw [repaired, Graph.overlay_inside, Nat.cast_add, mul_add, add_mul]
  exact add_le_add kept extra

variable {T : Finset (Finset V)} {M : Fin (2^j) → Finset E} {Q : V → Finset E}
    (P : Plan d j N p β γ)

include P

theorem Plan.successor_gap (pick : Picked G A T d N j t (2^j) γ M)
    (limit : l * 2 ^ j ≤ d) (high : γ * d / 2 ≤ t) (reg : ∀ x, (G.star A x).card = t)
    (gap : Gap G A t (N*d) (margin d N β γ l)) (sub : C ⊆ A \ univ.biUnion M)
    (low : ∀ x, q x ≤ d) (cost : ∀ x, (X.deg x : ℝ) + q x ≤ 3 * err d) :
    Gap (successor G C K X q d) univ (t - 2 ^ j) (N*d) (margin d N β γ (l+1)) := by
  obtain ⟨_, nn, le⟩ := P.margins limit
  obtain ⟨k, kp, lo, fit, _, old⟩ := pick.remaining reg gap (Nat.mul_pos P.np P.w.dp) rfl
  let a := (1 - rate (N*d) k) * (1 - margin d N β γ l) * t +
    2 * rate (N*d) k * ((2 ^ j : ℕ) : ℝ) + 14 * vol d N
  have before (S : Finset V) (hs : S.card ≤ N*d) :
      2 * Factor.count G (A \ univ.biUnion M) S ≤ a * S.card := by
    simpa only [a, vol, mul_assoc] using old S hs
  have ci (x) : (X.deg x : ℝ) ≤ 3 * err d :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (cost x)
  have cj (x) : (q x : ℝ) ≤ 3 * err d :=
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (cost x)
  have budget := corrected P.w P.gp P.np P.big kp lo fit (target P.w P.gp P.slack high) nn le
  have eq : margin d N β γ (l + 1) = margin d N β γ l - drop d N γ := by
    unfold margin
    push_cast
    ring
  intro S hs
  rw [Factor.count, inter_univ, eq]
  apply ((repaired G C K X).restored_gap q low cj (insertion sub before ci) S hs).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold a
  linarith only [budget, show 0 ≤ err d by unfold err; positivity]

theorem Plan.advance (pick : Picked G A T d N j t (2^j) γ M)
    (limit : l * 2 ^ j ≤ d) (high : γ * d / 2 ≤ t) (td : t ≤ d)
    (reg : ∀ x, (G.star A x).card = t) (hm : G.mu ≤ 2)
    (gap : Gap G A t (N*d) (margin d N β γ l)) (singles : ∀ x, {x} ∈ T)
    (used : ∀ x, ((G.star (A \ D) x).card : ℝ) ≤ changes d l θ γ)
    (er : Erasure G (A \ univ.biUnion M) D (Round.missed G M) d Q)
    (b : Exchange G (erasedSet (A \ univ.biUnion M) Q) Q K X q) :
    let R := A \ univ.biUnion M
    let B := erasedSet R Q
    let H := successor G B K X q d
    let D' := originals B K D F q d
    (∀ x, (H.star univ x).card = t - 2 ^ j) ∧ H.mu ≤ 2 ∧
    Gap H univ (t - 2 ^ j) (N*d) (margin d N β γ (l+1)) ∧
    (∀ x, ((H.star (univ \ D') x).card : ℝ) ≤ changes d (l+1) θ γ) ∧
    (∀ x, ((G.star (R \ (B \ K)) x).card : ℝ) + X.deg x + q x ≤ 23 * err d) := by
  have eq := er.degrees (pick.degrees le_rfl reg)
  have small := (Nat.sub_le t (2^j)).trans td
  have low (x) : q x ≤ d := (Nat.le_add_left _ _).trans ((b.degree eq x).le.trans small)
  have cost := b.cost P.w.dp er.bound
  obtain ⟨rh, mh⟩ := b.regular small eq hm
  have four : 4 ≤ d := (by decide : 4 ≤ 37 ^ 8).trans P.big
  exact ⟨rh, mh, P.successor_gap pick limit high reg gap sdiff_subset low cost,
    originals_budget (sdiff_subset.trans sdiff_subset) low used cost,
    b.edits er rfl (pick.degrees le_rfl reg) (pick.singleton P.w P.np le_rfl singles) four⟩

end
end MultiTotal.Stage
