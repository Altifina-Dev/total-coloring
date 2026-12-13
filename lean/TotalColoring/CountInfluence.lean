import TotalColoring.CountInfluenceWalk

/-! Bound squared changes by pairs of live routes meeting at the changed
coordinate. Traverse the second route backwards. Its initial weight can
be replaced by the common upper bound. Only the first weight remains
in the sum over starting vertices. -/

namespace TotalColoring.Selection.RouteCount

open Finset
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P]

theorem influence_sq (adj mask reverse : Row P) (live : P → Prop)
    (n : ℕ) (w g : P → ℝ) {u : ℝ}
    (symm : ∀ i j, j ∈ adj i → i ∈ adj j)
    (rev : ∀ q t, t ∈ mask q ↔ q ∈ reverse t)
    (nn : ∀ q, 0 ≤ w q) (cap : ∀ q, w q ≤ u)
    (change : ∀ p, |g p| ≤ ∑ q,
      if live q ∧ ∃ t ∈ mask q, Link adj live n t p then w q else 0) :
    ∑ p, (g p) ^ 2 ≤ u * starts live (mask ::
      (List.replicate n (fun v => insert v (adj v)) ++
       List.replicate n (fun v => insert v (adj v)) ++ [reverse])) w := by
  let A : List (Row P) := List.replicate n (fun v => insert v (adj v))
  let L := mask :: A
  let T := A ++ [reverse]
  let hit (q p : P) := live q ∧ ∃ t ∈ mask q, Link adj live n t p
  let cost (q p : P) := if hit q p then w q else 0
  have out (q p : P) (h : hit q p) : follows live L q p := by
    obtain ⟨_, t, ht, link⟩ := h
    have tail : follows live [] p p := by rw [follows]
    have path := follows_link link tail
    rw [List.append_nil] at path
    exact ⟨t, ht, link.source, path⟩
  have back (q p : P) (h : hit q p) : follows live T p q := by
    obtain ⟨hq, t, ht, link⟩ := h
    have tail : follows live [reverse] t q := by
      rw [follows]
      exact ⟨q, (rev q t).mp ht, hq, by rw [follows]⟩
    exact follows_link (link.reverse symm) tail
  have one (p : P) : |g p| ≤ ∑ q, cost q p := change p
  have two (p : P) : |g p| ≤ u * walk live T p := by
    have hu := (nn p).trans (cap p)
    have bound := endpoints_le_walk live T [] p
    rw [List.append_nil] at bound
    refine (one p).trans (le_trans ?_ (mul_le_mul_of_nonneg_left bound hu))
    rw [mul_sum]
    apply sum_le_sum
    intro q _
    by_cases h : hit q p
    · simp only [cost, h, back q p h, ite_true, walk, mul_one]
      exact cap q
    · simp only [cost, h, ite_false]
      exact mul_nonneg hu (by split <;> first | exact walk_nn _ _ _ | exact le_rfl)
  have column (q : P) : (∑ p, cost q p * (u * walk live T p)) ≤
      u * (if live q then w q * walk live (L ++ T) q else 0) := by
    by_cases hq : live q
    · rw [ite_eq_left hq]
      have hu := (nn q).trans (cap q)
      have bound := endpoints_le_walk live L T q
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left bound (nn q)) hu)
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro p _
      by_cases h : hit q p
      · simp only [cost, h, out q p h, ite_true]
        exact (mul_left_comm _ _ _).le
      · simp only [cost, h, ite_false, zero_mul]
        exact mul_nonneg hu (mul_nonneg (nn q)
          (by split <;> first | exact walk_nn _ _ _ | exact le_rfl))
    · simp [cost, hit, hq]
  calc
    _ ≤ ∑ p, (∑ q, cost q p) * (u * walk live T p) := by
      apply sum_le_sum
      intro p _
      rw [← sq_abs, sq]
      exact mul_le_mul (one p) (two p) (abs_nonneg _) ((abs_nonneg _).trans (one p))
    _ ≤ u * starts live (L ++ T) w := by
      simp_rw [sum_mul]
      rw [sum_comm, starts, mul_sum]
      exact sum_le_sum fun q _ => column q
    _ = _ := by simp only [L, T, A, List.cons_append, List.append_assoc]

end
end TotalColoring.Selection.RouteCount
