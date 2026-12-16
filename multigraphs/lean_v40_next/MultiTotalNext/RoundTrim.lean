import MultiTotalNext.RoundOrient

/-!
# Trimming even regular spanning multigraphs

Find a permutation of the vertices supported by the oriented edges,
choose one actual edge name for each prescribed image, and remove this
two-factor. The row counts use all parallel copies in Hall's inequality.
-/

namespace MultiTotal.Factor

open Finset
open scoped Classical

variable {V E : Type} [DecidableEq E]

private theorem remove_one {A B : Finset E} (sub : B ⊆ A) {n : ℕ}
    (l : E → V) (x : V) (full : (row l A x).card = n + 1)
    (one : (row l B x).card = 1) : (row l (A \ B) x).card = n := by
  have eq := congrArg (fun U : Finset E => (row l U x).card) (union_sdiff_of_subset sub)
  unfold row at eq full one ⊢
  rw [filter_union, card_union_of_disjoint
    (sdiff_disjoint.symm.mono (filter_subset _ _) (filter_subset _ _)), full, one] at eq
  omega

variable [Fintype V] (l r : E → V)

omit [DecidableEq E] in
private theorem permutation (A : Finset E) {n : ℕ} (pos : 0 < n)
    (reg : ∀ x, (row l A x).card = n ∧ (row r A x).card = n) :
    ∃ f : Equiv.Perm V, ∀ x, ∃ e ∈ A, l e = x ∧ r e = f x := by
  let choices (x : V) := (row l A x).image r
  have hall (S : Finset V) : S.card ≤ (S.biUnion choices).card := by
    let T := S.biUnion choices
    have sub : (A.filter fun e => l e ∈ S) ⊆ A.filter fun e => r e ∈ T := by
      intro e he
      obtain ⟨ha, hx⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨ha, mem_biUnion.mpr ⟨l e, hx,
        mem_image.mpr ⟨e, mem_filter.mpr ⟨ha, rfl⟩, rfl⟩⟩⟩
    have count := card_le_card sub
    have eq (s : Finset V) (q : E → V) :
        (A.filter fun e => q e ∈ s).card = ∑ x ∈ s, (row q A x).card := by
      rw [← sum_card_fiberwise_eq_card_filter A s q]
      apply sum_congr rfl
      intro x _
      unfold row
      congr!
    rw [eq S l, eq T r] at count
    simp only [fun x => (reg x).1, fun x => (reg x).2, sum_const, smul_eq_mul] at count
    exact Nat.le_of_mul_le_mul_right count pos
  obtain ⟨f, inj, ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, rfl⟩), ?_⟩
  intro x
  obtain ⟨e, he, same⟩ := mem_image.mp (ok x)
  exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2, same⟩

theorem trim_rows (A : Finset E) {n t : ℕ}
    (reg : ∀ x, (row l A x).card = n ∧ (row r A x).card = n) (le : t ≤ n) :
    ∃ U ⊆ A, ∀ x, (row l U x).card = t ∧ (row r U x).card = t := by
  induction n generalizing A with
  | zero =>
    have eq : t = 0 := by omega
    subst t
    exact ⟨A, Subset.rfl, reg⟩
  | succ n ih =>
    by_cases same : t = n + 1
    · subst t
      exact ⟨A, Subset.rfl, reg⟩
    obtain ⟨f, hf⟩ := permutation l r A (Nat.succ_pos n) reg
    choose g hg hl hr using hf
    let B := univ.image g
    have sub : B ⊆ A := by
      intro e he
      obtain ⟨i, _, rfl⟩ := mem_image.mp he
      exact hg i
    have next (x : V) : (row l (A \ B) x).card = n ∧ (row r (A \ B) x).card = n := by
      have out : row l B x = {g x} := by
        ext e
        rw [row, mem_filter, mem_singleton]
        constructor
        · rintro ⟨he, hx⟩
          obtain ⟨i, _, rfl⟩ := mem_image.mp he
          exact congrArg g ((hl i).symm.trans hx)
        · rintro rfl
          exact ⟨mem_image_of_mem g (mem_univ _), hl x⟩
      have inc : row r B x = {g (f.symm x)} := by
        ext e
        rw [row, mem_filter, mem_singleton]
        constructor
        · rintro ⟨he, hx⟩
          obtain ⟨i, _, rfl⟩ := mem_image.mp he
          exact congrArg g (f.eq_symm_apply.mpr ((hr i).symm.trans hx))
        · rintro rfl
          exact ⟨mem_image_of_mem g (mem_univ _), (hr _).trans (f.apply_symm_apply x)⟩
      exact ⟨remove_one sub l x (reg x).1 (by rw [out, card_singleton]),
        remove_one sub r x (reg x).2 (by rw [inc, card_singleton])⟩
    obtain ⟨U, hu, good⟩ := ih (A \ B) next (by omega)
    exact ⟨U, hu.trans sdiff_subset, good⟩

theorem trim (G : Graph V E) {A : Finset E} {k m : ℕ}
    (reg : ∀ x, (G.star A x).card = k) (even : Even k) (low : Even m) (le : m ≤ k) :
    ∃ U ⊆ A, ∀ x, (G.star U x).card = m := by
  obtain ⟨a, b, join, out, inc⟩ := orient G reg even
  obtain ⟨U, sub, good⟩ := trim_rows a b A (fun x => ⟨out x, inc x⟩)
    (show m / 2 ≤ k / 2 by omega)
  refine ⟨U, sub, fun x => ?_⟩
  rw [row_add G join U, (good x).1, (good x).2, ← two_mul]
  exact Nat.mul_div_cancel' low.two_dvd

end MultiTotal.Factor
