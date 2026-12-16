import MultiRounding.Rank
import MultiRounding.Signed
import MultiTotalNext.Round

/-! Simultaneous test budgets for Lemma 14.5. Split a cut into
ranks within the colors. Each rank is tested at cost one. -/

namespace MultiTotal.Rounding

open Finset TotalColoring TotalColoring.Round TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype C] [Fintype E] [DecidableEq E] [DecidableEq V]
  {G : Graph V E} {F : C → Finset E} {w : C → E → ℝ} {b : C → V → ℝ}
  {T : Finset (Finset V)} {W U : Finset (Finset E)} {d p : ℕ}

omit [DecidableEq V] in
theorem Law.outside {F : Finset E} {w : E → ℝ} {b : V → ℝ}
    (law : Law G F w b) {e : E} (off : e ∉ F) : w e = 0 := by
  obtain ⟨prob, ⟨nn, _, eq⟩, good, _⟩ := law.dist
  rw [← eq e]
  apply sum_eq_zero
  intro M _
  split
  next mem =>
    exact le_antisymm (le_of_not_gt fun pos => off ((good M pos).1 mem)) (nn M)
  next => rfl

omit [DecidableEq V] in
theorem Law.le_one {F : Finset E} {w : E → ℝ} {b : V → ℝ}
    (law : Law G F w b) (x : V) : b x ≤ 1 := by
  obtain ⟨prob, ⟨nn, total, _⟩, _, miss⟩ := law.dist
  rw [← miss, ← total]
  apply sum_le_sum
  intro M _
  split
  · exact le_rfl
  · exact nn M

omit [Fintype E] in
theorem scalar_tests (G : Graph V E) (F : C → Finset E) (W U : Finset (Finset E))
    (three : 3 ≤ d) (disj : Pairwise fun i j => Disjoint (F i) (F j))
    (count : Fintype.card C ≤ d)
    (stars : ∀ R ∈ W, ∃ x, ∀ e ∈ R, G.Inc x e)
    (size : ∀ R ∈ W, R.card ≤ d)
    (few : ∀ x, (W.filter fun R => x ∈ scope G R).card ≤ d^p)
    (more : ∀ x, (U.filter fun R => x ∈ scope G R).card ≤ d^p)
    (limit : ∀ R ∈ U, R.card ≤ d^p) :
    ∃ B : Finset (Finset E), W ⊆ B ∧
      (∀ R ∈ B, 3 * (scope G R).card ≤ d^2) ∧
      (∀ x, (B.filter fun R => x ∈ scope G R).card ≤ d^(p+p+1)) ∧
      (∀ R ∈ B, ∀ c, ∀ A ⊆ F c, G.Matching A → (A ∩ R).card ≤ 1) ∧
      ∀ (M : C → Finset E) (w : C → E → ℝ), (∀ c, M c ⊆ F c) →
        (∀ c e, e ∉ F c → w c e = 0) →
        (∀ R ∈ B, |usage M R - target w R| ≤ 17 * err d) →
        ∀ R ∈ U, ∀ t : ℝ, 0 ≤ t → (∀ c, ((F c ∩ R).card:ℝ) ≤ t) →
          |usage M R - target w R| ≤ t * (17 * err d) := by
  let k (R : Finset E) := univ.sup fun c => (F c ∩ R).card
  have cap (R) (_ : R ∈ U) (c) : (F c ∩ R).card ≤ k R :=
    le_sup (f := fun i => (F i ∩ R).card) (mem_univ c)
  have bounded (R) (hr : R ∈ U) : k R ≤ d^p :=
    Finset.sup_le fun _ _ => (card_le_card inter_subset_right).trans (limit R hr)
  obtain ⟨Z, one, small, readers, control⟩ := rank_tests G F U k disj count more bounded cap
  refine ⟨W ∪ Z,subset_union_left,?_,?_,?_,?_⟩
  · intro R hr
    have le : R.card ≤ d := (mem_union.mp hr).elim (size R) (small R)
    rw [sq]
    exact Nat.mul_le_mul three (card_image_le.trans le)
  · intro x
    have a := (few x).trans (Nat.pow_le_pow_right (by omega : 0 < d)
      (by omega : p ≤ p+p))
    rw [filter_union,pow_succ]
    exact (card_union_le _ _).trans ((Nat.add_le_add a (readers x)).trans
      ((mul_two _).ge.trans (Nat.mul_le_mul_left _ (by omega))))
  · intro R hr c A sub hm
    rcases mem_union.mp hr with h | h
    · obtain ⟨x, hit⟩ := stars R h
      apply le_trans _ (hm x)
      refine card_le_card fun e he => ?_
      exact G.mem_star.mpr ⟨(mem_inter.mp he).1,hit _ (mem_inter.mp he).2⟩
    exact (card_le_card (inter_subset_inter sub (Subset.refl R))).trans (one R h c)
  · intro M w sub off ok R hr t tn high
    apply (control M w sub off _ (fun S hs => ok S (mem_union_right W hs)) R hr).trans
    apply mul_le_mul_of_nonneg_right _ (by unfold err; positivity)
    by_cases ne : (univ : Finset C).Nonempty
    · obtain ⟨c,_,best⟩ := exists_max_image univ (fun i => (F i ∩ R).card) ne
      have z : k R ≤ (F c ∩ R).card := Finset.sup_le best
      exact (Nat.cast_le.mpr z).trans (high c)
    · have z : k R = 0 := by unfold k; rw [not_nonempty_iff_eq_empty.mp ne]; rfl
      rwa [z,Nat.cast_zero]

end
end MultiTotal.Rounding
