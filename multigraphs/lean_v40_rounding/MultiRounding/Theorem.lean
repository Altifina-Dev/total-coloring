import MultiRounding.Groups
import MultiRounding.Result

/-! Lemma 14.5. Place the distributions on one graph with distinct
auxiliary names, then round the tests simultaneously. -/

namespace MultiTotal.Rounding

open Finset Distribution
open scoped Classical
noncomputable section

theorem lemma_14_5 (p μ N : ℕ) (mp : 1 ≤ μ) (np : 0 < N) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V E I C : Type} [Fintype V] [Fintype E] [Fintype C]
      [DecidableEq V] [DecidableEq E] [DecidableEq C]
      (G : Graph V E) (P : C → Layer G I) (q : ∀ c, (P c).Law)
      [Fintype (Pooled G P q)] [DecidableEq (Pooled G P q)]
      (X : Finset V) (T : Finset (Finset V)) (W U : Finset (Finset (Pooled G P q))),
    Fintype.card C ≤ d → (Pairwise fun i j => Disjoint (P i).F (P j).F) →
    (∀ c, (P c).Base) → (∀ c, X ⊆ (P c).M) →
    (∀ x ∈ X, ∀ y ∈ X, (G.bundle x y).card ≤ μ) →
    (∀ S ∈ T, S.card ≤ 1001 * (N*d)) →
    (∀ S ∈ T, ∀ c, (S ⊆ (P c).M ∧ S.card ≤ 1001 * (P c).n) ∨ ∃ i, S ⊆ (P c).B i) →
    (∀ x, (T.filter fun S => x ∈ S).card ≤ d^p) →
    (∀ R ∈ W, ∃ x, ∀ e ∈ R, (pool G P q).Inc x e) →
    (∀ R ∈ W, R.card ≤ d) →
    (∀ x, (W.filter fun R => x ∈ scope (pool G P q) R).card ≤ d^p) →
    (∀ x, (U.filter fun R => x ∈ scope (pool G P q) R).card ≤ d^p) →
    (∀ R ∈ U, R.card ≤ d^p) →
    ∃ (w : C → Pooled G P q → ℝ) (M : C → Finset (Pooled G P q)),
      (∀ c e, w c (.inl e) = (P c).weight e) ∧
      (∀ c, Law (pool G P q) (available G P q c) (w c) (q c).m) ∧
      Pairwise (fun i j => Disjoint (M i) (M j)) ∧
      Rounded (pool G P q) (available G P q) w (fun c => (q c).m) X T W U d N M := by
  obtain ⟨D, ready⟩ := pick p μ N mp np
  refine ⟨D,?_⟩
  intro d hd V E I C _ _ _ _ _ _ G P q _ _ X T W U count disj base reg mult small
    kind few stars size readers more limit
  obtain ⟨w, agree, laws⟩ := pool_law G P q
  have separate := available_disjoint G P q disj
  obtain ⟨M,ok⟩ := PickAt.round (d := d) (p := p) (μ := μ) (N := N)
    (ready d hd) (pool G P q) (available G P q) w (fun c => (q c).m)
    X T W U count separate (pool_mult G P q base reg mult) laws small
    (fun S hs => group_budget G P q base count S (kind S hs)) few stars size readers more limit
  exact ⟨w,M,agree,laws,fun i j ne => (separate ne).mono (ok.good i).1 (ok.good j).1,ok⟩

end
end MultiTotal.Rounding
