import MultiTotalNext.ProtectCharges

/-! The first selection in Lemma 7.6, with weighted vertex tests. -/

namespace MultiTotal.Protect

open Finset Graph
open scoped Classical
noncomputable section

theorem choose_fees (p : ℕ) (C : ℝ) (cp : 1 ≤ C) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀,
      ∀ {V E I J : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq J]
        (G : Graph V E) (S : I → Finset V), (∀ v, G.deg v = d) → G.mu ≤ 2 →
        (∀ i, 49/100*(d:ℝ) ≤ (S i).card) →
        ∀ (tests : Finset J) (touch : J → Finset I) (w : J → V → ℝ)
          (sing : J → Prop) (m : J → ℝ),
        (∀ j ∈ tests, (touch j).card ≤ d^p) →
        (∀ i, (tests.filter fun j => i ∈ touch j).card ≤ d^p) →
        (∀ j ∈ tests, reads G (fun i => G.boundary (S i)) (w j) (touch j)) →
        (∀ j ∈ tests, ∀ x, 0 ≤ w j x ∧ w j x ≤ 1) →
        (∀ j ∈ tests, (3/(d:ℝ)) * (∑ x, w j x * fees G (fun i => G.boundary (S i)) x) ≤ m j) →
        (∀ j ∈ tests, m j ≤ if sing j then 6 else C*d) →
        ∃ L : I → Finset E, (∀ i, L i ⊆ G.boundary (S i) ∧ (L i).card = quota d (S i)) ∧
          (∀ W : Finset E, ∀ x, lost G W (univ.biUnion L) x ≤ fees G L x) ∧
          ∀ j ∈ tests, ∑ x, w j x * fees G L x ≤ m j + error d (sing j) := by
  obtain ⟨D,go⟩ := choose p C cp
  refine ⟨D,?_⟩
  intro d hd V E I J _ _ _ _ G S reg mult size tests touch w sing m count affected read wt avg cap
  have coeff (j : J) (hj : j ∈ tests) (e : E) :
      0 ≤ ends G (w j) e ∧ ends G (w j) e ≤ 2 := by
    obtain ⟨lo,hi⟩ := wt j hj (G.a e)
    obtain ⟨lo',hi'⟩ := wt j hj (G.b e)
    unfold ends
    constructor <;> linarith
  obtain ⟨L,hL,ok⟩ := go d hd G S reg mult size tests touch
    (fun j _ => ends G (w j)) sing m count affected (fun j hj _ _ => coeff j hj)
    (fun j hj => by rw [tally _ _ _ _ (read j hj)]; exact avg j hj) cap
  refine ⟨L,hL,fun W => fees_bound G W L,fun j hj => ?_⟩
  have sub := reads_sub _ _ _ _ (read j hj) (T := L) (fun i => (hL i).1)
  rw [← tally _ _ _ _ sub]
  exact ok j hj

end
end MultiTotal.Protect
