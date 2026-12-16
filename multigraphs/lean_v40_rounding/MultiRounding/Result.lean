import MultiRounding.Pick

/-! The numerical bounds in Lemma 14.5. Every test uses the same
family of named matchings. The bound for a cut is simultaneous in
every valid comparison parameter, even if different cells yield
the same edge set. -/

namespace MultiTotal.Rounding

open Finset TotalColoring TotalColoring.Round TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C]
  [DecidableEq V] [DecidableEq E] [DecidableEq C] {d p μ N : ℕ}

structure Rounded (G : Graph V E) (F : C → Finset E) (w : C → E → ℝ) (b : C → V → ℝ)
    (X : Finset V) (T : Finset (Finset V)) (W U : Finset (Finset E))
    (d N : ℕ) (M : C → Finset E) : Prop where
  good : ∀ c, M c ⊆ F c ∧ G.Matching (M c)
  miss : ∀ S ∈ T, |(∑ c, losses (G.view (M c)) S) - goal b S| ≤ 17 * err d
  use : ∀ R ∈ W, |usage M R - target w R| ≤ 17 * err d
  induced : ∀ S ⊆ X, S.card ≤ N * d →
    |((G.inside S ∩ univ.biUnion M).card:ℝ) - target w (G.inside S)| ≤
      7 * Real.sqrt N * eighth d * S.card
  cut : ∀ R ∈ U, ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t →
    (∀ c, ((F c ∩ R).card:ℝ) ≤ 2 * k * (1+t)) →
      |usage M R - target w R| ≤ 44 * k * (1+t) * err d
  signed : ∀ L ∈ T, ∀ R ∈ T, ∀ A : Finset E, Disjoint L R →
    (∀ e ∈ A, (G.a e ∈ L ∧ G.b e ∈ R) ∨ (G.a e ∈ R ∧ G.b e ∈ L) ∨
      (G.a e ∉ L ∪ R ∧ G.b e ∉ L ∪ R)) →
    |signedUsage G M L R A - signedTarget G w L R A| ≤ 34 * err d

theorem PickAt.round (h : PickAt d p μ N)
    (G : Graph V E) (F : C → Finset E) (w : C → E → ℝ) (b : C → V → ℝ)
    (X : Finset V) (T : Finset (Finset V)) (W U : Finset (Finset E))
    (count : Fintype.card C ≤ d) (disj : Pairwise fun i j => Disjoint (F i) (F j))
    (mult : ∀ x ∈ X, ∀ y ∈ X, (G.bundle x y).card ≤ μ)
    (laws : ∀ c, Law G (F c) (w c) (b c))
    (small : ∀ S ∈ T, S.card ≤ 1001 * (N*d))
    (bound : ∀ S ∈ T, goal b S ≤ 1001 * d)
    (few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d^p)
    (stars : ∀ R ∈ W, ∃ x, ∀ e ∈ R, G.Inc x e)
    (size : ∀ R ∈ W, R.card ≤ d)
    (readers : ∀ x, (W.filter fun R => x ∈ scope G R).card ≤ d^p)
    (more : ∀ x, (U.filter fun R => x ∈ scope G R).card ≤ d^p)
    (limit : ∀ R ∈ U, R.card ≤ d^p) :
    ∃ M, Rounded G F w b X T W U d N M := by
  obtain ⟨M,ok,miss,used,cuts,vol⟩ :=
    h G F w b X T W U count disj mult laws small bound few stars size readers more limit
  refine ⟨M,ok,miss,used,vol,?_,?_⟩
  · intro R hr k t ht cap
    apply (cuts R hr (2*k*(1+t)) (by positivity) cap).trans
    have slack : 0 ≤ 10 * (k:ℝ) * (1+t) * err d := by unfold err; positivity
    linarith only [slack]
  · intro L hl R hr A sep opp
    rw [signed_gap G F w b M L R A opp sep laws (fun c => (ok c).2)]
    have l := abs_le.mp (miss L hl)
    have r := abs_le.mp (miss R hr)
    apply abs_le.mpr
    constructor <;> linarith only [l.1,l.2,r.1,r.2]

end
end MultiTotal.Rounding
