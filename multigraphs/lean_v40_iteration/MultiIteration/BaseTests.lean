import MultiIteration.Parts
import MultiIteration.Regular
import MultiTransition.LocalLoad
import MultiTransition.CutTests

/-! The tests fixed before directed erasures combine regular sets,
the two shores of each group, local stars and cuts of joined groups. -/

namespace MultiTotal.Iteration

open Finset Division Division.Frame Transition
open scoped Classical
noncomputable section

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]
    {L Z : I → Finset V} {H : Finset (Finset V)} {a j N : ℕ}

theorem base_tests (T : Frame P C) (A : Finset E) (h : Regular P L Z H T.D N a)
    (exp : 6*j*j+j+10 ≤ a) (pd : p ≤ T.D) (_jd : j ≤ T.D)
    (np : 0 < N) (big : 2 ≤ T.D) (sz : T.n = N*T.D)
    (mult : ∀ x ∈ P.X, ∀ y ∈ P.X, (G.bundle x y).card ≤ T.μ)
    (bound : ∀ i, ((T.layer T.A T.D).B i).card ≤ T.D)
    (cap : ∀ x, (G.star A x).card ≤ T.D)
    (cuts : (∀ x, ((cutTests P A j).filter fun R => x ∈ Rounding.scope G R).card ≤
        T.D^(6*j*j+j+10)) ∧ ∀ R ∈ cutTests P A j, R.card ≤ T.D^(6*j*j+j+10)) :
    T.Tests (a+4) N (withParts P H) (localTests P A) (cutTests P A j) ∧
    Stars P A (localTests P A) ∧
    ∀ B : Finset J, B.Nonempty → B.card ≤ j → Joined P B → boundary P A B ∈ cutTests P A j := by
  obtain ⟨star,stars,size,readers⟩ := local_tests P A cap big pd
  have grow (u : ℕ) (hu : u ≤ a+4) : T.D^u ≤ T.D^(a+4) :=
    Nat.pow_le_pow_right (by omega) hu
  have pay := grow (6*j*j+j+10) (by omega)
  exact ⟨⟨mult,withParts_small T H np h.sets bound,withParts_kind T H sz h.sets,
    fun x => (withParts_few T H big h.few x).trans (grow _ (by omega)),stars,size,
    fun x => (readers x).trans (grow _ (by omega)),
    fun x => (cuts.1 x).trans pay,fun R hr => (cuts.2 R hr).trans pay⟩,
    star,cutTests_mem P A j⟩

end
end MultiTotal.Iteration
