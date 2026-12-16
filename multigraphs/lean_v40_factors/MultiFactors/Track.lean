import MultiFactors.Frame

/-! Error envelopes relative to the original graph. Signed totals
are required only when the two sides are present. -/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer Factor
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    {F : Finset E} {k : ℕ}

structure Track (F : Finset E) (k j : ℕ) (b e : ℝ) : Prop where
  regular : ∀ x, x ∈ P.X ∨ x ∈ P.W → (G.star F x).card = k
  classes : ∀ x, x ∈ P.X ∨ x ∈ P.W → ∀ i,
    |(P.cl F x i:ℝ)/k - (P.cl T.A x i:ℝ)/T.D| ≤ e
  bags : ∀ x ∈ P.W, |((P.bag F x).card:ℝ)/k - ((P.bag T.A x).card:ℝ)/T.D| ≤ e
  degree : ∀ x, |((G.star F x).card:ℝ)/k - ((G.star T.A x).card:ℝ)/T.D| ≤ e
  reps : ∀ x, x ∈ P.X ∨ x ∈ P.W →
    |(P.count F (.reps x):ℝ)/k - (P.count T.A (.reps x):ℝ)/T.D| ≤ e
  group : ∀ x, x ∈ P.X ∨ x ∈ P.W → ∀ i,
    |(P.count F (.group x i):ℝ)/k - (P.count T.A (.group x i):ℝ)/T.D| ≤ e
  into : ∀ x, x ∈ P.X ∨ x ∈ P.W → ∀ i,
    |(P.count F (.into x i):ℝ)/k - (P.count T.A (.into x i):ℝ)/T.D| ≤ e
  signs : ∀ i, (part P i false).Nonempty →
    |P.signed F i/k - P.signed T.A i/T.D| ≤ b + e
  cuts : ∀ I : Finset J, I.card ≤ j →
    |P.wall F I/k - P.wall T.A I/T.D| ≤ I.card*b + e*(1 + P.wall T.A I/T.D)
  induced : ∀ S ⊆ P.X, S.card ≤ T.n →
    |TotalColoring.Split.mass F (inSet G S)/k - TotalColoring.Split.mass T.A (inSet G S)/T.D| ≤ e * S.card

variable {T} {A : Finset E} {d j : ℕ} {b e t : ℝ}

private theorem via {a x y u v : ℝ} (h : |a - x| ≤ u) (g : |x - y| ≤ v) :
    |a - y| ≤ u + v := (abs_sub_le a x y).trans (add_le_add h g)

theorem Track.refine (old : T.Track A d j b e)
    (div : P.Relative A F d k T.n j t) (tn : 0 ≤ t) :
    T.Track F k j b (e+t) := by
  refine ⟨div.regular,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx i
    rw [add_comm]
    exact via (div.classes x hx i) (old.classes x hx i)
  · intro x hx
    rw [add_comm]
    exact via (div.bags x hx) (old.bags x hx)
  · intro x
    rw [add_comm]
    exact via (div.degree x) (old.degree x)
  · intro x hx
    rw [add_comm]
    exact via (div.cells _) (old.reps x hx)
  · intro x hx i
    rw [add_comm]
    exact via (div.cells _) (old.group x hx i)
  · intro x hx i
    rw [add_comm]
    exact via (div.cells _) (old.into x hx i)
  · intro i hi
    apply (via (div.signs i) (old.signs i hi)).trans
    exact le_of_eq (by ring)
  · intro I hI
    apply (via (div.cuts I hI) (old.cuts I hI)).trans
    have nonneg : 0 ≤ P.wall T.A I / T.D := by unfold Plan.wall; positivity
    linarith only [mul_nonneg tn nonneg]
  · intro S hs ss
    apply (via (div.induced S hs ss) (old.induced S hs ss)).trans
    exact le_of_eq (by ring)

theorem initial (T : Frame P C) (reg : ∀ x, x ∈ P.X ∨ x ∈ P.W →
    (G.star T.A x).card = T.D) (j : ℕ) (bn : 0 ≤ b) (en : 0 ≤ e) :
    T.Track T.A T.D j b e := by
  refine ⟨reg,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;>
    simp only [sub_self,abs_zero] <;> try positivity
  unfold Plan.wall
  positivity

end
end MultiTotal.Division.Frame
