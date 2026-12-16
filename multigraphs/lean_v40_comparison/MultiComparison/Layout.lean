import MultiComparison.Original

/-! Initial host data. The edge trace in each copy must also
account for every exterior edge, to transfer upper bounds on
induced counts as well as lower bounds on cuts. -/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer
open scoped Classical
noncomputable section

variable {V E J C U B : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    [Fintype U] (H : Graph U B)

variable {T H} {c : C} {I : Finset J} {X : Finset V}
    [Fintype B] [DecidableRel H.underlying.Adj]
    {d n N m : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ}
    [Fintype E] [Fintype J] {j : ℕ} {b η : ℝ}
    {Y : H.Extraction T.D n N m α r a β γ} {L : Y.later.Tests}


structure Layout (T : Frame P C) (Y : H.Extraction T.D n N m α r a β γ) (L : Y.later.Tests)
    (η θ : ℝ) : Prop where
  trace : ∀ c : C, ∃ Z : T.Trace H c, Z.Parts Y L ∧
    ∀ e ∈ T.A, G.a e ∈ P.X \ T.pad → G.b e ∈ P.X \ T.pad → T.tag (G.a e) = c →
      ∃ q, Z.name q = e
  up : ∀ i, (T.size i:ℝ) ≤ 1.06*T.D
  size : ∀ i, (T.D:ℝ) / (2 * T.μ) ≤ T.size i
  parity : ∀ i, ((T.layer T.A T.D).B i).card % 2 = T.size i % 2
  total : ∀ i, (∑ x ∈ (T.layer T.A T.D).B i, ((G.star T.A x).card:ℝ)) ≤ 2*η*T.D^2
  light : ∀ I : Finset J, I.card ≤ 4*T.μ → ∀ x ∈ P.X, x ∉ T.pad →
    links G T.A x ((T.layer T.A T.D).reps I) ≤ 0.75*T.D
  regular : ∀ x ∈ P.X ∪ P.W, (G.star T.A x).card = T.D
  legal : T.Legal T.A
  heavy : ∀ x ∈ P.W, 0.75 ≤ (P.count T.A (.reps x):ℝ)/T.D
  home : ∀ i, ∀ x ∈ assigned P i, 3*(T.D:ℝ) ≤ 16*(T.μ:ℝ)*P.count T.A (.group x i)
  pad : T.pad ⊆ P.X
  ends : ∀ e ∈ T.virtual, G.a e ∈ T.pad ∧ G.b e ∈ T.pad
  saved : ∀ x ∈ P.W, 3/(32*(T.μ:ℝ)) ≤ ((P.bag T.A x).card:ℝ)/T.D
  inside : ∀ S ⊆ T.pad, S.card ≤ T.n →
    2*((G.inside S ∩ (T.A ∩ T.virtual)).card:ℝ) ≤ 0.05*T.D*S.card
  other : ∀ x ∈ T.pad, ((G.star (T.A \ T.virtual) x).card:ℝ) ≤ (T.D:ℝ)/(100*T.μ)
  real : ∀ e ∈ T.A, P.realEdge e
  same : ∀ i, ∀ x ∈ (T.layer T.A T.D).B i, ∀ y ∈ (T.layer T.A T.D).B i, T.tag x = T.tag y
  left : ∀ i, 10000*T.μ ≤ (part P i true).card
  right : ∀ i, (part P i false).Nonempty → 10000*T.μ ≤ (part P i false).card
  ratio : ∀ i, (part P i false).Nonempty →
    (0.999:ℝ) * (max (part P i true).card (part P i false).card:ℕ) ≤
      (min (part P i true).card (part P i false).card:ℕ)
  rep : ∀ x, x ∉ P.X → x ∉ P.W → ((G.star T.A x).card:ℝ) ≤ 8*θ*T.D
  diff : ∀ i, (part P i false).Nonempty →
    ((part P i true).card:ℝ) - (part P i false).card = P.signed T.A i / T.D

variable {θ : ℝ}

omit [Fintype J] in
theorem Layout.geometry (h : T.Layout Y L η θ) (bound : T.n ≤ N*T.D)
    (high : 11*(j:ℝ)*T.μ*η*T.D ≤ T.h)
    (cap : 13*(j:ℝ)*T.μ*η*T.D ≤ T.cap)
    (low : (T.μ:ℝ)*T.h ≤ 0.01*T.D)
    (wide : T.wide * T.μ ≤ β * (0.001*T.D))
    (few : γ * T.μ ≤ 0.004) : T.Geometry Y L j η :=
  ⟨fun c => (h.trace c).imp fun _ hz => hz.1,h.size,h.parity,h.total,h.light,bound,
    high,cap,low,wide,few⟩

end
end MultiTotal.Division.Frame
