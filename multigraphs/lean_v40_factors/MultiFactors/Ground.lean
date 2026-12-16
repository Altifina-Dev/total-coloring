import MultiFactors.Frame

/-! Fixed estimates on a host and restrictions on the available
edge names. The restrictions are hereditary under taking factors. -/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer Factor
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    {F : Finset E} {k : ℕ}


variable [Fintype E]

structure Ground (j : ℕ) (b η : ℝ) : Prop where
  dp : 0 < T.D
  dn : T.D ≤ T.n
  mp : 0 < T.μ
  gp : 0 < T.g
  small : T.g ≤ 0.48
  en : 0 ≤ T.ε
  room : 2*T.ε ≤ T.g
  loss : 2*T.ε/T.g ≤ (T.layer T.A T.D).δ
  quant : 80*(T.μ:ℝ)*T.ε ≤ 1
  tiny : T.ε ≤ 0.01
  eta : 0 ≤ η
  bn : 0 ≤ b
  many : 4*T.μ ≤ j
  absolute : j*b ≤ T.a
  drift : j*T.ε ≤ T.l
  regular : ∀ x ∈ P.X ∪ P.W, (G.star T.A x).card = T.D
  mult : ∀ x ∈ P.X ∪ P.W, ∀ y ∈ P.X ∪ P.W, (G.bundle x y ∩ T.A).card ≤ T.μ
  gap : ∀ S ⊆ P.X, S.card ≤ T.n →
    2 * ((G.inside S ∩ T.A).card:ℝ) ≤ (1-2*T.g)*T.D*S.card
  heavy : ∀ x ∈ P.W, 0.75 ≤ (P.count T.A (.reps x):ℝ)/T.D
  home : ∀ i, ∀ x ∈ assigned P i, 3*(T.D:ℝ) ≤ 16*(T.μ:ℝ)*P.count T.A (.group x i)
  pad : T.pad ⊆ P.X
  ends : ∀ e ∈ T.virtual, G.a e ∈ T.pad ∧ G.b e ∈ T.pad
  large : ∀ x ∈ T.pad, 1-(T.layer T.A T.D).δ/2+1/T.n+T.ε ≤
    ((G.star (T.A ∩ T.virtual) x).card:ℝ)/T.D
  sparse : ∀ S ⊆ T.pad, S.card ≤ T.n →
    2*((G.inside S ∩ T.A).card:ℝ) ≤ (0.1-2*T.ε)*T.D*S.card
  real : ∀ e ∈ T.A, P.realEdge e
  same : ∀ i, ∀ x ∈ (T.layer T.A T.D).B i, ∀ y ∈ (T.layer T.A T.D).B i, T.tag x = T.tag y
  amt : ∀ i, 2 * (T.layer T.A T.D).δ ≤ (T.layer T.A T.D).mass i
  cap : ∀ i, (T.layer T.A T.D).mass i ≤ 2
  left : ∀ i, 10000*T.μ ≤ (part P i true).card
  right : ∀ i, (part P i false).Nonempty → 10000*T.μ ≤ (part P i false).card
  ratio : ∀ i, (part P i false).Nonempty →
    (0.999:ℝ) * (max (part P i true).card (part P i false).card:ℕ) ≤
      (min (part P i true).card (part P i false).card:ℕ)
  rep : ∀ x, x ∉ P.X → x ∉ P.W →
    ((G.star T.A x).card:ℝ)/T.D + T.ε ≤ min 0.005 ((T.layer T.A T.D).δ/2)
  diff : ∀ i, (part P i false).Nonempty →
    ((part P i true).card:ℝ) - (part P i false).card = P.signed T.A i / T.D
  imbalance : ∀ i, (part P i false).Nonempty → |P.signed T.A i / T.D| ≤ 2*η*T.D
  budget : ∀ i, b+T.ε+2*η ≤ (T.layer T.A T.D).mass i

structure Legal (F : Finset E) : Prop where
  tags : ∀ e ∈ F, P.realEdge e ↔ T.tag (G.a e) = T.tag (G.b e)
  mult : ∀ x ∈ P.X ∪ P.W, ∀ y ∈ P.X ∪ P.W, (G.bundle x y ∩ F).card ≤ T.μ
  virt : ∀ x ∈ T.pad, ∃ i, P.cl T.A x i = (G.star (T.A ∩ T.virtual) x).card ∧
    ∀ B ⊆ F, P.cl B x i = (G.star (B ∩ T.virtual) x).card
  art : ∀ x, x ∈ P.X ∨ x ∈ P.W → ∃ i, P.cl T.A x i = 0 ∧
    ∀ B ⊆ F, P.cl B x i = (G.star (B \ B.filter P.realEdge) x).card

variable {T}

omit [Fintype V] in
theorem Legal.mono {A : Finset E} (h : T.Legal A) (sub : F ⊆ A) : T.Legal F := by
  refine ⟨fun e he => h.tags e (sub he),?_,?_,?_⟩
  · intro x hx y hy
    exact (card_le_card (inter_subset_inter (Subset.refl _) sub)).trans (h.mult x hx y hy)
  · intro x hx
    obtain ⟨i,hi,ok⟩ := h.virt x hx
    exact ⟨i,hi,fun B hb => ok B (hb.trans sub)⟩
  · intro x hx
    obtain ⟨i,hi,ok⟩ := h.art x hx
    exact ⟨i,hi,fun B hb => ok B (hb.trans sub)⟩

end
end MultiTotal.Division.Frame
