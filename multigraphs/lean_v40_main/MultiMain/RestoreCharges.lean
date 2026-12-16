import MultiMain.Restore
import MultiMain.RestoreChargesData
import MultiMain.Charges

/-! The incidence bounds on one original copy, in either parity.
For odd degree we apply the tests only to one horizontal layer at a
time. The degree and pruning identities still concern the full host. -/

namespace MultiTotal.Protect

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I B J U K : Type} [Fintype V] {G : Graph V E} {D : PadLayout G B}
    {H L : Finset V} {F : Finset E} {S : I → Finset V} {f : V → ℕ}
    {d N h : ℕ} [NeZero d] {θ θ₁ γ η β : ℝ} {Y : J → Finset V} {P : U → Finset V}
    {X : K → Finset V} {paired small : U → Prop}

theorem Restoration.bounds {W R : Finset E} {A : ↥H → Finset E}
    (r : Restoration D W R F H L S f d N h (θ*γ) η β A)
    (reg : ∀ x, (G.star W x).card = h)
    (layout : RestoreLayout D F H L S)
    (c : Conditions D H L f d N θ θ₁ η Y P X paired small)
    (zp : 0 < θ*γ) (en : 0 ≤ η) (es : η ≤ 1) (budget : (24*η*d + 9*err d)/(θ*γ) ≤ d) :
    Bounds r.q d N θ θ₁ γ η Y P X paired := by
  constructor
  · intro j
    exact r.neighborhood reg layout.together (Y j) (c.single j) (c.low j) (c.under j) zp en
  · intro i hi
    exact r.paired_pad reg (P i) (c.clear i (.inl hi)) (c.tight i (.inl hi))
  · intro i hi
    by_cases sm : small i
    · exact r.small_pad reg layout.together (P i) (c.same i sm) (c.tight i (.inr sm)) es budget
    · exact r.large_pad reg (P i) (c.clear i (.inr sm)) (c.loose i hi sm)
  · intro k
    exact r.exceptional (X k) (c.away k) (c.cap k)

theorem LayerRestoration.layer_bounds {W R : Finset (DoubleEdge V E)}
    {A : Bool → ↥H → Finset E}
    (r : LayerRestoration G D W R F H L S f d N h (θ*γ) η β A)
    (reg : ∀ x, ((doubleHost G).star W x).card = h)
    (layout : RestoreLayout D F H L S)
    (c : Conditions D H L f d N θ θ₁ η Y P X paired small)
    (zp : 0 < θ*γ) (en : 0 ≤ η) (es : η ≤ 1) (budget : (24*η*d + 9*err d)/(θ*γ) ≤ d)
    (i : Bool) :
    Bounds (fun x => r.q (x,i)) d N θ θ₁ γ η Y P X paired :=
  (Restoration.bounds r reg layout.doubled (c.layer i) zp en es budget).project

variable [Fintype E] [DecidableEq V] [DecidableEq E] {C : Type} {X' Z : C → Type}
    [∀ i, Fintype (X' i)] [∀ i, Fintype (Z i)] {τ : ℝ}

abbrev BoundedSplit (G : Graph V E) (emb : ∀ i, (X' i ⊕ Z i) ↪ V)
    (lab : V → E → PadClasses.Label τ) (N d j : ℕ) [NeZero d] (β : ℝ)
    (F : Finset E) (H L : Finset V) (S : I → Finset V) (f : V → ℕ)
    (θ θ₁ γ η : ℝ) (D : PadLayout G B) (Y : J → Finset V) (P : U → Finset V)
    (X : K → Finset V) (paired : U → Prop) : Prop :=
  RestoredUsing G emb lab N d j β F H L S f (θ*γ) η
    (fun W R h A => ∃ r : Restoration D W R F H L S f d N h (θ*γ) η β A,
      Bounds r.q d N θ θ₁ γ η Y P X paired)
    (fun W R h A => ∃ r : LayerRestoration G D W R F H L S f d N h (θ*γ) η β A,
      ∀ i, Bounds (fun x => r.q (x,i)) d N θ θ₁ γ η Y P X paired)

theorem RestoredSplit.with_bounds {emb : ∀ i, (X' i ⊕ Z i) ↪ V}
    {lab : V → E → PadClasses.Label τ} {j : ℕ}
    (s : RestoredSplit G emb lab N d j β F H L S f (θ*γ) η D)
    (layout : RestoreLayout D F H L S)
    (c : Conditions D H L f d N θ θ₁ η Y P X paired small)
    (zp : 0 < θ*γ) (en : 0 ≤ η) (es : η ≤ 1) (budget : (24*η*d + 9*err d)/(θ*γ) ≤ d) :
    BoundedSplit G emb lab N d j β F H L S f θ θ₁ γ η D Y P X paired :=
  s.filter (fun r => Bounds r.q d N θ θ₁ γ η Y P X paired)
    (fun r => ∀ i, Bounds (fun x => r.q (x,i)) d N θ θ₁ γ η Y P X paired)
    (fun r reg => r.bounds reg layout c zp en es budget)
    (fun r reg => LayerRestoration.layer_bounds r reg layout c zp en es budget)

end
end MultiTotal.Protect
