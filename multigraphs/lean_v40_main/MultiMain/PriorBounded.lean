import MultiMain.Prior
import MultiMain.RestoreCharges

/-! Protection on specified reserve and working factors. The replacement
names are accessible in each layer of the prior split and refer to
the same restoration as the incidence bounds. -/

namespace MultiTotal.Protect.Prior

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E C I B J U K : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {X' Z : C → Type} [∀ i, Fintype (X' i)] [∀ i, Fintype (Z i)] {τ : ℝ}
    {G : Graph V E} {emb : ∀ i, (X' i ⊕ Z i) ↪ V} {lab : V → E → PadClasses.Label τ}
    {d N j : ℕ} [NeZero d] {β : ℝ} (s : Prior G emb lab N d j β)
    (F : Finset E) (H L : Finset V) (S : I → Finset V) (f : V → ℕ)
    (θ θ₁ γ η : ℝ) (D : PadLayout G B) (Y : J → Finset V) (P : U → Finset V)
    (X : K → Finset V) (paired : U → Prop)

def Realized (A : Bool → ↥H → Finset E) : Prop :=
  match s with
  | .even _ R W _ h _ _ =>
    (∀ i, A i = A false) ∧
    ∃ r : Restoration D W R F H L S f d N h (θ*γ) η β (A false),
      Bounds r.q d N θ θ₁ γ η Y P X paired
  | .odd _ _ _ _ R W _ h _ _ _ _ _ _ =>
    (∀ i, Paid G (layerPart W i) (layerPart R i) F H L S f d (θ*γ) η (A i)) ∧
    ∃ r : LayerRestoration G D W R F H L S f d N h (θ*γ) η β A,
      ∀ i, Bounds (fun x => r.q (x,i)) d N θ θ₁ γ η Y P X paired

def Bounded : Prop :=
  ∃ A, s.Realized F H L S f θ θ₁ γ η D Y P X paired A

variable {s F H L S f θ θ₁ γ η D Y P X paired} {A : Bool → ↥H → Finset E}

theorem Realized.paid (t : s.Realized F H L S f θ θ₁ γ η D Y P X paired A) (i : Bool) :
    Paid G (s.working i) (s.reserve i) F H L S f d (θ*γ) η (A i) := by
  cases s with
  | even _ _ _ _ _ _ _ =>
    obtain ⟨eq,r,_⟩ := t
    rw [eq i]
    exact r.paid
  | odd _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨paid,_⟩ := t
    exact paid i

theorem Bounded.forget (t : s.Bounded F H L S f θ θ₁ γ η D Y P X paired) :
    BoundedSplit G emb lab N d j β F H L S f θ θ₁ γ η D Y P X paired := by
  obtain ⟨A,t⟩ := t
  cases s with
  | even he R W k h full copy =>
    obtain ⟨_,r,bounds⟩ := t
    exact ⟨fun _ => ⟨R,W,k,h,full,copy,A false,r,bounds⟩,
      fun ho => (Nat.not_even_iff_odd.mpr ho he).elim⟩
  | odd ho M B' T R W k h del mu reg cp full copy =>
    obtain ⟨paid,r,bounds⟩ := t
    exact ⟨fun he => (Nat.not_even_iff_odd.mpr ho he).elim,
      fun _ => ⟨M,B',T,R,W,k,h,del,mu,reg,cp,full,copy,A,paid,r,bounds⟩⟩

theorem restore [Fintype B] {small : U → Prop} {g a : ℝ} (s : Prior G emb lab N d j β)
    (pick : ∀ i, ∃ A, Paid G (s.working i) (s.reserve i) F H L S f d (θ*γ) η A)
    (scale : FeeScale d N θ θ₁ (θ*γ) β g a) (zp : 0 < θ*γ) (zs : θ*γ ≤ 1) (bp : 0 < β)
    (hj : 2 ≤ j) (gs : g ≤ 1/2) (trim : 2 * ((2^j:ℕ):ℝ) + 1 ≤ (d:ℝ)/10)
    (mu : G.mu ≤ 2) (layout : RestoreLayout D F H L S)
    (degree : ∀ i, ∀ x ∈ L,
      (24*η*d + 9*err d)/(θ*γ) ≤ (G.star ((s.working i).filter D.virtualEdge) x).card)
    (c : Conditions D H L f d N θ θ₁ η Y P X paired small)
    (en : 0 ≤ η) (es : η ≤ 1) (budget : (24*η*d + 9*err d)/(θ*γ) ≤ d) :
    s.Bounded F H L S f θ θ₁ γ η D Y P X paired := by
  cases s with
  | even _ R W k h full copy =>
    obtain ⟨A,p⟩ : ∃ A, Paid G W R F H L S f d (θ*γ) η A := pick false
    obtain ⟨r⟩ := p.restore full scale zp zs bp hj gs trim mu layout (degree false)
    exact ⟨fun _ => A, fun _ => rfl, r, r.bounds full.regH layout c zp en es budget⟩
  | odd _ M B' T R W k h del mult reg cp full copy =>
    have localPick : ∀ i, ∃ A, Paid G (layerPart W i) (layerPart R i)
        F H L S f d (θ*γ) η A := pick
    choose A good using localPick
    have p := lift_paid (F := fun _ => F) full.sep.symm good
    have large : ∀ x ∈ L ×ˢ (univ : Finset Bool),
        (24*η*d + 9*err d)/(θ*γ) ≤ ((doubleHost G).star (W.filter D.doubled.virtualEdge) x).card := by
      rintro ⟨x,i⟩ hx
      rw [doubled_virtual_degree]
      exact degree i x (mem_product.mp hx).1
    obtain ⟨r⟩ := p.restore full scale zp zs bp hj gs trim mult layout.doubled large
    exact ⟨A,good,r,LayerRestoration.layer_bounds r full.regH layout c zp en es budget⟩

end
end MultiTotal.Protect.Prior
