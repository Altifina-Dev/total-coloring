import MultiMain.RestoreData
import MultiStages.Parity

/-! Regularization of the working factor in both parity cases of
Lemma 7.6. In odd degree retain the one-copy estimates, but perform
pruning and degree restoration on the full host with its joins. -/

namespace MultiTotal.Protect

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I B U : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {X Z : U → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Z i)] {τ : ℝ}
    (G : Graph V E) (emb : ∀ i, (X i ⊕ Z i) ↪ V)
    (lab : V → E → PadClasses.Label τ) (N d j : ℕ) (β : ℝ)
    (F : Finset E) (H L : Finset V) (S : I → Finset V) (f : V → ℕ) (z η : ℝ)

def RestoredUsing
    (pe : Finset E → Finset E → ℕ → (↥H → Finset E) → Prop)
    (po : Finset (DoubleEdge V E) → Finset (DoubleEdge V E) → ℕ →
      (Bool → ↥H → Finset E) → Prop) : Prop :=
  (Even d → ∃ R W k h, Factors G univ R W lab d (N*d) j k h β ∧
    OnOriginal G R W lab d (N*d) j k h ∧ ∃ A, pe W R h A) ∧
  (Odd d → ∃ M B' Y R W k h,
    G.PadDeletion emb N d M B' Y ∧
    (doubleHost G).mu ≤ 2 ∧
    (∀ x, ((doubleHost G).star (layers (univ \ (M ∪ B')) Y) x).card = d-1) ∧
    Copies (doubleHost G) Prod.snd (layers (univ \ (M ∪ B')) Y) (layers univ ∅) ∧
    Factors (doubleHost G) (layers (univ \ (M ∪ B')) Y) R W
      (copyLab lab (false, none)) d (N*d) j k h β ∧
    (∀ i : Bool, OnOriginal G (layerPart R i) (layerPart W i) lab d (N*d) j k h) ∧
    ∃ A : Bool → ↥H → Finset E,
      (∀ i, Paid G (layerPart W i) (layerPart R i) F H L S f d z η (A i)) ∧ po W R h A)

variable [NeZero d] (D : PadLayout G B)

abbrev LayerRestoration (D : PadLayout G B) (W R : Finset (DoubleEdge V E))
    (F : Finset E) (H L : Finset V) (S : I → Finset V) (f : V → ℕ)
    (d N h : ℕ) [NeZero d] (z η β : ℝ) (A : Bool → ↥H → Finset E) :=
  Restoration D.doubled W R (layerEdges (fun _ => F)) (H ×ˢ univ) (L ×ˢ univ)
    (fun b : Bool × I => S b.2 ×ˢ {b.1}) (fun x => f x.1) d N h z η β (layerMoves A)

abbrev RestoredSplit : Prop :=
  RestoredUsing G emb lab N d j β F H L S f z η
    (fun W R h A => Nonempty (Restoration D W R F H L S f d N h z η β A))
    (fun W R h A => Nonempty (LayerRestoration G D W R F H L S f d N h z η β A))

variable {G emb lab N d j β F H L S f z η D} {θ θ₁ γ a : ℝ}

theorem PaidSplit.restore [Fintype B] (s : PaidSplit G emb lab N d j β F H L S f z η)
    (scale : FeeScale d N θ θ₁ z β γ a) (zp : 0 < z) (zs : z ≤ 1) (bp : 0 < β)
    (hj : 2 ≤ j) (gs : γ ≤ 1/2) (trim : 2 * ((2^j:ℕ):ℝ) + 1 ≤ (d:ℝ)/10)
    (mu : G.mu ≤ 2) (layout : RestoreLayout D F H L S)
    (degree : ∀ R W k h, OnOriginal G R W lab d (N*d) j k h →
      ∀ x ∈ L, (24*η*d + 9*err d)/z ≤ (G.star (W.filter D.virtualEdge) x).card) :
    RestoredSplit G emb lab N d j β F H L S f z η D := by
  constructor
  · intro even
    obtain ⟨R,W,k,h,full,copy,A,p⟩ := s.1 even
    exact ⟨R,W,k,h,full,copy,A,p.restore full scale zp zs bp hj gs trim mu layout
      (degree R W k h copy)⟩
  · intro odd
    obtain ⟨M,B',Y,R,W,k,h,del,mult,reg,cp,full,copy,A,good,p⟩ := s.2 odd
    refine ⟨M,B',Y,R,W,k,h,del,mult,reg,cp,full,copy,A,good,
      p.restore full scale zp zs bp hj gs trim mult layout.doubled ?_⟩
    rintro ⟨x,i⟩ hx
    rw [doubled_virtual_degree]
    exact degree _ _ _ _ (copy i) x (mem_product.mp hx).1

/-- Attach consequences to the same choices of factors and restored
hosts. The original working degree is available in both cases. -/
theorem RestoredSplit.filter (s : RestoredSplit G emb lab N d j β F H L S f z η D)
    (pe : ∀ {W R h A}, Restoration D W R F H L S f d N h z η β A → Prop)
    (po : ∀ {W R h A}, LayerRestoration G D W R F H L S f d N h z η β A → Prop)
    (even : ∀ {W R h A} (r : Restoration D W R F H L S f d N h z η β A),
      (∀ x, (G.star W x).card = h) → pe r)
    (odd : ∀ {W R h A} (r : LayerRestoration G D W R F H L S f d N h z η β A),
      (∀ x, ((doubleHost G).star W x).card = h) → po r) :
    RestoredUsing G emb lab N d j β F H L S f z η
      (fun W R h A => ∃ r : Restoration D W R F H L S f d N h z η β A, pe r)
      (fun W R h A => ∃ r : LayerRestoration G D W R F H L S f d N h z η β A, po r) := by
  constructor
  · intro parity
    obtain ⟨R,W,k,h,full,copy,A,⟨r⟩⟩ := s.1 parity
    exact ⟨R,W,k,h,full,copy,A,r,even r full.regH⟩
  · intro parity
    obtain ⟨M,B',Y,R,W,k,h,del,mult,reg,cp,full,copy,A,good,⟨r⟩⟩ := s.2 parity
    exact ⟨M,B',Y,R,W,k,h,del,mult,reg,cp,full,copy,A,good,r,odd r full.regH⟩

end
end MultiTotal.Protect
