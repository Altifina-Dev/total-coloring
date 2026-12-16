import MultiStages.LiftLayersPaid
import MultiTotalNext.PadSplit

/-! Carry all factor conclusions into the two selections of Lemma 7.6.
In odd degree the moves are made separately and then combined on the
graph with the vertical joins. The protected set is copied unchanged. -/

namespace MultiTotal.Protect

open Finset Factor
open scoped Classical
noncomputable section

variable {V E I B : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {X Z : B → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Z i)] {τ : ℝ}
    (G : Graph V E) (emb : ∀ i, (X i ⊕ Z i) ↪ V)
    (lab : V → E → PadClasses.Label τ) (N d j : ℕ) (β : ℝ)
    (F : Finset E) (H L : Finset V) (S : I → Finset V) (f : V → ℕ) (z η : ℝ)

def PaidSplit : Prop :=
  (Even d → ∃ R W k h, Factors G univ R W lab d (N*d) j k h β ∧
    OnOriginal G R W lab d (N*d) j k h ∧ ∃ A, Paid G W R F H L S f d z η A) ∧
  (Odd d → ∃ M B' Y R W k h,
    G.PadDeletion emb N d M B' Y ∧
    (doubleHost G).mu ≤ 2 ∧
    (∀ x, ((doubleHost G).star (layers (univ \ (M ∪ B')) Y) x).card = d-1) ∧
    Copies (doubleHost G) Prod.snd (layers (univ \ (M ∪ B')) Y) (layers univ ∅) ∧
    Factors (doubleHost G) (layers (univ \ (M ∪ B')) Y) R W
      (copyLab lab (false, none)) d (N*d) j k h β ∧
    (∀ i : Bool, OnOriginal G (layerPart R i) (layerPart W i) lab d (N*d) j k h) ∧
    ∃ A : Bool → ↥H → Finset E,
      (∀ i, Paid G (layerPart W i) (layerPart R i) F H L S f d z η (A i)) ∧
      Paid (doubleHost G) W R (layerEdges (fun _ => F)) (H ×ˢ univ) (L ×ˢ univ)
        (fun b : Bool × I => S b.2 ×ˢ {b.1}) (fun x => f x.1) d z η (layerMoves A))

theorem paid_split (split : G.PadSplit emb lab N d j β)
    (pick : ∀ R W k h, OnOriginal G R W lab d (N*d) j k h →
      ∃ A, Paid G W R F H L S f d z η A) :
    PaidSplit G emb lab N d j β F H L S f z η := by
  constructor
  · intro even
    obtain ⟨R,W,k,h,full,copy⟩ := split.1 even
    exact ⟨R,W,k,h,full,copy,pick R W k h copy⟩
  · intro odd
    obtain ⟨M,B',Y,R,W,k,h,del,mu,reg,cp,full,copy⟩ := split.2 odd
    choose A good using fun i => pick _ _ _ _ (copy i)
    exact ⟨M,B',Y,R,W,k,h,del,mu,reg,cp,full,copy,A,good,
      lift_paid (F := fun _ => F) full.sep.symm good⟩

end
end MultiTotal.Protect
