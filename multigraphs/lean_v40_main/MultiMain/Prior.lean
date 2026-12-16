import MultiTotalNext.PadSplit

/-! Fix the split of Lemma 7.5 before any exceptional test sets are
specified. A witness retains the actual factors and, in odd degree,
the deleted matchings, vertical joins and both horizontal restrictions. -/

namespace MultiTotal.Protect

open Finset Factor
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {X Z : C → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Z i)] {τ : ℝ}

inductive Prior (G : Graph V E) (emb : ∀ i, (X i ⊕ Z i) ↪ V)
    (lab : V → E → PadClasses.Label τ) (N d j : ℕ) (β : ℝ) : Type
  | even (parity : Even d) (R W : Finset E) (k h : ℕ)
      (full : Factors G univ R W lab d (N*d) j k h β)
      (copy : OnOriginal G R W lab d (N*d) j k h)
  | odd (parity : Odd d) (M B : Finset E) (Y : Finset V)
      (R W : Finset (DoubleEdge V E)) (k h : ℕ)
      (del : G.PadDeletion emb N d M B Y)
      (mu : (doubleHost G).mu ≤ 2)
      (reg : ∀ x, ((doubleHost G).star (layers (univ \ (M ∪ B)) Y) x).card = d-1)
      (cp : Copies (doubleHost G) Prod.snd (layers (univ \ (M ∪ B)) Y) (layers univ ∅))
      (full : Factors (doubleHost G) (layers (univ \ (M ∪ B)) Y) R W
        (copyLab lab (false, none)) d (N*d) j k h β)
      (copy : ∀ i, OnOriginal G (layerPart R i) (layerPart W i) lab d (N*d) j k h)

namespace Prior

variable {G : Graph V E} {emb : ∀ i, (X i ⊕ Z i) ↪ V}
    {lab : V → E → PadClasses.Label τ} {N d j : ℕ} {β : ℝ}

theorem of_split (split : G.PadSplit emb lab N d j β) :
    Nonempty (Prior G emb lab N d j β) := by
  rcases Nat.even_or_odd d with he | ho
  · obtain ⟨R,W,k,h,full,copy⟩ := split.1 he
    exact ⟨.even he R W k h full copy⟩
  · obtain ⟨M,B,Y,R,W,k,h,del,mu,reg,cp,full,copy⟩ := split.2 ho
    exact ⟨.odd ho M B Y R W k h del mu reg cp full copy⟩

variable (s : Prior G emb lab N d j β)

/-- Both indices denote the same copy in even degree. -/
def reserve (i : Bool) : Finset E :=
  match s with
  | .even _ R _ _ _ _ _ => R
  | .odd _ _ _ _ R _ _ _ _ _ _ _ _ _ => layerPart R i

def working (i : Bool) : Finset E :=
  match s with
  | .even _ _ W _ _ _ _ => W
  | .odd _ _ _ _ _ W _ _ _ _ _ _ _ _ => layerPart W i

def k : ℕ :=
  match s with
  | .even _ _ _ k _ _ _ => k
  | .odd _ _ _ _ _ _ k _ _ _ _ _ _ _ => k

def h : ℕ :=
  match s with
  | .even _ _ _ _ h _ _ => h
  | .odd _ _ _ _ _ _ _ h _ _ _ _ _ _ => h

theorem original (i : Bool) :
    OnOriginal G (s.reserve i) (s.working i) lab d (N*d) j s.k s.h := by
  cases s with
  | even _ _ _ _ _ _ copy => exact copy
  | odd _ _ _ _ _ _ _ _ _ _ _ _ _ copy => exact copy i

end Prior
end
end MultiTotal.Protect
