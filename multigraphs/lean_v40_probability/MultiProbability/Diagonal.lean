import MultiTotal.Covariance

/-! Independent coordinates may have different value spaces.
Only the diagonal of the enlarged runs enters the observations. -/

namespace MultiTotal.Covariance

open Finset
open scoped Classical
noncomputable section

variable {Q H : Type} {A : Q → Type}

def Local (adj : Q → Finset Q) (opened : ∀ i, A i → Prop) (n : ℕ)
    (h : (∀ i, A i) → Q → H) : Prop :=
  ∀ i x y, (∀ q, q ≠ i → x q = y q) → ∀ p, h x p ≠ h y p →
    Rounds.Reach (fun a b => b ∈ adj a) (fun q => opened q (x q) ∨ opened q (y q)) i p n

def Depends (h : (∀ i, A i) → Q → H) (U : Finset Q) (f : (∀ i, A i) → ℝ) : Prop :=
  ∀ x y, (∀ p ∈ U, h x p = h y p) → f x = f y

def diag (x : Q → ∀ i, A i) (j : Q) : A j := x j j

theorem Local.diag {adj : Q → Finset Q} {opened : ∀ i, A i → Prop}
    {n : ℕ} {h : (∀ i, A i) → Q → H} (inf : Local adj opened n h) :
    Influence adj (fun q x => opened q (x q)) n (h ∘ diag) := by
  intro i x y eq p ne
  exact inf i _ _ (fun q hq => congrFun (eq q hq) q) p ne

theorem Depends.diag {h : (∀ i, A i) → Q → H} {U : Finset Q}
    {f : (∀ i, A i) → ℝ} (obs : Depends h U f) :
    Observes (h ∘ diag) U (f ∘ diag) :=
  fun _ _ he => obs _ _ he

end
end MultiTotal.Covariance
