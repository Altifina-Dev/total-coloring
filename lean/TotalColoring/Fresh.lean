import TotalColoring.WaitingBounds
import TotalColoring.KempePhysical
import TotalColoring.KempeEarlyContact
import TotalColoring.KempeContact
import TotalColoring.KempeBoundary

/-! Composition from the actual outcome of the early switches.
Only the physical edges count towards the final boundary. The
waiting estimates come from the two families of neighborhood tests. -/

namespace TotalColoring.Oriented.System

open Finset Selection Extraction
open scoped Classical
noncomputable section

variable {Z V C J : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C]
    {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} {D : System C S n (τ₁ / d) τ} {h : D.Link G X A j w θ B}
    {T : (D.menu h).Parameters R} {F : D.Zones b} {H : Transfers V C}
    {U : J → Finset (Trial V C n)} {k : J → ℕ}
    {G₀ : SimpleGraph V} {old M : Classes G₀ C} {P₀ : Trial V C n → Prop}
    {weight : ↥A → V → ℝ} {ν : ℝ}
    (after : D.AfterSwitch h T F H (tests C n j X G (constraint G d θ X A)) U k old
      weight θ ν P₀ M)

include after

variable [DecidableRel G₀.Adj] {β μ : ℝ} {p q m : ℕ}

theorem AfterSwitch.fresh
    (K : SimpleGraph V) (sub : K ≤ G₀)
    (same : ∀ x ∈ X, ∀ y, G₀.Adj (j x) y → K.Adj (j x) y)
    (balance : ∀ v ∈ S, G₀.degree v + 2 = Fintype.card C + p)
    (outside : ∀ v ∉ S, M.remainder.degree v + 1 ≤ p)
    (scale : Kempe.Scale p d q m β ν θ) (eps : T.epsilon ≤ β ^ 2)
    (Q : Finset (Finset V)) (sep : ∀ U ∈ Q, ∀ W ∈ Q, U ≠ W → Disjoint U W)
    (out : ∀ x ∈ X, ∀ U ∈ Q, j x ∉ U)
    (small : ∀ U ∈ A, U.card ≤ 2 * d)
    (nn : ∀ i x, 0 ≤ weight i x)
    (matchWeight : ∀ i x, x ∈ X → weight i (j x) = contactWeight G d A i x)
    (per : ∀ U ∈ A, ∀ x ∈ X, degreeTo G U x ≤ (1 - μ) * d) (hμ : μ ≤ 1) :
    ∃ (N : Classes (M.restrict K).remainder (Fin p)) (f : ↥X → C ⊕ Fin p),
      N.covers ∧ Kempe.Balanced N Q ∧ ((M.restrict K).join N).covers ∧
      (∀ x y, (constraint G d θ X A).Adj x.val y.val → f x ≠ f y) ∧
      (∀ x c, M.paint (j x.val) = some c → f x = .inl c) ∧
      (∀ x, ((M.restrict K).join N).free (f x) (j x.val)) ∧
      ∀ U ∈ A, ∀ c, ((U.filter fun v => ∃ x : X, f x = c ∧ G.Adj v x.val).card : ℝ) ≤
        (1 - μ + 2 * ν) * d := by
  have hd : 0 < d := lt_of_lt_of_le (by decide) h.big
  have cmp := mul_le_mul_of_nonneg_right eps (Nat.cast_nonneg (α := ℝ) d)
  obtain ⟨N, f, full, bal, cover, good, extendsOld, valid, late⟩ :=
    after.separated.physical K sub same balance outside scale Q sep out small
      (fun _ _ x _ => (after.wait_G x).trans cmp) (fun x _ => (after.wait_J x).trans cmp)
  refine ⟨N, f, full, bal, cover, good, extendsOld, valid, ?_⟩
  intro U hu c
  apply contact_bound G hd f good hu c (per U hu) hμ
  let i : A := ⟨U, hu⟩
  cases c with
  | inl c =>
    have early := M.early_paint_trim j h.incl K same N f valid (weight i) (nn i) θ c
    refine le_trans ?_ (early.trans (after.light c i))
    apply sum_le_sum
    intro x _
    rw [matchWeight i x.val x.property]
    exact le_rfl
  | inr c =>
    exact (late i c).trans (by linarith only [scale.pos])

end
end TotalColoring.Oriented.System
