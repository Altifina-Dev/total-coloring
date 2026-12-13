import TotalColoring.FlowSimultaneous

/-! Composition rules for collections of transfer tests. The
budget is charged per possible positive outcome of a variable. -/

namespace TotalColoring.Flow

open Finset Divide Selection
open scoped Classical
noncomputable section

variable {I A : Type} [Fintype I] [Fintype A]

open FlowChoice

def Counts (D : Source I A) (b : ℝ) (P : (I → A) → Prop) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (H : T → I → A → Prop) (k : T → ℕ) (t : T → ℝ),
    (∀ r, ∑ i, chance D i (H r i) ≤ t r) ∧ (∀ r, 0 < k r) ∧ (∀ r, 12*t r ≤ k r) ∧
    (∀ i a, 0 < D.atom i a → (∑ r, if H r i a then (1/2:ℝ)^k r else 0) ≤ b) ∧
    ∀ x : I → A, (∀ i, 0 < D.atom i (x i)) →
      (∀ r, (univ.filter fun i => H r i (x i)).card ≤ k r) → P x

def Weighted (D : Source I A) (b : ℝ) (P : (I → A) → Prop) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (f : U → I → A → ℝ) (m : U → ℕ),
    (∀ r i a, 0 ≤ f r i a ∧ f r i a ≤ 1) ∧
    (∀ i a, 0 < D.atom i a → (∑ r, (1/2:ℝ)^m r * f r i a) ≤ b) ∧
    ∀ x : I → A, (∀ i, 0 < D.atom i (x i)) →
      (∀ r, ∑ i, f r i (x i) ≤ 32 * mean D (f r) + 2*m r + 6) → P x

variable {D : Source I A} {b c : ℝ} {P Q : (I → A) → Prop}

theorem Counts.add (p : Counts D b P) (q : Counts D c Q) :
    Counts D (b+c) (fun x => P x ∧ Q x) := by
  obtain ⟨T,_,H,k,t,fr,lp,rt,inc,doneP⟩ := p
  obtain ⟨T',_,J,l,u,fr',lp',rt',inc',doneQ⟩ := q
  refine ⟨T ⊕ T',inferInstance,Sum.elim H J,Sum.elim k l,Sum.elim t u,?_,?_,?_,?_,?_⟩
  · rintro (r|r)
    · exact fr r
    exact fr' r
  · rintro (r|r)
    · exact lp r
    exact lp' r
  · rintro (r|r)
    · exact rt r
    exact rt' r
  · intro i a ha
    rw [Fintype.sum_sum_type]
    exact add_le_add (inc i a ha) (inc' i a ha)
  · intro x pos ok
    exact ⟨doneP x pos (fun r => ok (.inl r)),doneQ x pos (fun r => ok (.inr r))⟩

theorem Weighted.add (p : Weighted D b P) (q : Weighted D c Q) :
    Weighted D (b+c) (fun x => P x ∧ Q x) := by
  obtain ⟨T,_,f,k,rng,inc,doneP⟩ := p
  obtain ⟨T',_,g,l,rng',inc',doneQ⟩ := q
  refine ⟨T ⊕ T',inferInstance,Sum.elim f g,Sum.elim k l,?_,?_,?_⟩
  · rintro (r|r)
    · exact rng r
    exact rng' r
  · intro i a ha
    rw [Fintype.sum_sum_type]
    exact add_le_add (inc i a ha) (inc' i a ha)
  · intro x pos ok
    exact ⟨doneP x pos (fun r => ok (.inl r)),doneQ x pos (fun r => ok (.inr r))⟩

theorem choose [DecidableEq I] (p : Counts D b P) (q : Weighted D c Q)
    (C : I → A → I → A → Prop) {u : ℝ} (sym : ∀ i a j a', C i a j a' → C j a' i a)
    (pairs : ∀ i a, 0 < D.atom i a → ∑ j ∈ univ.erase i, chance D j (C i a j) ≤ u)
    (small : 4*u + 2*(b+c) ≤ 1/4) :
    ∃ x : I → A, (∀ i, 0 < D.atom i (x i)) ∧ (∀ i j, i ≠ j → ¬ C i (x i) j (x j)) ∧
      P x ∧ Q x := by
  obtain ⟨T,_,H,k,t,fr,lp,rt,inc,doneP⟩ := p
  obtain ⟨U,_,f,m,rng,inc',doneQ⟩ := q
  obtain ⟨x,pos,safe,hit,avg⟩ :=
    simultaneous D C H k t f m sym pairs fr lp rt rng fun i a h =>
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (inc i a h) (inc' i a h))
        (by norm_num))).trans small
  exact ⟨x,pos,safe,doneP x pos hit,doneQ x pos avg⟩

end
end TotalColoring.Flow
