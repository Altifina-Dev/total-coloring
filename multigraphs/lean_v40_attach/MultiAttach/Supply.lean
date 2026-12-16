import MultiAttach.Model

/-! The local graphs constructed for the ordinary and paired
cases satisfy the input tests for assembly. The center receives
no old boundary incidence. -/

namespace MultiTotal.Attach

open Finset MultiTotal.Group
open scoped Classical
noncomputable section

variable {C D : Type} [Fintype C] [Fintype D]
    {θ : ℝ} {p b bA bB cut z τ : ℕ} {s : ℤ}

def representative (C : Type) : C ↪ Option C := ⟨some,fun _ _ h => Option.some.inj h⟩

def addZero (w : C → ℕ) : Option C → ℕ
  | none => 0
  | some i => w i

theorem base_of_filled {w arcs g : C → ℕ} {E : Type} [Fintype E] {H : Graph (Option C) E}
    (h : Filled p z τ w arcs g H) (budget : Slack p b θ z τ)
    (low : ∀ i, (w i:ℝ) ≤ p/100) (enough : (p:ℝ)/50 ≤ cut) :
    Base H p cut (addZero w) θ none (representative C) g b z τ := by
  refine ⟨?_,?_,h.center,rfl,h.degree,h.positive,?_,enough,budget,h.total⟩
  · ext x
    cases x with
    | none => simp
    | some a =>
      simp only [mem_univ,mem_insert,mem_map,true_and,true_iff]
      exact Or.inr ⟨a,rfl⟩
  · simp [representative]
  · intro i
    change (w i:ℝ) ≤ p/50
    linarith only [low i,Nat.cast_nonneg (α := ℝ) p]

def Available (p cut : ℕ) (θ : ℝ) (w : C → ℕ) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (H : Graph C E), Model H p cut w θ

theorem point_available (θ : ℝ) (w : Unit → ℕ) (low : (w ():ℝ) < p/50) :
    Available p cut θ w := by
  let H : Graph Unit Empty := ⟨Empty.elim,Empty.elim,fun e => nomatch e⟩
  refine ⟨_,inferInstance,H,Model.point () (by ext x; simp) ?_⟩
  have zero : H.deg () = 0 := by simp [Graph.deg,Graph.star]
  rwa [zero,add_zero]

theorem ordinary_available {w : C → ℕ} (h : Ordinary p b θ w) (low : ∀ i, (w i:ℝ) ≤ p/100)
    (enough : (p:ℝ)/50 ≤ cut) (big : 1000 ≤ Fintype.card C)
    (size : 100 * Fintype.card C ≤ p) : Available p cut θ (addZero w) := by
  obtain ⟨z,τ,a,g,E,inst,H,budget,_,bins,filled,cross⟩ := h
  exact ⟨E,inst,H,Model.ordinary (base_of_filled filled budget low enough) bins big size cross⟩

theorem paired_available {w : C → ℕ} {u : D → ℕ} (h : Paired p bA bB s θ w u)
    (low : ∀ i, (w i:ℝ) ≤ p/100) (low' : ∀ i, (u i:ℝ) ≤ p/100)
    (enough : (p:ℝ)/50 ≤ cut)
    (bigA : 1000 ≤ Fintype.card C) (bigB : 1000 ≤ Fintype.card D)
    (size : 100 * count (bA+bB) p s.natAbs ≤ p)
    (left : 999 * count (bA+bB) p s.natAbs ≤ 1000*Fintype.card C ∧
      Fintype.card C ≤ count (bA+bB) p s.natAbs)
    (right : 999 * count (bA+bB) p s.natAbs ≤ 1000*Fintype.card D ∧
      Fintype.card D ≤ count (bA+bB) p s.natAbs) :
    Available p cut θ (addZero (Sum.elim w u)) := by
  obtain ⟨z,τ,zA,zB,τA,τB,a,g,a',g',E,inst,H,budget,sides,_,bins,_,bins',filled,_,cross⟩ := h
  have cap : ∀ i, ((Sum.elim w u i : ℕ):ℝ) ≤ p/100 := by
    rintro (i|i)
    · exact low i
    · exact low' i
  exact ⟨E,inst,H,Model.paired (base_of_filled filled budget cap enough)
    sides bins bins' bigA bigB size left right cross⟩

end
end MultiTotal.Attach
