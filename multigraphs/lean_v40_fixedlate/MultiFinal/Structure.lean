import MultiOdd.Shape

/-! In the final step the boundary of an exposed group is estimated
separately. The internal part of the argument only needs the upper
bound on the number of boundary edges at each representative. -/

namespace MultiTotal.FinalStep

open Finset MultiTotal.Group
open MultiTotal.Odd hiding Visit Installed Shape
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E) (p : ℕ)

structure Visit (θ : ℝ) (U S : Finset V) : Prop where
  basic : 0.88*(p:ℝ) ≤ charge G p U S
  shortfall : charge G p U S < p →
    (∃ x, U ∩ S = {x} ∧ ((G.star (G.inside U) x).card:ℝ) ≤ p/50) ∨
    ((1-4*θ)*p ≤ charge G p U S ∧ (U ⊆ S → G.boundary S ⊆ G.boundary U))

structure Installed {C : Type} [Fintype C] (θ : ℝ) (S : Finset V) (y : V)
    (f : C ↪ V) (g : C → ℕ) (b z τ : ℕ) : Prop where
  group : S = insert y (univ.map f)
  distinct : y ∉ univ.map f
  degree : G.deg y = z
  closed : G.star univ y ⊆ G.inside S
  reps : ∀ i, slack G p (f i) = g i
  low : ∀ i, ((G.star (G.boundary S) (f i)).card:ℝ) ≤ p/50
  budget : Slack p b θ z τ
  total : ∑ i, g i = τ

inductive Shape (θ : ℝ) (S : Finset V) : Prop where
  | ordinary {C : Type} [Fintype C] {y : V} {f : C ↪ V} {g : C → ℕ} {b z τ : ℕ}
      (h : Installed G p θ S y f g b z τ)
      (bins : Bins τ g) (big : 1000 ≤ Fintype.card C) (size : 100*Fintype.card C ≤ p)
      (cross : ∀ i j, i ≠ j → layer p (Fintype.card C) ≤ (G.bundle (f i) (f j)).card)
  | paired {C D : Type} [Fintype C] [Fintype D] {y : V} {f : C ⊕ D ↪ V}
      {g : C → ℕ} {g' : D → ℕ} {b z τ k zA zB τA τB : ℕ} {s : ℤ}
      (h : Installed G p θ S y f (Sum.elim g g') b z τ)
      (sides : Sides p z τ s zA zB τA τB) (bins : Bins τA g) (bins' : Bins τB g')
      (bigA : 1000 ≤ Fintype.card C) (bigB : 1000 ≤ Fintype.card D) (size : 100*k ≤ p)
      (left : 999*k ≤ 1000*Fintype.card C ∧ Fintype.card C ≤ k)
      (right : 999*k ≤ 1000*Fintype.card D ∧ Fintype.card D ≤ k)
      (cross : ∀ i j, layer p k ≤ (G.bundle (f (.inl i)) (f (.inr j))).card)

variable {G p} {θ : ℝ} {S U : Finset V} {C : Type} [Fintype C]
    {y : V} {f : C ↪ V} {g : C → ℕ} {b z τ k e : ℕ}

theorem Installed.visit (h : Installed G p θ S y f g b z τ)
    (small : θ ≤ 1/100) (room : 4 ≤ θ*p) (met : (U ∩ S).Nonempty)
    (cap : ∀ x, 0.45*(p:ℝ) < (τ:ℝ) - g x) (big : 1000 ≤ k) (size : 100*k ≤ p)
    (cross : e * layer p k ≤ (G.boundary U ∩ G.inside (univ.map f)).card)
    (div : Division k (min (present f U).card (Fintype.card C - (present f U).card)) e) :
    Visit G p θ U S := by
  have pay := local_contribution G p U S y f g h.group h.distinct h.degree h.closed h.reps
    cross h.total cap div big size h.budget small room met
  refine ⟨pay.basic, fun lt => ?_⟩
  rcases pay.needs_help lt with ⟨one,no⟩ | full
  · have hy : y ∉ U := of_decide_eq_false no
    obtain ⟨i,hi⟩ := present_one f h.group hy one
    exact Or.inl ⟨_,hi,(Nat.cast_le.mpr (card_le_card (isolated_bound G hi))).trans (h.low i)⟩
  · exact Or.inr ⟨pay.full full,present_full G f h.group h.closed full⟩

theorem Shape.visit (h : Shape G p θ S) (small : θ ≤ 1/100) (room : 4 ≤ θ*p)
    (met : (U ∩ S).Nonempty) : Visit G p θ U S := by
  cases h with
  | ordinary inst bins big size cross =>
    exact inst.visit small room met (erased_slack inst.budget small bins le_rfl big size)
      big size (ordinary_cross G _ U cross) (ordinary_division big (card_le_univ _))
  | paired inst sides bins bins' bigA bigB size left right cross =>
    have cap := paired_erased inst.budget small sides bins bins' bigA bigB
      ((Nat.mul_le_mul_left 100 left.2).trans size) ((Nat.mul_le_mul_left 100 right.2).trans size)
    have big := bigA.trans left.2
    exact inst.visit small room met cap big size (paired_cross G _ U cross)
      (sum_division _ U big left right)

end
end MultiTotal.FinalStep
