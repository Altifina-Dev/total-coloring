import MultiOdd.Cross
import MultiOdd.Local
import MultiOdd.Visit

/-! Local data on an assembled graph. For a group with several
vertices the degree and bundle tests are imposed only once,
independently of any set in the odd-set inequality. -/

namespace MultiTotal.Odd

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E) (p : ℕ)

open MultiTotal.Group

structure Installed {C : Type} [Fintype C] (θ : ℝ) (S : Finset V) (y : V)
    (f : C ↪ V) (g : C → ℕ) (b z τ : ℕ) : Prop where
  group : S = insert y (univ.map f)
  distinct : y ∉ univ.map f
  degree : G.deg y = z
  closed : G.star univ y ⊆ G.inside S
  reps : ∀ i, slack G p (f i) = g i
  low : ∀ i, ((G.star (G.boundary S) (f i)).card:ℝ) ≤ p/50
  enough : (p:ℝ)/50 ≤ (G.boundary S).card
  budget : Slack p b θ z τ
  total : ∑ i, g i = τ

inductive Shape (θ : ℝ) (S : Finset V) : Prop where
  | point (x : V) (eq : S = {x}) (low : (G.deg x : ℝ) < p/50)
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

variable {G p} {θ : ℝ} {S U : Finset V} {C D : Type} [Fintype C] [Fintype D]
    {y : V} {f : C ↪ V} {g : C → ℕ} {b z τ k e : ℕ}

theorem Installed.visit (h : Installed G p θ S y f g b z τ)
    (small : θ ≤ 1/100) (room : 4 ≤ θ*p) (met : (U ∩ S).Nonempty)
    (cap : ∀ x, 0.45*(p:ℝ) < (τ:ℝ) - g x) (big : 1000 ≤ k) (size : 100*k ≤ p)
    (cross : e * layer p k ≤ (G.boundary U ∩ G.inside (univ.map f)).card)
    (div : Division k (min (present f U).card (Fintype.card C - (present f U).card)) e) :
    Visit G p θ U S :=
  mapped_visit G p f h.group h.closed h.low h.enough
    (local_contribution G p U S y f g h.group h.distinct h.degree h.closed h.reps cross
      h.total cap div big size h.budget small room met)

theorem sum_division (f : C ⊕ D ↪ V) (U : Finset V) (big : 1000 ≤ k)
    (left : 999*k ≤ 1000*Fintype.card C ∧ Fintype.card C ≤ k)
    (right : 999*k ≤ 1000*Fintype.card D ∧ Fintype.card D ≤ k) :
    Division k (min (present f U).card (Fintype.card (C ⊕ D) - (present f U).card))
      ((present (Function.Embedding.inl.trans f) U).card *
        (Fintype.card D - (present (Function.Embedding.inr.trans f) U).card) +
        (present (Function.Embedding.inr.trans f) U).card *
        (Fintype.card C - (present (Function.Embedding.inl.trans f) U).card)) := by
  let i := present (Function.Embedding.inl.trans f) U
  let j := present (Function.Embedding.inr.trans f) U
  have a := card_le_univ i
  have b := card_le_univ j
  have sub : Fintype.card C + Fintype.card D - (i.card + j.card) =
      Fintype.card C - i.card + (Fintype.card D - j.card) := by omega
  rw [present_sum,Fintype.card_sum,sub]
  exact paired_division big left right a b

theorem Shape.visit (h : Shape G p θ S) (small : θ ≤ 1/100) (room : 4 ≤ θ*p)
    (met : (U ∩ S).Nonempty) : Visit G p θ U S := by
  cases h with
  | point x eq low =>
    subst S
    exact one_visit G p x met low.le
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
end MultiTotal.Odd
