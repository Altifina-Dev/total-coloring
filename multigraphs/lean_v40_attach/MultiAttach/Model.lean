import MultiGroup.Construction

/-! Local input to assembly. The load counts every original
incidence assigned to a vertex. The cut counts only names with
one end outside the entire group. -/

namespace MultiTotal.Attach

open Finset MultiTotal.Group
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (p cut : ℕ) (w : V → ℕ)

structure Base {C : Type} [Fintype C] (θ : ℝ) (y : V)
    (f : C ↪ V) (g : C → ℕ) (b z τ : ℕ) : Prop where
  group : univ = insert y (univ.map f)
  distinct : y ∉ univ.map f
  degree : G.deg y = z
  zero : w y = 0
  reps : ∀ i, w (f i) + G.deg (f i) + g i = p
  positive : ∀ i, 1 ≤ g i
  low : ∀ i, (w (f i):ℝ) ≤ p/50
  enough : (p:ℝ)/50 ≤ cut
  budget : Slack p b θ z τ
  total : ∑ i, g i = τ

inductive Model (θ : ℝ) : Prop where
  | point (x : V) (eq : univ = {x}) (low : ((w x + G.deg x : ℕ) : ℝ) < p/50)
  | ordinary {C : Type} [Fintype C] {y : V} {f : C ↪ V} {g : C → ℕ} {b z τ : ℕ}
      (h : Base G p cut w θ y f g b z τ)
      (bins : Bins τ g) (big : 1000 ≤ Fintype.card C) (size : 100*Fintype.card C ≤ p)
      (cross : ∀ i j, i ≠ j → layer p (Fintype.card C) ≤ (G.bundle (f i) (f j)).card)
  | paired {C D : Type} [Fintype C] [Fintype D] {y : V} {f : C ⊕ D ↪ V}
      {g : C → ℕ} {g' : D → ℕ} {b z τ k zA zB τA τB : ℕ} {s : ℤ}
      (h : Base G p cut w θ y f (Sum.elim g g') b z τ)
      (sides : Sides p z τ s zA zB τA τB) (bins : Bins τA g) (bins' : Bins τB g')
      (bigA : 1000 ≤ Fintype.card C) (bigB : 1000 ≤ Fintype.card D) (size : 100*k ≤ p)
      (left : 999*k ≤ 1000*Fintype.card C ∧ Fintype.card C ≤ k)
      (right : 999*k ≤ 1000*Fintype.card D ∧ Fintype.card D ≤ k)
      (cross : ∀ i j, layer p k ≤ (G.bundle (f (.inl i)) (f (.inr j))).card)

variable {G p cut w} {θ : ℝ}

theorem Base.bound {C : Type} [Fintype C] {y : V} {f : C ↪ V} {g : C → ℕ} {b z τ : ℕ}
    (h : Base G p cut w θ y f g b z τ) (pos : 1 ≤ p) (x : V) :
    w x + G.deg x + 1 ≤ p := by
  have hx := mem_univ x
  rw [h.group,mem_insert] at hx
  rcases hx with rfl|hx
  · rw [h.zero,h.degree]
    have := h.budget.half
    omega
  · obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    have := h.reps i
    have := h.positive i
    omega

theorem Model.bound (h : Model G p cut w θ) (pos : 1 ≤ p) (x : V) :
    w x + G.deg x + 1 ≤ p := by
  cases h with
  | point y eq low =>
    have hy : x = y := mem_singleton.mp (eq ▸ (mem_univ x))
    subst y
    have lt : ((w x + G.deg x : ℕ) : ℝ) < p := by
      linarith only [low,Nat.cast_nonneg (α := ℝ) p]
    exact Nat.cast_lt.mp lt
  | ordinary base => exact base.bound pos x
  | paired base => exact base.bound pos x

end
end MultiTotal.Attach
