import MultiTotal.BalanceChains

/-! Simultaneous exchanges at exterior vertices. Each center permutes
colors on its own star. Only edges to its two assigned parts can change. -/

namespace MultiTotal.Trade

open Finset
open scoped Classical
noncomputable section

variable {V E L I : Type}

structure Swap (G : Graph V E) (M : G.Painting L)
    (A B : Finset V) (x : V) (P Q : Finset L) (σ : L ≃ L) : Prop where
  dis : Disjoint P Q
  inv : Function.Involutive σ
  left : ∀ l ∈ P, σ l ∈ Q
  right : ∀ l ∈ Q, σ l ∈ P
  fixed : ∀ l, l ∉ P → l ∉ Q → σ l = l
  first : ∀ l ∈ P, ∃ y ∈ A, ∃ e, G.Inc x e ∧ G.Inc y e ∧ M.color e = l ∧ ¬M.hit (σ l) y
  second : ∀ l ∈ Q, ∃ y ∈ B, ∃ e, G.Inc x e ∧ G.Inc y e ∧ M.color e = l ∧ ¬M.hit (σ l) y

structure Switch (G : Graph V E) (M : G.Painting L)
    (O : Finset V) (A B : I → Finset V) (x : I → V)
    (P Q : I → Finset L) (σ : I → L ≃ L) : Prop where
  apart : ∀ i, Disjoint (A i) (B i)
  sep : Pairwise fun i j => Disjoint (A i ∪ B i) (A j ∪ B j)
  exterior : ∀ i, Disjoint O (A i ∪ B i)
  center : ∀ i, x i ∈ O
  inj : Function.Injective x
  swap : ∀ i, Swap G M (A i) (B i) (x i) (P i) (Q i) (σ i)

variable {G : Graph V E} {M : G.Painting L}

theorem Swap.reverse {A B : Finset V} {x : V} {P Q : Finset L} {σ : L ≃ L}
    (h : Swap G M A B x P Q σ) : Swap G M B A x Q P σ :=
  ⟨h.dis.symm,h.inv,h.right,h.left,fun l a b => h.fixed l b a,h.second,h.first⟩

namespace Switch

variable {O : Finset V} {A B : I → Finset V} {x : I → V}
    {P Q : I → Finset L} {σ : I → L ≃ L} (h : Switch G M O A B x P Q σ)

include h in
theorem reverse : Switch G M O B A x Q P σ := by
  refine ⟨fun i => (h.apart i).symm,?_,?_,h.center,h.inj,fun i => (h.swap i).reverse⟩
  · intro i j ne
    rw [union_comm (B i),union_comm (B j)]
    exact h.sep ne
  · intro i
    rw [union_comm (B i)]
    exact h.exterior i

end Switch
end
end MultiTotal.Trade
