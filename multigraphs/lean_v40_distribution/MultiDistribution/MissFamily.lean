import MultiDistribution.Miss
import MultiDistribution.System
import Mathlib.Tactic.Choose

/-! All grouped cores use a common miss function on the host. The
restriction to each group equals its own assignment because no
representative belongs to two groups. -/

namespace MultiTotal.Distribution

open Finset
open scoped Classical

variable {V I : Type} [DecidableEq V]

structure Assigned (L R : I → Finset V) (w : V → ℝ) (t : I → ℝ) (δ ρ : ℝ)
    (M : Finset V) (m : V → ℝ) : Prop where
  regular : ∀ x ∈ M, m x = ρ
  bounds : ∀ i, ∀ x ∈ L i ∪ R i, 0 ≤ m x ∧ m x ≤ δ ∧
    (0.99:ℝ) ≤ 1 - w x - m x ∧ 1 - δ ≤ 1 - w x - m x
  mass : ∀ i, (∑ x ∈ L i ∪ R i, m x) = t i
  left : ∀ i, ∀ x ∈ L i, ∀ y ∈ L i, m x = m y
  right : ∀ i, ∀ x ∈ R i, ∀ y ∈ R i, m x = m y
  gap : ∀ i, (R i).Nonempty → (∑ x ∈ L i, m x) - (∑ x ∈ R i, m x) =
    (((L i).card:ℝ) - (R i).card) - ((∑ x ∈ L i, w x) - ∑ x ∈ R i, w x)
  balance : ∀ i, (R i).Nonempty →
    (∑ x ∈ L i, (1 - w x - m x)) = ∑ x ∈ R i, (1 - w x - m x)

theorem assign_family [Fintype I] [Fintype V]
    (L R : I → Finset V) (w : V → ℝ) (t : I → ℝ) (δ ρ : ℝ) (M : Finset V)
    (groups : Groups M (fun i => L i ∪ R i))
    (dp : 0 < δ) (amt : ∀ i, 2*δ ≤ t i) (cap : ∀ i, t i ≤ 2)
    (dis : ∀ i, Disjoint (L i) (R i))
    (size : ∀ i, 500 ≤ (L i).card ∧ 4 ≤ δ * (L i).card)
    (rs : ∀ i, (R i).Nonempty → 500 ≤ (R i).card ∧ 4 ≤ δ * (R i).card)
    (low : ∀ i, ∀ x ∈ L i ∪ R i, 0 ≤ w x)
    (hi : ∀ i, ∀ x ∈ L i ∪ R i, w x ≤ min 0.005 (δ/2))
    (diff : ∀ i, (R i).Nonempty → |(((L i).card:ℝ) - (R i).card) -
      ((∑ x ∈ L i, w x) - ∑ x ∈ R i, w x)| ≤ t i) :
    ∃ m : V → ℝ, Assigned L R w t δ ρ M m := by
  choose g bounds mass left right gap balance using fun i =>
    assign (L i) (R i) w (t i) δ dp (amt i) (cap i) (dis i) (size i) (rs i)
      (low i) (hi i) (diff i)
  let m (x : V) := if x ∈ M then ρ else ∑ i, if x ∈ L i ∪ R i then g i x else 0
  have eq (i) (x) (hx : x ∈ L i ∪ R i) : m x = g i x := by
    have away : x ∉ M := fun h => (groups.regular x).mp h i hx
    unfold m
    rw [ite_eq_right away, sum_eq_single i]
    · exact ite_eq_left hx
    · exact fun j _ ne => ite_eq_right fun h => ne (groups.unique j i x h hx)
    · exact fun h => (h (mem_univ i)).elim
  have l (i) (x) (hx : x ∈ L i) := eq i x (mem_union_left _ hx)
  have r (i) (x) (hx : x ∈ R i) := eq i x (mem_union_right _ hx)
  refine ⟨m,fun _ hx => ite_eq_left hx,?_,?_,?_,?_,?_,?_⟩
  · intro i x hx
    rw [eq i x hx]
    exact bounds i x hx
  · exact fun i => (sum_congr rfl (eq i)).trans (mass i)
  · intro i x hx y hy
    rw [l i x hx, l i y hy]
    exact left i x hx y hy
  · intro i x hx y hy
    rw [r i x hx, r i y hy]
    exact right i x hx y hy
  · intro i h
    rw [sum_congr rfl (l i), sum_congr rfl (r i)]
    exact gap i h
  · intro i h
    simp only [sum_sub_distrib] at balance ⊢
    rw [sum_congr rfl (l i), sum_congr rfl (r i)]
    exact balance i h

end MultiTotal.Distribution
