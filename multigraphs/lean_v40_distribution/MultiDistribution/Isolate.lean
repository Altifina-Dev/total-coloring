import MultiDistribution.System

/-! A cut of cost below one cannot split two grouped cores.
If it splits any, it contains only one representative in total. -/

namespace MultiTotal.Distribution.System

open Finset
open scoped Classical

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
  {M : Finset V} {B : I → Finset V} {b : V → ℝ} {a : I → V → V → ℝ}
  {m : V → ℝ} {δ : ℝ} (h : System M B b a m δ) {S : Finset V}
  (cheap : crossing (aggregate a) S + ∑ x ∈ S, m x < 1)

include h cheap

theorem single (i : I) (hit : (B i ∩ S).Nonempty) (out : ¬B i ⊆ S) :
    (∃ x, B i ∩ S = {x}) ∧ 1 - δ ≤ crossing (a i) S := by
  have nonneg : 0 ≤ ∑ x ∈ S, m x := sum_nonneg fun x _ => h.nn x
  have missing : 0 < (B i \ S).card := card_pos.mpr (sdiff_nonempty.mpr out)
  have size : 2 ≤ (B i \ S).card := by
    by_contra! no
    obtain ⟨x,hx⟩ := card_eq_one.mp (show (B i \ S).card = 1 by omega)
    have mem : x ∈ B i := (mem_sdiff.mp (show x ∈ B i \ S by rw [hx]; simp)).1
    have cost := ((h.parts i).last hx).trans (h.cut S i)
    have sum := sum_sdiff (show B i ∩ S ⊆ B i from inter_subset_left) (f := m)
    rw [show B i \ (B i ∩ S) = B i \ S by ext y; simp,hx,sum_singleton] at sum
    have le := h.misses (show B i ∩ S ⊆ S from inter_subset_right)
    linarith only [h.mass i,h.individual i x mem,h.large i x mem,cost,sum,le,cheap]
  have lt : (B i ∩ S).card < 2 := by
    by_contra! ge
    have le := ((h.parts i).cuts S ge size).trans (h.cut S i)
    linarith only [cheap,nonneg,le]
  have := card_pos.mpr hit
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (B i ∩ S).card = 1 by omega)
  have mem := (mem_inter.mp (show x ∈ B i ∩ S by rw [hx]; simp)).1
  exact ⟨⟨x,hx⟩,(h.large i x mem).trans ((h.parts i).one hx)⟩

theorem isolated (i : I) (hit : (B i ∩ S).Nonempty) (out : ¬B i ⊆ S) :
    ∃ x ∈ B i, x ∈ S ∧ S.erase x ⊆ M ∧ b x ≤ crossing (aggregate a) S := by
  obtain ⟨⟨x,hx⟩,le⟩ := h.single cheap i hit out
  have mem := mem_inter.mp (show x ∈ B i ∩ S by rw [hx]; simp)
  have pay := le.trans (h.cut S i)
  refine ⟨x,mem.1,mem.2,?_,((h.parts i).one hx).trans (h.cut S i)⟩
  intro y hy
  obtain ⟨ne,ys⟩ := mem_erase.mp hy
  apply (h.regular y).mpr
  intro j hj
  by_cases same : i = j
  · subst j
    have hxy : y ∈ B i ∩ S := mem_inter.mpr ⟨hj,ys⟩
    exact ne (mem_singleton.mp (hx ▸ hxy))
  by_cases all : B j ⊆ S
  · have total := (h.mass j).trans (h.misses all)
    have w := h.misses (show (∅ : Finset V) ⊆ S from empty_subset _)
    rw [sum_empty] at w
    linarith only [pay,cheap,total,w]
  have second := (h.single cheap j ⟨y,mem_inter.mpr ⟨hj,ys⟩⟩ all).2
  have both := h.two S same
  have nonneg : 0 ≤ ∑ v ∈ S, m v := sum_nonneg fun v _ => h.nn v
  linarith only [cheap,h.small,both,le,second,nonneg]

end MultiTotal.Distribution.System
