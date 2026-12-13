import TotalColoring.Contacts

/-! A colour has at most one heavy exterior contact at a fixed part.
Its light contacts cover at most their total number of incidences. -/

namespace TotalColoring.Extraction

open Finset
open scoped Classical

variable {V C : Type} (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq C]
    {d : ℕ} {θ ν μ : ℝ} {S X : Finset V} {parts : Finset (Finset V)}
    (hd : 0 < d) (f : ↥X → C)
    (proper : ∀ x y, (constraint G d θ X parts).Adj x.val y.val → f x ≠ f y)
    (hs : S ∈ parts) (c : C)
    (per : ∀ x ∈ X, degreeTo G S x ≤ (1 - μ) * d) (hμ : μ ≤ 1)
    (light : (∑ x : X, if f x = c then
      (if degreeTo G S x.val / d ≤ θ then degreeTo G S x.val / d else 0) else 0) ≤ 2 * ν)

include hd proper hs per hμ light

theorem contact_bound :
    ((S.filter fun v => ∃ x : X, f x = c ∧ G.Adj v x.val).card : ℝ) ≤
      (1 - μ + 2 * ν) * d := by
  let U := univ.filter fun x : X => f x = c
  let a (x : X) := degreeTo G S x.val
  let H := U.filter fun x => θ < a x / d
  let low (x : X) := if a x / d ≤ θ then a x / d else 0
  have pos : 0 < (d : ℝ) := by exact_mod_cast hd
  have one : H.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨colx, bx⟩ := mem_filter.mp hx
    obtain ⟨coly, by'⟩ := mem_filter.mp hy
    by_contra ne
    have adj : (constraint G d θ X parts).Adj x.val y.val :=
      ⟨x.property, y.property, fun eq => ne (Subtype.ext eq),
        .inr ⟨S, hs, (lt_div_iff₀ pos).mp bx, (lt_div_iff₀ pos).mp by'⟩⟩
    exact proper x y adj ((mem_filter.mp colx).2.trans (mem_filter.mp coly).2.symm)
  have heavy : ∑ x ∈ H, a x ≤ (1 - μ) * d := by
    refine le_trans (sum_le_sum (s := H) (fun x _ => per x.val x.property)) ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr hμ) pos.le) (by exact_mod_cast one)
  have small : ∑ x ∈ U, low x ≤ 2 * ν := by
    rw [← sum_filter] at light
    exact light
  have split : ∑ x ∈ U, a x = (∑ x ∈ H, a x) + (∑ x ∈ U, low x) * d := by
    unfold H
    rw [sum_filter (fun x => θ < a x / d), sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : a x / d ≤ θ
    · simp [low, h, not_lt.mpr h, div_mul_cancel₀ _ pos.ne']
    · simp [low, h, lt_of_not_ge h]
  have sub : (S.filter fun v => ∃ x : X, f x = c ∧ G.Adj v x.val) ⊆
      U.biUnion (fun x => S.filter (G.Adj x.val)) := by
    intro v hv
    obtain ⟨inside, x, color, adj⟩ := mem_filter.mp hv
    exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, color⟩,
      mem_filter.mpr ⟨inside, adj.symm⟩⟩
  refine le_trans (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  change ∑ x ∈ U, a x ≤ _
  rw [split, add_mul]
  exact add_le_add heavy (mul_le_mul_of_nonneg_right small pos.le)

theorem contact_half (small : 4 * ν ≤ μ) :
    ((S.filter fun v => ∃ x : X, f x = c ∧ G.Adj v x.val).card : ℝ) ≤
      (1 - μ / 2) * d :=
  (contact_bound G hd f proper hs c per hμ light).trans
    (mul_le_mul_of_nonneg_right (by linarith only [small]) (by positivity))

end TotalColoring.Extraction
