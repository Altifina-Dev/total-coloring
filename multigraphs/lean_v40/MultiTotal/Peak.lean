import MultiTotal.Counts
import Mathlib.Tactic.Ring

/-! Section 3, Steps 1 and 2. At a positive maximum of surplus, deleting
an even subset cannot improve the objective. This bounds precisely the odd
sets containing the new vertex in the auxiliary graph. -/

namespace MultiTotal.Graph

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E)

variable {r d p q : ℕ} {S : Finset V}

theorem surplus_eq (r : ℕ) {X : Finset V} (hx : 1 ≤ X.card) :
    G.surplus r X = 2 * ((G.inside X).card : ℤ) - ↑(r * (X.card - 1)) := by
  simp [surplus, Nat.cast_sub hx]

theorem peak_of_not_sparse [Fintype V] (h : ¬ G.Sparse r) : ∃ S, G.Peak r S := by
  unfold Sparse at h
  push Not at h
  obtain ⟨X, odd, size, many⟩ := h
  have pos : 0 < G.surplus r X := by rw [G.surplus_eq _ (by omega)]; omega
  let choices := (univ : Finset (Finset V)).filter fun U => Odd U.card
  obtain ⟨S, hS, best⟩ := exists_max_image choices (G.surplus r)
    ⟨X, mem_filter.mpr ⟨mem_univ _, odd⟩⟩
  have hs := (mem_filter.mp hS).2
  have b (Y : Finset V) (hy : Odd Y.card) := best Y (mem_filter.mpr ⟨mem_univ _, hy⟩)
  have ps := pos.trans_le (b X odd)
  refine ⟨S, hs, ?_, ps, b⟩
  by_contra! sz
  obtain ⟨t, ht⟩ := hs
  obtain ⟨x, eq⟩ := card_eq_one.mp (show S.card = 1 by omega)
  have empty : G.inside S = ∅ := by
    refine eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨_, a, b'⟩ := mem_filter.mp he
    rw [eq, mem_singleton] at a b'
    exact G.ne e (a.trans b'.symm)
  unfold surplus at ps
  rw [empty, eq] at ps
  simp at ps

theorem pos_size (hc : G.Controlled r p) (ho : Odd S.card) (hs : 3 ≤ S.card)
    (h : 0 < G.surplus r S) : r < p * S.card := by
  have bound := hc S ho hs h
  rw [G.surplus_eq _ (by omega)] at h
  by_contra! hle
  have := Nat.mul_le_mul_right (S.card - 1) hle
  omega

variable {G}

theorem Peak.two (h : G.Peak r S) : 2 ≤ G.surplus r S := by
  have pos := h.pos
  obtain ⟨t, ht⟩ := h.odd
  have eq : G.surplus r S = 2 * (((G.inside S).card : ℤ) - r * (t : ℤ)) := by
    unfold surplus
    rw [ht]
    push_cast
    ring
  omega

variable [Fintype V]

theorem Peak.bounds (h : G.Peak r S) (hd : G.delta ≤ d) (hp : 4 ≤ p)
    (hr : r + 3 = d + p) (hc : G.Controlled r p) :
    (G.boundary S).card < 3 * S.card ∧ (G.boundary S).card + S.card + 5 ≤ d + p ∧
    (G.boundary S).card + S.card ≤ d := by
  have small := G.pos_size hc h.odd h.size h.pos
  have sz := h.size
  have bd := G.sum_le_degree S hd
  rw [G.sum_inside] at bd
  have h2 := h.two
  rw [G.surplus_eq _ (by omega)] at h2
  have eq : r * (S.card - 1) + r = r * S.card := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have eq' := congrArg (fun n => n * S.card) hr
  simp only [add_mul] at eq'
  have large := Nat.mul_le_mul_right S.card hp
  have size := Nat.mul_le_mul_left (p - 4) (show 1 ≤ S.card from by omega)
  rw [Nat.mul_one, Nat.sub_mul] at size
  omega

theorem Peak.inner (h : G.Peak r S) (hd : G.delta ≤ d) (hp : 4 ≤ p)
    (hr : r + 3 = d + p) (hc : G.Controlled r p)
    (hq : d + p ≤ q ∨ (2 * S.card ≤ (G.boundary S).card ∧ r + 1 ≤ q)) :
    ∀ X ⊆ S, Odd X.card → 3 ≤ X.card → 2 * (G.inside X).card ≤ q * (X.card - 1) := by
  intro X hx ho hs
  have sz := h.size
  have le := card_le_card hx
  have hrq : r ≤ q := by omega
  by_cases pos : 0 < G.surplus r X
  · have rp := G.pos_size hc ho hs pos
    have cap := hc X ho hs pos
    rcases hq with full | ⟨big, high⟩
    · by_cases lo : p * X.card ≤ d + p
      · exact cap.trans (Nat.mul_le_mul_right _ (lo.trans full))
      have bd := G.sum_le_degree X hd
      rw [G.sum_inside] at bd
      have eq : (d + p) * (X.card - 1) + (d + p) = (d + p) * X.card := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      rw [add_mul d p X.card] at eq
      exact le_trans (by omega) (Nat.mul_le_mul_right (X.card - 1) full)
    · have cmp := h.best X ho
      rw [G.surplus_eq _ (show 1 ≤ X.card by omega), G.surplus_eq _ (by omega)] at cmp
      have bd := G.sum_le_degree S hd
      rw [G.sum_inside] at bd
      have eq : r * (S.card - 1) + r = r * S.card := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      have eq' := congrArg (fun n => n * S.card) hr
      simp only [add_mul] at eq'
      have slope := Nat.mul_le_mul_left (p - 1) le
      rw [Nat.sub_mul, Nat.sub_mul, one_mul, one_mul] at slope
      have ps := Nat.mul_le_mul_right S.card hp
      have px := Nat.mul_le_mul_right X.card hp
      apply le_trans _ (Nat.mul_le_mul_right (X.card - 1) high)
      rw [add_mul, one_mul]
      omega
  · rw [G.surplus_eq _ (by omega)] at pos
    exact le_trans (by omega) (Nat.mul_le_mul_right (X.card - 1) hrq)

theorem Peak.apex (h : G.Peak r S) (hd : G.delta ≤ d) (hr : d + 1 ≤ r)
    (hq : d + 1 ≤ q) :
    ∀ Z ⊆ S, Even Z.card →
      2 * ((G.inside Z).card + (G.boundary S ∩ G.boundary Z).card + Z.card) ≤ q * Z.card := by
  intro Z hz he
  have odd : Odd (S \ Z).card := by
    rw [card_sdiff_of_subset hz]
    obtain ⟨a, ha⟩ := h.odd
    obtain ⟨b, hb⟩ := he
    have := card_le_card hz
    exact ⟨a - b, by omega⟩
  have best := h.best _ odd
  have eq : ((S \ Z).card : ℤ) = S.card - (Z.card : ℤ) := by
    rw [card_sdiff_of_subset hz, Nat.cast_sub (card_le_card hz)]
  have lost : r * Z.card + 2 * (G.inside (S \ Z)).card ≤ 2 * (G.inside S).card := by
    unfold surplus at best
    rw [eq] at best
    have h' : (r : ℤ) * Z.card + 2 * (G.inside (S \ Z)).card ≤ 2 * (G.inside S).card := by
      linarith
    exact_mod_cast h'
  have count := G.sum_subset hz
  have bound := G.sum_le_degree Z hd
  have a := Nat.mul_le_mul_right Z.card hr
  have b := Nat.mul_le_mul_right Z.card hq
  rw [add_mul, one_mul] at a b
  omega

end
end MultiTotal.Graph
