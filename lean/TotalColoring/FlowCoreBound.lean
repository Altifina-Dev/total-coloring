import TotalColoring.FlowCoreScale
import TotalColoring.FlowEnds

/-! Passing from the count of selected transfers to the count of
distinct ordinary endpoints can only decrease each bound. -/

namespace TotalColoring.Flow

open Finset
open scoped Classical

variable {V C : Type} [Fintype C] {S : C → Finset V} {n : ℕ}

theorem sum_coreColor (x : Index S → Pick V n) (X : Finset V) :
    ∑ c, (coreColor x X c).card = (coreAll x X).card := by
  have eq (c : C) : coreColor x X c = (coreAll x X).filter (fun i => i.1 = c) := by
    ext i
    simp [coreColor, coreAll, and_comm]
  simp_rw [eq]
  simpa using sum_card_fiberwise_eq_card_filter (coreAll x X) univ (fun i => i.1)

theorem mem_coreColor (x : Index S → Pick V n) (X : Finset V) (c : C) (i : Index S) :
    i ∈ coreColor x X c ↔ i.1 = c ∧ (x i).2.isSome ∧ (x i).1 ∈ X := by
  simp [coreColor]

variable {K : Finset (Finset V)} {k l : ↥K → ℕ} {x : Index S → Pick V n}

theorem CoreCounts.strict {m : ↥K → ℝ} {d : ℕ} {κ : ℝ}
    (h : CoreCounts K (fun X => 9 * ⌈m X / d⌉₊) (fun X => ⌈κ * m X / 2⌉₊ - 1) x)
    (X : K) (dp : 0 < d) (mp : 0 < m X) (kp : 0 < κ) :
    (∀ c, (coreColor x X.val c).card < 10 * ⌈m X / d⌉₊) ∧
      ((coreAll x X.val).card : ℝ) < κ * m X / 2 := by
  constructor
  · intro c
    have pos : 0 < ⌈m X / d⌉₊ :=
      Nat.cast_pos.mp ((div_pos mp (Nat.cast_pos.mpr dp)).trans_le (Nat.le_ceil _))
    have bound : (coreColor x X.val c).card ≤ 9 * ⌈m X / d⌉₊ := h.1 X c
    omega
  · have pos : 0 < κ * m X / 2 := by positivity
    have first : 0 < ⌈κ * m X / 2⌉₊ := Nat.cast_pos.mp (pos.trans_le (Nat.le_ceil _))
    refine lt_of_le_of_lt (Nat.cast_le.mpr (h.2 X)) ?_
    rw [Nat.cast_sub first, Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one pos.le]

variable [DecidableEq V]

theorem ends_core_le (x : Index S → Pick V n) (live X : Finset V) (c : C) :
    (ends live x c ∩ X).card ≤ (coreColor x X c).card := by
  refine le_trans (card_le_card ?_) (card_image_le (f := fun i => (x i).1))
  intro y hy
  obtain ⟨hl, hx⟩ := mem_inter.mp hy
  obtain ⟨i, col, eq, long⟩ := ends_cover live x c y hl
  exact mem_image.mpr ⟨i, (mem_coreColor _ _ _ _).mpr ⟨col, long, eq.symm ▸ hx⟩, eq⟩

theorem CoreCounts.ends_color (h : CoreCounts K k l x) (live : Finset V) (X : K) (c : C) :
    (ends live x c ∩ X.val).card ≤ k X := (ends_core_le x live X.val c).trans (h.1 X c)

theorem CoreCounts.ends_total (h : CoreCounts K k l x) (live : Finset V) (X : K) :
    ∑ c, (ends live x c ∩ X.val).card ≤ l X := by
  refine le_trans (sum_le_sum (fun c _ => ends_core_le x live X.val c)) ?_
  rw [sum_coreColor]
  exact h.2 X

theorem CoreCounts.ends_strict {m : ↥K → ℝ} {d : ℕ} {κ : ℝ}
    (h : CoreCounts K (fun X => 9 * ⌈m X / d⌉₊) (fun X => ⌈κ * m X / 2⌉₊ - 1) x)
    (live : Finset V) (X : K) (dp : 0 < d) (mp : 0 < m X) (kp : 0 < κ) :
    (∀ c, (ends live x c ∩ X.val).card < 10 * ⌈m X / d⌉₊) ∧
      ((∑ c, (ends live x c ∩ X.val).card : ℕ) : ℝ) < κ * m X / 2 := by
  obtain ⟨each, total⟩ := h.strict X dp mp kp
  refine ⟨fun c => lt_of_le_of_lt (ends_core_le x live X.val c) (each c),
    lt_of_le_of_lt (Nat.cast_le.mpr ?_) total⟩
  rw [← sum_coreColor]
  exact sum_le_sum fun c _ => ends_core_le x live X.val c

end TotalColoring.Flow
