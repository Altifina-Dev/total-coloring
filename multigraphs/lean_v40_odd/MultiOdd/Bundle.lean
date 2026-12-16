import MultiTotal.Density
import Mathlib.Data.Finset.Prod

/-!
For a cut each crossing edge name determines its ordered pair of endpoints
by putting the vertex in the cut set first. Thus a family of bundles can
be counted without identifying any of the parallel copies.
-/

namespace MultiTotal.Odd

open Finset Graph
open scoped Classical
noncomputable section

variable {V E C D : Type} [Fintype E] [Fintype C] [Fintype D]
    (H : Graph V E) (f : C ↪ V) (g : D ↪ V) (U : Finset V)

def present : Finset C := univ.filter (fun i => f i ∈ U)

@[simp] theorem mem_present {i : C} : i ∈ present f U ↔ f i ∈ U := by
  simp [present]

def crossing : Finset E :=
  (present f U ×ˢ (univ \ present g U)).biUnion fun p => H.bundle (f p.1) (g p.2)

theorem mem_crossing {e : E} :
    e ∈ crossing H f g U ↔ ∃ i j, f i ∈ U ∧ g j ∉ U ∧ e ∈ H.bundle (f i) (g j) := by
  simp only [crossing,mem_biUnion,Prod.exists,mem_product,mem_sdiff,mem_univ,true_and,
    mem_present,and_assoc]

theorem crossing_subset : crossing H f g U ⊆ H.boundary U := by
  intro e he
  obtain ⟨i,j,hi,hj,b⟩ := (mem_crossing H f g U).mp he
  rw [boundary,mem_filter,and_iff_right (mem_univ _)]
  simp only [bundle,Inc] at b
  grind

theorem crossing_unique {x y x' y' : V} {e : E}
    (hx : x ∈ U) (hy' : y' ∉ U)
    (b : e ∈ H.bundle x y) (b' : e ∈ H.bundle x' y') : x = x' ∧ y = y' := by
  simp only [bundle,Inc] at b b'
  grind

theorem crossing_card :
    (crossing H f g U).card =
      ∑ p ∈ present f U ×ˢ (univ \ present g U), (H.bundle (f p.1) (g p.2)).card := by
  apply card_biUnion
  intro p hp q hq ne
  simp only [mem_coe,mem_product,mem_sdiff,mem_univ,true_and,mem_present] at hp hq
  apply disjoint_left.mpr
  intro e bp bq
  obtain ⟨h₁,h₂⟩ := crossing_unique H U hp.1 hq.2 bp bq
  exact ne (Prod.ext (f.injective h₁) (g.injective h₂))

theorem crossing_count {t : ℕ}
    (h : ∀ i j, f i ∈ U → g j ∉ U → t ≤ (H.bundle (f i) (g j)).card) :
    t * ((present f U).card * (Fintype.card D - (present g U).card)) ≤
      (crossing H f g U).card := by
  rw [crossing_card]
  calc
    _ = ∑ _p ∈ present f U ×ˢ (univ \ present g U), t := by
      rw [sum_const,nsmul_eq_mul,card_product,card_sdiff_of_subset (subset_univ _),
        card_univ,Nat.mul_comm t,Nat.cast_id]
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      simp only [mem_product,mem_sdiff,mem_univ,true_and,mem_present] at hp
      exact h p.1 p.2 hp.1 hp.2

theorem ordinary_count {t : ℕ}
    (h : ∀ i j, i ≠ j → t ≤ (H.bundle (f i) (f j)).card) :
    t * ((present f U).card * (Fintype.card C - (present f U).card)) ≤
      (crossing H f f U).card := by
  apply crossing_count
  intro i j hi hj
  exact h i j fun eq => hj (eq ▸ hi)

end
end MultiTotal.Odd
