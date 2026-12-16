import MultiSlot.Unused
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators

/-! Hall placement for unused slots. A bounded subfamily supplies
enough choices for every small set of vertices. Larger sets have
access to every slot by the column bound, even for colors with
many prescribed copies. -/

namespace MultiTotal.Slots

open Finset
open scoped Classical

variable {V C : Type} [Fintype C] [DecidableEq C]

private theorem fiber (U : C → ℕ) (c : C) :
    (univ.filter fun y : Σ i, Fin (U i) => y.1 = c).card = U c := by
  symm
  calc
    _ = (univ : Finset (Fin (U c))).card := by simp
    _ = _ := by
      apply card_bij (fun i _ => (⟨c,i⟩ : Σ j, Fin (U j)))
      · exact fun i _ => mem_filter.mpr ⟨mem_univ _,rfl⟩
      · intro i _ j _ eq
        exact eq_of_heq (Sigma.mk.inj eq).2
      · rintro ⟨j,i⟩ h
        have eq : j = c := (mem_filter.mp h).2
        subst j
        exact ⟨i,mem_univ _,rfl⟩

private theorem choices (U T : C → ℕ) (D : Finset C) {b r : ℝ} {k : ℕ}
    (sub : ∀ c, T c ≤ U c) (cap : ∀ c, T c ≤ k)
    (room : b+k*r ≤ ∑ c, (T c : ℝ)) (row : (D.card : ℝ) ≤ r) :
    b ≤ ((univ.filter fun y : Σ i, Fin (U i) => y.1 ∉ D).card : ℝ) := by
  have loss : (∑ c ∈ D, (T c : ℝ)) ≤ k*r := by
    refine (sum_le_sum (s := D) fun c _ => (Nat.cast_le (α := ℝ)).mpr (cap c)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left row (Nat.cast_nonneg _)
  have keep : b ≤ ∑ c ∈ Dᶜ, (T c : ℝ) := by
    rw [← sum_add_sum_compl D] at room
    linarith only [room,loss]
  have count : (∑ c ∈ Dᶜ, T c) ≤ (univ.filter fun y : Σ i, Fin (U i) => y.1 ∉ D).card := by
    have eq := sum_card_fiberwise_eq_card_filter univ Dᶜ (fun y : Σ i, Fin (U i) => y.1)
    simp only [mem_compl,fiber] at eq
    exact (sum_le_sum fun c _ => sub c).trans_eq eq
  exact keep.trans (by exact_mod_cast count)

theorem place_unused [Nonempty C] (S : Finset V) (U : C → ℕ) (ban : V → Finset C)
    {b r : ℝ} {k : ℕ} (total : (∑ c, U c) = S.card)
    (col : ∀ c, ((S.filter fun x => c ∈ ban x).card : ℝ) ≤ b)
    (row : ∀ x ∈ S, ((ban x).card : ℝ) ≤ r)
    (room : ∃ T : C → ℕ, (∀ c, T c ≤ U c) ∧ (∀ c, T c ≤ k) ∧
      b+k*r ≤ ∑ c, (T c : ℝ)) :
    ∃ unused : V → C, (∀ x ∈ S, unused x ∉ ban x) ∧
      ∀ c, (S.filter fun x => unused x = c).card = U c := by
  obtain ⟨T,sub,cap,budget⟩ := room
  let Y := Σ i, Fin (U i)
  let allowed (x : S) := univ.filter fun y : Y => y.1 ∉ ban x.val
  have size : Fintype.card Y = S.card := by
    simpa [Y,Fintype.card_sigma] using total
  have hall (A : Finset ↥S) : A.card ≤ (A.biUnion allowed).card := by
    by_cases empty : A = ∅
    · simp [empty]
    by_cases small : (A.card : ℝ) ≤ b
    · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
      have enough : b ≤ ((allowed x).card : ℝ) :=
        choices U T (ban x.val) sub cap budget (row x.val x.property)
      exact ((Nat.cast_le (α := ℝ)).mp (small.trans enough)).trans
        (card_le_card fun _ h => mem_biUnion.mpr ⟨x,hx,h⟩)
    have full : A.biUnion allowed = univ := by
      apply eq_univ_of_forall
      intro y
      by_contra miss
      have bound : A.card ≤ (S.filter fun x => y.1 ∈ ban x).card := by
        apply card_le_card_of_injOn Subtype.val
        · intro x hx
          refine mem_filter.mpr ⟨x.property,?_⟩
          by_contra avoid
          exact miss (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,avoid⟩⟩)
        · exact fun _ _ _ _ eq => Subtype.ext eq
      exact small ((Nat.cast_le.mpr bound).trans (col y.1))
    rw [full,card_univ,size]
    exact (card_le_univ A).trans_eq (Fintype.card_coe S)
  obtain ⟨f,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' allowed).mp hall
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [size,Fintype.card_coe]⟩).surjective
  let g (x : V) := if hx : x ∈ S then (f ⟨x,hx⟩).1 else Classical.arbitrary C
  have eq (x : V) (hx : x ∈ S) : g x = (f ⟨x,hx⟩).1 := dite_eq_left hx
  refine ⟨g,fun x hx => ?_,fun c => ?_⟩
  · rw [eq x hx]
    exact (mem_filter.mp (ok ⟨x,hx⟩)).2
  · rw [← fiber U c]
    apply card_bij (fun x hx => f ⟨x,(mem_filter.mp hx).1⟩)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(eq x (mem_filter.mp hx).1).symm.trans (mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ same => congrArg Subtype.val (inj same)
    · intro y hy
      obtain ⟨x,rfl⟩ := onto y
      exact ⟨x.val,mem_filter.mpr ⟨x.property,(eq x.val x.property).trans (mem_filter.mp hy).2⟩,rfl⟩

end MultiTotal.Slots
