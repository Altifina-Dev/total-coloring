import MultiDivision.Exclude
import MultiDivision.Incidences

/-! A boundary name forbids its own color at each incident vertex.
When its other endpoint is exterior the name can forbid one further
color there. Neighbors are counted without multiplicity. -/

namespace MultiTotal.Owners

open Finset
open scoped Classical
noncomputable section

variable {V E C : Type} (G : Graph V E) [DecidableRel G.underlying.Adj]
    {R : Finset E} [Fintype C] (A : (G.spanning R).Painting C) {O : Finset V}
    (f : ↥O → C)

def forbidden (x : V) : Finset C :=
  univ.filter fun i => A.hit i x ∨ ∃ y : O, f y = i ∧ G.underlying.Adj x y.val

@[simp] theorem mem_forbidden {x : V} {i : C} :
    i ∈ forbidden G A f x ↔ A.hit i x ∨ ∃ y : O, f y = i ∧ G.underlying.Adj x y.val :=
  mem_filter.trans (and_iff_right (mem_univ i))

theorem forbidden_card (full : ∀ y ∈ O, ∀ e, G.Inc y e → e ∈ R) (x : V) :
    (forbidden G A f x).card ≤ 2*(G.star R x).card := by
  let N := univ.filter (fun y : ↥O => G.underlying.Adj x y.val)
  have size : N.card ≤ (G.star R x).card := by
    refine le_trans ?_ (card_image_le (s := G.star R x) (f := G.other x))
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro y hy
    obtain ⟨ne,e,hx,he⟩ := (mem_filter.mp hy).2
    refine mem_image.mpr ⟨e,G.mem_star.mpr ⟨full _ y.property e he,hx⟩,?_⟩
    unfold Graph.other
    split <;> grind [Graph.Inc]
  have sub : forbidden G A f x ⊆ (univ.filter fun i => A.hit i x) ∪ N.image f := by
    intro i hi
    rcases (mem_forbidden G A f).mp hi with hit | ⟨y,eq,adj⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hit⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,adj⟩,eq⟩)
  refine ((card_le_card sub).trans (card_union_le _ _)).trans ?_
  rw [A.hit_card,G.spanning_deg,two_mul]
  exact Nat.add_le_add le_rfl (card_image_le.trans size)

theorem forbidden_total (full : ∀ y ∈ O, ∀ e, G.Inc y e → e ∈ R) (S : Finset V) :
    (∑ x ∈ S, (forbidden G A f x).card) ≤ 2 * Group.incidences G R S := by
  rw [Group.incidences,mul_sum]
  exact sum_le_sum fun x _ => forbidden_card G A f full x

variable [DecidableEq C]

theorem forbidden_color (S : Finset V) (i : C) :
    ((S.filter fun x => i ∈ forbidden G A f x).card : ℝ) ≤
      A.coverage S i + Bits.reached G.underlying f S i := by
  have sub : S.filter (fun x => i ∈ forbidden G A f x) ⊆
      S.filter (A.hit i) ∪ S.filter (fun x => ∃ y : O, f y = i ∧ G.underlying.Adj x y.val) := by
    intro x hx
    obtain ⟨hs,hi⟩ := mem_filter.mp hx
    rcases (mem_forbidden G A f).mp hi with hit | ext
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,hit⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,ext⟩)
  rw [Graph.Painting.coverage,Bits.reached,← Nat.cast_add]
  exact Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _))

theorem forbidden_sum (S : Finset V) :
    (∑ i, (S.filter fun x => i ∈ forbidden G A f x).card) =
      ∑ x ∈ S, (forbidden G A f x).card := by
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by
    simp only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]

/-- Count colors forbidden at more than one hundredth of the degree
many vertices of the given part. -/
theorem forbidden_many (full : ∀ y ∈ O, ∀ e, G.Inc y e → e ∈ R)
    {d : ℕ} {S : Finset V} {b : ℝ} (hd : 0 < d)
    (mass : (Group.incidences G R S : ℝ) ≤ b*d^2) :
    ((univ.filter fun i => (d:ℝ)/100 <
      ((S.filter fun x => i ∈ forbidden G A f x).card : ℝ)).card : ℝ) ≤ 200*b*d := by
  let n (i : C) := (S.filter fun x => i ∈ forbidden G A f x).card
  let bad := univ.filter fun i => (d:ℝ)/100 < n i
  have top : (∑ i, (n i : ℝ)) ≤ 2 * (Group.incidences G R S : ℝ) := by
    unfold n
    rw [← Nat.cast_sum,forbidden_sum]
    exact_mod_cast forbidden_total G A f full S
  have paid : (bad.card : ℝ) * (d/100:ℝ) ≤ 2 * (Group.incidences G R S : ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ top
    exact (sum_le_sum (s := bad) (g := fun i => (n i : ℝ))
      (fun i hi => (mem_filter.mp hi).2.le)).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _))
  change (bad.card:ℝ) ≤ _
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hd : (0:ℝ) < d)
  linarith only [paid,mass]

end
end MultiTotal.Owners
