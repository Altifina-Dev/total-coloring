import MultiFactors.Ground
import MultiFactors.Track
import MultiFactors.Names

/-! Transfer from division tests to the comparisons on an arbitrary
region. An artificial edge cannot lie inside the low part of a
region, since the region is confined to one copy. -/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer Factor
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    {F : Finset E} {k : ℕ}


variable [Fintype E] [Fintype J]

structure Original : Prop where
  size : ∀ i, (T.D:ℝ) / (2 * T.μ) ≤ T.size i
  high : ∀ I X, Region (T.copies T.A T.D) I X →
    (((T.cells T.A T.D).high I).card:ℝ) ≤ T.h
  cap : ∀ I X, Region (T.copies T.A T.D) I X →
    cut G T.A ((T.cells T.A T.D).U I) / T.D ≤ T.cap
  low : ∀ I X, Region (T.copies T.A T.D) I X → ∀ x ∈ (T.cells T.A T.D).Y X,
    links G T.A x ((T.cells T.A T.D).U I) / T.D ≤ 0.76
  dense : ∀ I X, Region (T.copies T.A T.D) I X → (0.001:ℝ) * T.D ≤ (T.μ:ℝ)*X.card →
    T.wide ≤ cut G T.A ((T.layer T.A T.D).reps I ∪ X) / T.D
  odd : ∀ I X, Region (T.copies T.A T.D) I X → Odd ((T.layer T.A T.D).reps I ∪ X).card →
    1 - (T.layer T.A T.D).volume I - (X.card:ℝ)/T.D ≤
      cut G T.A ((T.layer T.A T.D).reps I ∪ X) / T.D

variable {T} {j : ℕ} {b η : ℝ} {I : Finset J} {X : Finset V}

omit [Fintype E] [Fintype J] in
theorem region (r : Region (T.copies F k) I X) : Region (T.copies T.A T.D) I X :=
  ⟨r.group,r.few,r.small,r.regular,r.outside,r.copy⟩

omit [Fintype E] in
theorem low (r : Region (T.copies F k) I X) :
    (T.cells F k).Y X ⊆ P.X := by
  intro x hx
  obtain ⟨a,u⟩ := mem_sdiff.mp hx
  refine (mem_union.mp (r.regular a)).resolve_right ?_
  intro hw
  apply u
  cases h : P.cell x with
  | none => exact (disjoint_left.mp P.sep ((P.cells x).mp h) hw).elim
  | some i => exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hw,h⟩⟩

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype J] in
private theorem inside_ends {S : Finset V} {e : E} (h : e ∈ G.inside S) :
    G.a e ∈ S ∧ G.b e ∈ S := (mem_filter.mp h).2

theorem on_copy (r : Region (T.copies F k) I X) (legal : T.Legal F) :
    inner G (T.copies F k).H ((T.cells F k).Y X) =
      TotalColoring.Split.mass F (inSet G ((T.cells F k).Y X)) := by
  rw [mass_card,inner]
  apply congrArg (fun A : Finset E => (A.card:ℝ))
  ext e
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨ha,(mem_filter.mp hb).1⟩
  intro h
  obtain ⟨ha,he⟩ := mem_inter.mp h
  obtain ⟨a,d⟩ := inside_ends ha
  refine mem_inter.mpr ⟨ha,mem_filter.mpr ⟨he,(legal.tags e he).mpr ?_⟩⟩
  exact r.copy _ (mem_union_right _ (mem_sdiff.mp a).1) _
    (mem_union_right _ (mem_sdiff.mp d).1)

omit [Fintype J] in
theorem Track.link_bound (h : T.Track F k j b T.ε) (o : T.Ground j b η) (few : I.card ≤ j)
    {x : V} (hx : x ∈ P.X ∨ x ∈ P.W) :
    |links G (T.copies F k).H x ((T.cells F k).U I)/k -
      links G T.A x ((T.cells F k).U I)/T.D| ≤ T.l := by
  have eq := T.links_sum (F := F) (k := k) T.A I hx
  rw [show T.A.filter P.realEdge = T.A from filter_eq_self.mpr o.real] at eq
  change |links G (F.filter P.realEdge) x ((T.cells F k).U I)/k -
    links G T.A x ((T.cells F k).U I)/T.D| ≤ T.l
  rw [T.links_sum F I hx,eq,sum_div,sum_div,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (fun i (_ : i ∈ I) => h.into x hx i)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few) o.en).trans o.drift

theorem Track.comparison (h : T.Track F k j b T.ε) (o : T.Ground j b η)
    (legal : T.Legal F) (old : T.Original) :
    Comparison (T.cells F k) (T.budget F k) := by
  refine ⟨old.size,(fun I X r => old.high I X (region r)),
    (fun I X r => old.cap I X (region r)),(fun I X r => old.low I X (region r)),
    (fun I X r => old.dense I X (region r)),(fun I X r => old.odd I X (region r)),?_,?_,?_⟩
  · intro I X r x hx
    apply h.link_bound o (le_trans r.few o.many)
    rcases mem_union.mp hx with a | a
    · exact mem_union.mp (r.regular a)
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp a
    exact Or.inr (mem_filter.mp hi).1
  · intro I X r
    have size : ((T.cells F k).Y X).card ≤ T.n :=
      (card_le_card sdiff_subset).trans ((Nat.le_add_right _ _).trans r.small)
    have m := h.induced _ (low r) size
    rw [← on_copy r legal,mass_card G T.A] at m
    exact m
  · intro I X r
    have small : I.card ≤ j := le_trans r.few o.many
    have eq := T.wall (k := T.D) (F := T.A) I
    change P.wall T.A I = cut G (T.A.filter P.realEdge) ((T.cells F k).U I) at eq
    rw [show T.A.filter P.realEdge = T.A from filter_eq_self.mpr o.real] at eq
    have m := h.cuts I small
    rw [T.wall (k := k) (F := F) I,eq] at m
    exact m.trans (add_le_add
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) o.bn).trans o.absolute) le_rfl)

end
end MultiTotal.Division.Frame
