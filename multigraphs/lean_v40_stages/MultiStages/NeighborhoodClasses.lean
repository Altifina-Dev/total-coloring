import MultiTotalNext.PadSplit

/-!
## Reserve discrepancy for a union of incidence classes

At an exterior vertex the marked edges to undersized parts can have
different heavy-shore labels. Sum over the labels they actually use.
The resulting error is uniform over the vertices of the host and both
copies in the odd case.
-/

namespace MultiTotal

open Finset TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] [DecidableEq E] {G : Graph V E} {d n j k h : ℕ}
    {R H : Finset E}

namespace Factor

theorem OnOriginal.classes_union {Q : Type} [Fintype Q] [DecidableEq Q] {lab : V → E → Q}
    (split : OnOriginal G R H lab d n j k h) (x : V)
    (P : E → Prop) [DecidablePred P] (same : ∀ e f, lab x e = lab x f → (P e ↔ P f)) :
    |(((G.star R x).filter P).card : ℝ) - share j * ((G.star univ x).filter P).card| ≤
      6 * (Fintype.card Q : ℝ) := by
  let T := (univ.filter P).image (lab x)
  have hits (e : E) : lab x e ∈ T ↔ P e := by
    constructor
    · intro he
      obtain ⟨f, hf, eq⟩ := mem_image.mp he
      exact (same f e eq).mp (mem_filter.mp hf).2
    · intro he
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
  have count (A : Finset E) :
      (((G.star A x).filter P).card : ℝ) = ∑ q ∈ T, (classCount G lab A x q : ℝ) := by
    rw [← Nat.cast_sum]
    unfold classCount
    rw [sum_card_fiberwise_eq_card_filter]
    congr 2
    ext e
    rw [mem_filter, mem_filter, hits]
  rw [count, count, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q _ => split.classes x q).trans ?_)
  rw [sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) (by norm_num)

end Factor

namespace PadClasses

open Factor

variable [Fintype I] {C : PadClasses G I} {τ : ℝ} {lab : V → E → Label τ}

theorem Refines.reserve_marked (ref : C.Refines τ d lab)
    (split : OnOriginal G R H lab d n j k h) (hp : 0 < τ) (x : V) :
    |(((G.star R x).filter (C.marked x)).card : ℝ) -
      share j * ((G.star univ x).filter (C.marked x)).card| ≤ 6 * (400 / τ + 4) :=
  (split.classes_union x _ (ref.mark x)).trans
    (mul_le_mul_of_nonneg_left (label_size hp) (by norm_num))

theorem Refines.reserve_original (ref : C.Refines τ d lab)
    (split : OnOriginal G R H lab d n j k h) (hp : 0 < τ) {x : V} (hx : ¬ C.exterior x) :
    |(((G.star R x).filter C.original).card : ℝ) -
      share j * ((G.star univ x).filter C.original).card| ≤ 6 * (400 / τ + 4) :=
  (split.classes_union x _ (ref.boundary x hx)).trans
    (mul_le_mul_of_nonneg_left (label_size hp) (by norm_num))

theorem Refines.reserve_nonoriginal (ref : C.Refines τ d lab)
    (split : OnOriginal G R H lab d n j k h) (hp : 0 < τ) {x : V} (hx : ¬ C.exterior x) :
    |(((G.star R x).filter fun e => ¬ C.original e).card : ℝ) -
      share j * ((G.star univ x).filter fun e => ¬ C.original e).card| ≤ 6 * (400 / τ + 4) :=
  (split.classes_union x (fun e => ¬ C.original e)
    (fun e f eq => not_congr (ref.boundary x hx e f eq))).trans
      (mul_le_mul_of_nonneg_left (label_size hp) (by norm_num))

end PadClasses
end
end MultiTotal
