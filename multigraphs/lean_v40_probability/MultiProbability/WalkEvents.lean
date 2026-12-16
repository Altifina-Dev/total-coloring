import MultiTotal.Covariance
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-! A finite union of measurable opening events covers the runs
where the exchange can change the product of the two observations.
Only the open sets need to be measurable in this argument. -/

namespace MultiTotal.Covariance

open Finset MeasureTheory TotalColoring.Selection
open scoped Classical
noncomputable section

variable {Q A : Type} [Fintype Q] [DecidableEq Q] (S : Schedule Q A)

def openSet (T : Finset Q) : Set (Copies Q A) := {z | ∀ q ∈ T, S.either z q}

def connection (U V : Finset Q) (n : ℕ) : Set (Copies Q A) :=
  ⋃ j ∈ range (n+1), ⋃ t ∈ walks S.adj U V j, openSet S (univ.image t)

theorem connection_of_joined {U V : Finset Q} {n : ℕ} {z : Copies Q A}
    (h : S.joined n U V z) : z ∈ connection S U V n := by
  obtain ⟨a,ha,b,hb,link⟩ := h
  obtain ⟨j,hj,t,ht,ht',ok,live⟩ := tuple link
  refine Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),?_⟩
  refine Set.mem_iUnion₂.mpr ⟨t,mem_filter.mpr
    ⟨mem_univ _,ht.symm ▸ ha,ht'.symm ▸ hb,ok⟩,?_⟩
  intro q hq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hq
  exact live i

variable [MeasurableSpace A]

omit [Fintype Q] [DecidableEq Q] in
theorem measurable_openSet (op : ∀ q, MeasurableSet {a | S.opened q a}) (T : Finset Q) :
    MeasurableSet (openSet S T) := by
  have eq : openSet S T = ⋂ q ∈ T, {z : Copies Q A | S.either z q} := by
    ext z
    simp only [openSet,Set.mem_ofPred,Set.mem_iInter]
  rw [eq]
  refine T.measurableSet_biInter fun q _ => ?_
  exact ((op q).preimage ((measurable_pi_apply q).comp measurable_fst)).union
    ((op q).preimage ((measurable_pi_apply q).comp measurable_snd))

theorem measurable_connection (op : ∀ q, MeasurableSet {a | S.opened q a})
    (U V : Finset Q) (n : ℕ) : MeasurableSet (connection S U V n) :=
  (range (n+1)).measurableSet_biUnion fun j _ =>
    (walks S.adj U V j).measurableSet_biUnion fun _ _ => measurable_openSet S op _

theorem connection_le (μ : Measure (Copies Q A)) [IsFiniteMeasure μ]
    (p : Q → ℝ) (bound : ∀ T : Finset Q, μ.real (openSet S T) ≤ ∏ q ∈ T, 2 * p q)
    (U V : Finset Q) (n : ℕ) :
    μ.real (connection S U V n) ≤ pathSum S.adj U V n p := by
  unfold connection pathSum
  refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun j _ => ?_)
  exact (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun t _ => bound _)

end
end MultiTotal.Covariance
