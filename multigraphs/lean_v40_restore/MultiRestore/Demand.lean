import MultiRestore.Data
import MultiRestore.Residual

/-! Miss estimates of the selected matchings give all the weighted
tests required by the directed choices. There is no assumption on
which representative pairs were used in the pooled matching. -/

namespace MultiTotal.Restore

open Finset Stage TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V]

open Division Division.Frame

variable {J C : Type} {p q k g N : ℕ} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {P : Plan G J p} {Z : Frame P C}
    {A : Finset E} {F : Fin q → Finset E} {H : Finset (Finset V)}
    {W U : Finset (Finset E)} (s : Z.Selection F k N H W U)

variable {T : Finset (Request V E)} {j : ℕ} {γ : ℝ}

theorem selection_demand (h : Z.Supply A F k)
    (sc : Scale Z.D N q Z.μ g j γ) (sz : Z.n = N*Z.D)
    (one : ∀ x ∈ P.X ∪ P.W, {x} ∈ H) (all : tests G (P.X ∪ P.W) T Z.D ⊆ H) :
    Demand G (P.X ∪ P.W) T (need G (P.X ∪ P.W) s.kept) Z.D N q := by
  let R := P.X ∪ P.W
  have off : ∀ x, x ∉ R → need G R s.kept x = 0 := by
    intro x hx
    rw [need,ite_eq_right hx]
  have pay (B : Finset V) (hb : B ∈ H) (sub : B ⊆ R) :
      (∑ x ∈ B, (need G R s.kept x:ℝ)) ≤ (q:ℝ)/((N:ℝ)*Z.D)*B.card + 17*err Z.D := by
    have est := (abs_le.mp (need_sum s h B hb sub)).2
    rw [sz,Nat.cast_mul,← mul_div_assoc,mul_comm (q:ℝ),mul_div_assoc] at est
    rw [mul_comm _ (B.card:ℝ),add_comm]
    exact sub_le_iff_le_add.mp est
  refine ⟨off,fun x => (need_le _ x).trans sc.qd,?_,?_⟩
  · intro x
    by_cases hx : x ∈ R
    · have h₁ := pay {x} (one x hx) (singleton_subset_iff.mpr hx)
      rw [sum_singleton,card_singleton,Nat.cast_one,mul_one] at h₁
      have cost : (q:ℝ)/((N:ℝ)*Z.D) ≤ 1 := by
        rw [← Nat.cast_mul,div_le_one (Nat.cast_pos.mpr (Nat.mul_pos sc.np sc.dp))]
        exact Nat.cast_le.mpr (sc.qd.trans (Nat.le_mul_of_pos_left _ sc.np))
      have unit : 1 ≤ err Z.D := by simpa [err] using err_mono sc.dp
      change (need G R s.kept x:ℝ) ≤ _
      linarith only [h₁,cost,unit]
    · rw [off x hx,Nat.cast_zero]
      unfold err
      positivity
  · exact fun B hb => pay B (all hb) (tests_sets G R T sc.dp B hb).1

end
end MultiTotal.Restore
