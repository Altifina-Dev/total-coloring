import MultiSide.Plan
import MultiAttach.Branch
import MultiDivision.Averages

/-! A one-vertex replacement or an ordinary replacement with the
specified number of representatives suffices for an ordinary core. -/

namespace MultiTotal.Side

open Finset Attach MultiTotal.Group
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    {p d : ℕ} {θ γ η : ℝ} {S U W : Finset V} {s : ℤ} {paired : Prop}

def limit (d : ℕ) (γ η : ℝ) : ℝ := 1002 + 5000*Real.sqrt η*d/γ

theorem limit_count {a u : ℕ} (sc : Scale p d θ γ η)
    (edges : (a:ℝ) ≤ 2*η*d^2) (size : (u:ℝ) ≤ η*d) :
    (count a p u:ℝ) + 1 ≤ limit d γ η := by
  have pos : 0 < (p:ℝ) := by linarith only [sc.large,sc.pal]
  unfold limit
  linarith only [Graph.late_representatives sc.gp sc.gl sc.en sc.tiny pos sc.pal edges size]

theorem plain_plan (sc : Scale p d θ γ η) (single : ¬paired)
    (empty : G.inside S = ∅) (mass : (incidences G univ S:ℝ) ≤ 2*η*d^2)
    (cap : ∀ v ∈ S, (G.deg v:ℝ) ≤ p/200) :
    LocalPlan G S U W paired s p θ (limit d γ η) := by
  have zero : ((0:ℕ):ℝ) ≤ η*d := by
    rw [Nat.cast_zero]
    exact mul_nonneg sc.en (Nat.cast_nonneg _)
  have size := count_upper sc.gp sc.gl sc.en sc.tiny sc.large sc.pal mass zero
  have bound := limit_count sc mass zero
  by_cases small : 50*incidences G univ S < p
  · have eq : sumAt G S (fun _ => ()) () = incidences G univ S := by
      simp [sumAt,incidences,Graph.deg]
    have low : (sumAt G S (fun _ => ()) ():ℝ) < p/50 := by
      rw [eq]
      have lt : 50 * (incidences G univ S:ℝ) < p := by exact_mod_cast small
      linarith only [lt]
    obtain ⟨F,inst,H,h⟩ := point_available (cut := (G.boundary S).card) θ _ low
    refine ⟨Unit,inferInstance,fun _ => (),F,inst,H,fun e a b => (no_internal G empty e a b).elim,
      h,fun _ => ?_,fun bad => (single bad).elim⟩
    rw [Fintype.card_unit,Nat.cast_one]
    exact le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) bound
  have big := count_lower (incidences G univ S) p 0
  have pp : 0 < (p:ℝ) := by linarith only [sc.large,sc.pal]
  obtain ⟨f,ok⟩ := ordinary_classes G univ (S := S) pp le_rfl cap
  have h := ordinary _ (weight_total G univ S f) ok.1 sc.even size sc.pos
    (by linarith only [sc.small])
  have enough : (p:ℝ)/50 ≤ (G.boundary S).card := by
    rw [← ordinary_cut G empty]
    have le : (p:ℝ) ≤ 50 * (incidences G univ S:ℝ) := by exact_mod_cast le_of_not_gt small
    linarith only [le]
  obtain ⟨F,inst,H,ok'⟩ := ordinary_available h ok.1 enough
    (by rw [Fintype.card_fin]; exact big) (by rwa [Fintype.card_fin])
  refine ⟨_,inferInstance,fun v => some (f v),F,inst,H,fun e a b => (no_internal G empty e a b).elim,
    ?_,fun _ => ?_,fun bad => (single bad).elim⟩
  · rw [sumAt_some,sumAt_eq]
    exact ok'
  · rw [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    exact bound

end
end MultiTotal.Side
