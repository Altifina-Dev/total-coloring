import MultiSwitch.Balance
import MultiMain.ImbalanceTests
import MultiRestore.Outcome

/-! Bounds on the unmatched deficits after pairing on a padding
graph. Counts on the two sides are compared only for the same
erasures, using a directed test in each direction. -/

namespace MultiTotal.Switch

open Finset Stage Restore TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [veq : DecidableEq V] [DecidableEq E]
    {G : Graph V E} {A D B : Finset E} {R L Z : Finset V}
    {Q : V → Finset E} {m : V → ℕ} {T : Finset (Request V E)}
    {d N q μ : ℕ} {γ β : ℝ}

theorem difference (a : Chosen G A D R T m Q d N q μ γ)
    (dp : 0 < d) (np : 8 ≤ N) (qd : q ≤ d)
    (bn : 0 ≤ β) (bs : β ≤ 1) (gp : 0 < γ) (gl : γ ≤ 1)
    (order : Z.card ≤ L.card) (offset : (L.card:ℝ)-Z.card ≤ β*d+2)
    (cross : Opposite G D B L Z)
    (out : ⟨L ∪ Z,B,true⟩ ∈ T) (into : ⟨L ∪ Z,B,false⟩ ∈ T)
    (vol : ((∑ x ∈ L ∪ Z, (G.star B x).card:ℕ):ℝ) ≤ β*(d:ℝ)^2+d)
    (left : |(∑ x ∈ L, (m x:ℝ)) - q*((L.card:ℝ)/((N*d:ℕ):ℝ))| ≤ 17*err d)
    (right : |(∑ x ∈ Z, (m x:ℝ)) - q*((Z.card:ℝ)/((N*d:ℕ):ℝ))| ≤ 17*err d) :
    |(deficits G Q L:ℝ) - deficits G Q Z| ≤ unmatched d q γ β := by
  rw [← mul_div_assoc] at left right
  have balance : |(deficits G Q L : ℝ) - deficits G Q Z + (∑ x ∈ L, (m x:ℝ)) -
      ∑ x ∈ Z, (m x:ℝ)| ≤ (tally Q (leave B (L ∪ Z)):ℝ) + tally Q (enter G B (L ∪ Z)) := by
    have eq : veq = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
    rw [eq]
    exact a.erase.imbalance L Z B cross
  exact side_cost dp np qd bn gp gl order offset balance
    left right (a.aggregate _ out β bn bs vol) (a.aggregate _ into β bn bs vol)

omit [DecidableEq V] in
theorem total (a : Chosen G A D R T m Q d N q μ γ)
    (sub : L ⊆ R) (hit : recv D L ∈ T) (size : L.card ≤ 2002*N*d)
    (gp : 0 < γ) (small : 2002*(N:ℝ)*d*Restore.rate d N q μ γ + err d ≤ (d:ℝ)/(Real.log d)^5) :
    (deficits G Q L:ℝ) ≤ (d:ℝ)/(Real.log d)^5 := by
  have ds : (deficits G Q L:ℝ) ≤ ∑ x ∈ L, ((incoming G Q x).card:ℝ) := by
    rw [← Nat.cast_sum,Nat.cast_le]
    exact sum_le_sum fun _ _ => card_le_card sdiff_subset
  have en : 0 ≤ err d := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have rn : 0 ≤ Restore.rate d N q μ γ := by unfold Restore.rate; positivity
  apply (ds.trans (a.incoming_bound L sub hit)).trans
  refine le_trans (add_le_add ?_ le_rfl) small
  rw [mul_comm (Restore.rate d N q μ γ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) rn

omit [DecidableEq V] in
theorem total_le (a : Chosen G A D R T m Q d N q μ γ)
    (sub : L ⊆ R) (hit : recv D L ∈ T) (size : L.card ≤ 2002*N*d)
    (gp : 0 < γ) (small : 2002*(N:ℝ)*d*Restore.rate d N q μ γ + err d ≤ (d:ℝ)/(Real.log d)^5)
    (lg : 1 ≤ Real.log d) :
    deficits G Q L ≤ d := by
  have one := one_le_pow₀ lg (n := 5)
  exact Nat.cast_le (α := ℝ) |>.mp ((total a sub hit size gp small).trans
    (div_le_self (Nat.cast_nonneg _) one))

end
end MultiTotal.Switch
