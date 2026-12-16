import MultiType.Side

/-! Local data for the remaining ordinary and paired parts. The lower
bound uses the common scale of the fixed multiplicity extraction.
Count heavily forbidden colors for any positive threshold. -/

namespace MultiTotal.FixedColor

open Finset Slots
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype C] [DecidableEq C] {G : Graph V E} {R : Finset E}

structure Side (P : (G.spanning R).Painting C) (S : Finset V) (bad : V → Finset C)
    (N d : ℕ) (a q t : ℝ) : Prop where
  lower : 7*t*d ≤ (S.card:ℝ)
  upper : (S.card:ℝ) ≤ ((N:ℝ)+2)*d
  degree : ∀ x ∈ S, ((G.star R x).card:ℝ) ≤ a*d
  column : ∀ c, (P.coverage S c:ℝ) ≤ q*d
  covers : ∀ x ∈ S, ∀ c, P.hit c x → c ∈ bad x
  row : ∀ x ∈ S, ((bad x).card:ℝ) ≤ 2*a*d

def trouble (S : Finset V) (bad : V → Finset C) (d : ℕ) (u : ℝ) : Finset C :=
  univ.filter fun c => u*d < ((S.filter fun x => c ∈ bad x).card:ℝ)

variable {P : (G.spanning R).Painting C} {S : Finset V} {bad : V → Finset C}
    {N d : ℕ} {a q t u : ℝ} (h : Side P S bad N d a q t)

theorem rare {c : C} (hc : c ∉ trouble S bad d u) :
    ((S.filter fun x => c ∈ bad x).card:ℝ) ≤ u*d := by
  exact le_of_not_gt (fun e => hc (mem_filter.mpr ⟨mem_univ _,e⟩))

include h in
theorem Side.few (dp : 0 < d) (ap : 0 ≤ a) (up : 0 < u) :
    ((trouble S bad d u).card:ℝ) ≤ 2*((N:ℝ)+2)*a*d/u := by
  let n (c : C) := (S.filter fun x => c ∈ bad x).card
  have eq : (∑ c, n c) = ∑ x ∈ S, (bad x).card := by
    simp only [n,card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by
      simp only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]
  have pay : ((trouble S bad d u).card:ℝ)*(u*d) ≤ ((N:ℝ)+2)*d*(2*a*d) := by
    rw [← nsmul_eq_mul,← sum_const]
    calc
      _ ≤ ∑ c ∈ trouble S bad d u, (n c:ℝ) := sum_le_sum fun _ hc => (mem_filter.mp hc).2.le
      _ ≤ ∑ c, (n c:ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => Nat.cast_nonneg _)
      _ = ∑ x ∈ S, ((bad x).card:ℝ) := by rw [← Nat.cast_sum,eq,Nat.cast_sum]
      _ ≤ ∑ _x ∈ S, 2*a*d := sum_le_sum h.row
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right h.upper (by positivity)
  rw [le_div_iff₀ up]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr dp : (0:ℝ) < d)
  linarith only [pay]

end
end MultiTotal.FixedColor
