import MultiType.Scale
import MultiSlot.PairedTotal
import MultiSlot.UnusedPalette

/-! Local data shared by the two types of remaining cores. -/

namespace MultiTotal.Typed

open Finset Slots
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype C] [DecidableEq C] {G : Graph V E} {R : Finset E}

structure Side (P : (G.spanning R).Painting C) (S : Finset V) (bad : V → Finset C)
    (N d : ℕ) (a q : ℝ) : Prop where
  lower : 0.49*d ≤ (S.card:ℝ)
  upper : (S.card:ℝ) ≤ ((N:ℝ)+2)*d
  degree : ∀ x ∈ S, ((G.star R x).card:ℝ) ≤ a*d
  column : ∀ c, (P.coverage S c:ℝ) ≤ q*d
  covers : ∀ x ∈ S, ∀ c, P.hit c x → c ∈ bad x
  row : ∀ x ∈ S, ((bad x).card:ℝ) ≤ 2*a*d

def trouble (S : Finset V) (bad : V → Finset C) (d : ℕ) :=
  univ.filter fun c => (d:ℝ)/100 < ((S.filter fun x => c ∈ bad x).card:ℝ)

variable {P : (G.spanning R).Painting C} {S : Finset V} {bad : V → Finset C}
    {N d : ℕ} {a q : ℝ} (h : Side P S bad N d a q)

theorem rare {c : C} (hc : c ∉ trouble S bad d) :
    ((S.filter fun x => c ∈ bad x).card:ℝ) ≤ d/100 := by
  exact le_of_not_gt (fun e => hc (mem_filter.mpr ⟨mem_univ _,e⟩))

include h in
theorem Side.few (dp : 0 < d) (ap : 0 ≤ a) :
    ((trouble S bad d).card:ℝ) ≤ 200*((N:ℝ)+2)*a*d := by
  let n (c : C) := (S.filter fun x => c ∈ bad x).card
  have eq : (∑ c, n c) = ∑ x ∈ S, (bad x).card := by
    simp only [n,card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by
      simp only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]
  have pay : ((trouble S bad d).card:ℝ)*(d/100:ℝ) ≤ ((N:ℝ)+2)*d*(2*a*d) := by
    rw [← nsmul_eq_mul,← sum_const]
    calc
      _ ≤ ∑ c ∈ trouble S bad d, (n c:ℝ) := sum_le_sum fun _ hc => (mem_filter.mp hc).2.le
      _ ≤ ∑ c, (n c:ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => Nat.cast_nonneg _)
      _ = ∑ x ∈ S, ((bad x).card:ℝ) := by rw [← Nat.cast_sum,eq,Nat.cast_sum]
      _ ≤ ∑ _x ∈ S, 2*a*d := sum_le_sum h.row
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right h.upper (by positivity)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr dp : (0:ℝ) < d)
  linarith only [pay]

def loss (A : Graph.Painting (G.spanning R) C) (S : Finset V) (f u : V → C) (c : C) : ℕ :=
  A.coverage S c + (S.filter fun x => f x = c).card + (S.filter fun x => u x = c).card

end
end MultiTotal.Typed
