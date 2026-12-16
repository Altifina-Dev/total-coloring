import MultiSplit.Needs
import MultiSplit.CellTransfer
import MultiSplit.VertexSigned

/-! Restore the missing high degrees and collect the errors. -/

namespace MultiTotal.Division.Plan

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E J : Type} [DecidableEq V] [DecidableEq E] [DecidableEq J]
  {G : Graph V E} {p k m N : ℕ} {z : ℝ} (P : Plan G J p) {A D C : Finset E}

private theorem bits_fit (p : ℕ) (zp : 0 < z) (le : z ≤ 1) : 3 * (2:ℝ)^p ≤ a₁ p z := by
  rw [a₁,le_div_iff₀ zp,pow_add]
  have nn := pow_nonneg (by norm_num : (0:ℝ) ≤ 2) p
  linarith only [nn,mul_le_mul_of_nonneg_left le nn,
    mul_le_mul_of_nonneg_left (a₀_large p) nn]

theorem joined [Fintype V] (kp : 0 < k) (zp : 0 < z) (le : z ≤ 1)
    (ready : P.Ready A k z) (init : P.Initial A D k m N)
    (pick : P.Selected A D C k m z) : P.Good A (D ∪ C) k m N z := by
  have sub : D ∪ C ⊆ A := union_subset (init.sub.trans sdiff_subset)
    (pick.sub.trans (P.saved_sub A))
  have inR := pick.sub.trans (P.in_R A)
  have dis := (P.apart A).mono init.sub pick.sub
  have saved := P.restore_saved init.sub pick.sub
  have reg (x) (hx : x ∈ P.X ∨ x ∈ P.W) : (G.star (D ∪ C) x).card = m := by
    rw [star_add G dis]
    rcases hx with hx | hx
    · rw [P.avoid inR hx,card_empty,add_zero,init.fixed x hx]
    · rw [P.rows inR,ite_eq_left hx]
      exact pick.exact_row x hx
  have room := allowance p zp le
  have a := a₀_nonneg p
  have b := div_nonneg a zp.le
  have c := pow_nonneg (by norm_num : (0:ℝ) ≤ 2) p
  have ok := enough p zp le
  have one (x : V) (hx : x ∈ P.X ∨ x ∈ P.W) :
      |((G.star (D ∪ C) x).card:ℝ) - ((m:ℝ)/k) * (G.star A x).card| ≤ a₁ p z := by
    rw [reg x hx,ready.regular x hx,div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),
      sub_self,abs_zero]
    exact a.trans ok
  refine ⟨sub,reg,?_,?_,?_,?_,?_,?_⟩
  · intro x hx j
    have eq := P.cl_add (P.apart A) x j
    rw [P.pieces] at eq
    rw [P.cl_add dis,eq,Nat.cast_add,Nat.cast_add]
    rcases hx with hx|hx
    · have off (T : Finset E) (h : T ⊆ P.R) : P.cl T x j = 0 := by
        simp [cl,P.avoid h hx]
      rw [off C inR,off _ (P.in_R A),Nat.cast_zero,add_zero,add_zero]
      exact (init.low x hx j).trans (bits_fit p zp le)
    · exact (combine (init.high x hx j) (pick.classes x hx j)).trans
        (by linarith only [room,b])
  · intro x _
    rw [bag,saved]
    exact (pick.sources x).trans ok
  · intro x
    by_cases h : x ∈ P.X ∨ x ∈ P.W
    · exact one x h
    obtain ⟨nx,nw⟩ := not_or.mp h
    have eq := star_add G (P.apart A) x
    rw [P.pieces] at eq
    rw [star_add G dis,eq,Nat.cast_add,Nat.cast_add,P.rows inR,P.rows (P.in_R A),
      ite_eq_right nw,ite_eq_right nw]
    exact (combine (init.degree x nx) (pick.reps x)).trans (by linarith only [room,a,c])
  · intro i
    exact (P.signed_conclusion kp (fun x hx => ready.regular x (.inr hx))
      (fun x hx => reg x (.inr hx)) init.sub (by rw [saved]) sub init.signs i).trans ok
  · intro t
    have eq := P.count_add (P.apart A) t
    rw [P.pieces] at eq
    rw [P.count_add dis,eq,Nat.cast_add,Nat.cast_add]
    exact (combine (init.cells t) (P.reserved_counts a pick.sub (P.in_R A)
      pick.sources pick.pairs t)).trans (by linarith only [room,b,c])
  · intro S hs size
    have eq := mass_union (P.apart A) (inSet G S)
    rw [P.pieces,P.no_mass (P.in_R A) hs,add_zero] at eq
    rw [mass_union dis,P.no_mass inR hs,add_zero,eq]
    exact init.induced S hs size

end
end MultiTotal.Division.Plan
