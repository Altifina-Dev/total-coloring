import MultiFactors.Ground
import MultiFactors.Names

/-!
Initial numerical estimates for Proposition 14.3. The total load on
the representatives bounds the absolute imbalance. The original size
of a grouped core controls its miss allowance. At a padding vertex,
all but the nonvirtual incidences contribute to the virtual degree.
-/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer
open scoped Classical

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
  [Fintype V] [DecidableEq V] (T : Frame P C) {b η : ℝ}

theorem initial_imbalance (dp : 0 < T.D)
    (load : ∀ i, (∑ x ∈ (T.layer T.A T.D).B i, ((G.star T.A x).card:ℝ)) ≤ 2*η*T.D^2) :
    ∀ i, |P.signed T.A i / T.D| ≤ 2*η*T.D := by
  intro i
  have pos : 0 < (T.D:ℝ) := Nat.cast_pos.mpr dp
  have side (s : Bool) : (∑ x ∈ part P i s, ((G.star T.A x).card:ℝ)) ≤ 2*η*T.D^2 := by
    have sub : part P i s ⊆ (T.layer T.A T.D).B i := by
      cases s
      · exact subset_union_right
      · exact subset_union_left
    exact (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity).trans (load i)
  have nn (s : Bool) : 0 ≤ ∑ x ∈ part P i s, ((G.star T.A x).card:ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [signed_eq,abs_div,abs_of_pos pos,div_le_iff₀ pos,abs_le]
  constructor <;> linarith only [side true,side false,nn true,nn false]

theorem initial_mass (dp : 0 < T.D) (mp : 0 < T.μ)
    (size : ∀ i, (T.D:ℝ) / (2 * T.μ) ≤ T.size i)
    (up : ∀ i, (T.size i:ℝ) ≤ 1.06*T.D)
    (small : b+T.ε+2*η ≤ 1/(2*(T.μ:ℝ))) :
    (∀ i, 2 * (T.layer T.A T.D).δ ≤ (T.layer T.A T.D).mass i) ∧
    (∀ i, (T.layer T.A T.D).mass i ≤ 2) ∧
    (∀ i, b+T.ε+2*η ≤ (T.layer T.A T.D).mass i) := by
  have pos : 0 < (T.D:ℝ) := Nat.cast_pos.mpr dp
  have mult : 0 < (T.μ:ℝ) := Nat.cast_pos.mpr mp
  have low (i : J) : 1/(2*(T.μ:ℝ)) ≤ (T.layer T.A T.D).mass i := by
    change _ ≤ 1.25*(T.size i:ℝ)/T.D
    rw [le_div_iff₀ pos,div_mul_eq_mul_div,one_mul]
    linarith only [size i,Nat.cast_nonneg (α := ℝ) (T.size i)]
  have rate : 2 * (T.layer T.A T.D).δ ≤ 1/(2*(T.μ:ℝ)) := by
    change 2 * (1/(20*(T.μ:ℝ))) ≤ _
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mult]
  refine ⟨fun i => rate.trans (low i),?_,fun i => small.trans (low i)⟩
  intro i
  change 1.25*(T.size i:ℝ)/T.D ≤ 2
  rw [div_le_iff₀ pos]
  linarith only [pos,up i]

theorem padding_large [DecidableEq E] (dp : 0 < T.D) (mp : 0 < T.μ)
    (pad : T.pad ⊆ P.X)
    (reg : ∀ x ∈ P.X ∪ P.W, (G.star T.A x).card = T.D)
    (other : ∀ x ∈ T.pad, ((G.star (T.A \ T.virtual) x).card:ℝ) ≤ (T.D:ℝ)/(100*T.μ))
    (small : 1/(T.n:ℝ)+T.ε ≤ 1/(100*(T.μ:ℝ))) :
    ∀ x ∈ T.pad, 1-(T.layer T.A T.D).δ/2+1/T.n+T.ε ≤
      ((G.star (T.A ∩ T.virtual) x).card:ℝ)/T.D := by
  intro x hx
  have pos : 0 < (T.D:ℝ) := Nat.cast_pos.mpr dp
  have mult : 0 < (T.μ:ℝ) := Nat.cast_pos.mpr mp
  have total : (G.star (T.A ∩ T.virtual) x).card + (G.star (T.A \ T.virtual) x).card = T.D := by
    have left : G.star (T.A ∩ T.virtual) x = G.star T.A x ∩ T.virtual := by
      ext e
      simp only [Graph.mem_star,mem_inter]
      tauto
    have right : G.star (T.A \ T.virtual) x = G.star T.A x \ T.virtual := by
      ext e
      simp only [Graph.mem_star,mem_sdiff]
      tauto
    rw [left,right,card_inter_add_card_sdiff]
    exact reg x (mem_union_left _ (pad hx))
  have eq : ((G.star (T.A ∩ T.virtual) x).card:ℝ) +
      (G.star (T.A \ T.virtual) x).card = T.D := by exact_mod_cast total
  have rate : 2*(1/(100*(T.μ:ℝ))) ≤ (T.layer T.A T.D).δ/2 := by
    change _ ≤ 1/(20*(T.μ:ℝ))/2
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),div_mul_eq_mul_div,
      le_div_iff₀ (by positivity),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mult]
  have cost : ((G.star (T.A \ T.virtual) x).card:ℝ) ≤ 1/(100*(T.μ:ℝ))*T.D := by
    rw [div_mul_eq_mul_div,one_mul]
    exact other x hx
  rw [le_div_iff₀ pos]
  linarith only [eq,cost,mul_le_mul_of_nonneg_right rate pos.le,
    mul_le_mul_of_nonneg_right small pos.le]

end MultiTotal.Division.Frame
