import MultiMain.MissScale
import MultiMain.ImbalanceScale
import TotalColoring.EvenHostPowers

/-!
## Signed miss differences after restriction

The stage errors and the losses between the first two copies cost at most
a fixed multiple of the sample scale. The size bias and the accumulated
imbalance together cost at most 27/8 times the part parameter times d.
-/

namespace MultiTotal.Stage

open Finset TotalColoring.Split TotalColoring.Round
open scoped Classical
noncomputable section

variable {d n N r : ℕ} {γ η : ℝ}

structure DifferenceScale (d N : ℕ) (γ : ℝ) : Prop where
  pos : 0 < d
  cost : ∀ {n : ℕ}, n ≤ 2 * ticks d + 1 →
    1 + (n : ℝ) * (34 * err d) + 500000 * (N : ℝ) * n * err d / γ + err d +
      2003 * (N : ℝ) * TotalColoring.EvenHost.scale d ≤ (d : ℝ) ^ ((9 : ℝ) / 10)

theorem difference_scale (N : ℕ) (γ : ℝ) (gp : 0 < γ) :
    ∃ D : ℕ, ∀ d ≥ D, DifferenceScale d N γ := by
  let C := 36 + 500000 * (N : ℝ) / γ + 2003 * N
  have cp : 0 < C := by unfold C; positivity
  obtain ⟨B, large⟩ := miss_scale 1 γ zero_lt_one gp
  obtain ⟨D, power⟩ := exists_nat_ge (C ^ 40)
  refine ⟨max B D, ?_⟩
  intro d hd
  obtain ⟨le, big⟩ := max_le_iff.mp hd
  have m := large d le
  have dp : 0 < (d : ℝ) := Nat.cast_pos.mpr m.pos
  have unit : 1 ≤ (d : ℝ) := by exact_mod_cast m.pos
  have one : 1 ≤ TotalColoring.EvenHost.scale d := Real.one_le_rpow unit (by norm_num)
  have room : C ≤ (d : ℝ) ^ ((1 : ℝ) / 40) := by
    calc
      C = (C ^ 40) ^ ((1 : ℝ) / 40) := by
        rw [← Real.rpow_natCast_mul cp.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (power.trans (Nat.cast_le.mpr big)) (by norm_num)
  have total : C * TotalColoring.EvenHost.scale d ≤ (d : ℝ) ^ ((9 : ℝ) / 10) := by
    refine (mul_le_mul_of_nonneg_right room (zero_le_one.trans one)).trans_eq ?_
    unfold TotalColoring.EvenHost.scale
    rw [← Real.rpow_add dp, show (1 : ℝ) / 40 + 7 / 8 = 9 / 10 by norm_num]
  have e : err d ≤ TotalColoring.EvenHost.scale d :=
    Real.rpow_le_rpow_of_exponent_le unit (by norm_num)
  have mono : allowance d ≤ TotalColoring.EvenHost.scale d :=
    Real.rpow_le_rpow_of_exponent_le unit (by norm_num)
  refine ⟨m.pos, ?_⟩
  intro n steps
  have stages : (n : ℝ) * err d ≤ TotalColoring.EvenHost.scale d := by
    linarith only [m.degree steps, mono, one]
  have extra := mul_le_mul_of_nonneg_left stages (by positivity : 0 ≤ 500000 * (N : ℝ) / γ)
  unfold C at total
  simp only [div_eq_mul_inv] at total extra ⊢
  linarith only [stages, one, e, extra, total]

theorem DifferenceScale.bound (scale : DifferenceScale d N γ)
    (gp : 0 < γ) (gl : γ ≤ 1) (np : 2 ≤ N) (ng : 8 ≤ (N : ℝ) * γ)
    (rd : r ≤ d) (steps : n ≤ 2 * ticks d + 1) {s t : ℕ} {a u v : ℝ}
    (order : t ≤ s) (offset : (s : ℝ) - t ≤ a * d + 2) (an : 0 ≤ a) (ah : a ≤ η)
    (qcap : u ≤ 6 * η * d + err d) (lcap : v ≤ 2003 * (N : ℝ) * TotalColoring.EvenHost.scale d) :
    r * ((s : ℝ) - t) / ((N*d:ℕ):ℝ) + n * (34 * err d) + padCost d N r n a γ + u + v ≤
      10 * η * d + (d : ℝ) ^ ((9 : ℝ) / 10) := by
  have bias := (bias_le scale.pos np rd an gp gl order offset).2
  have en : 0 ≤ η := an.trans ah
  have base : (r : ℝ) * a / (N * γ) ≤ η * d / 8 := by
    have cap : (r : ℝ) * a ≤ η * d := by
      rw [mul_comm η]
      exact mul_le_mul (Nat.cast_le.mpr rd) ah an (Nat.cast_nonneg _)
    exact (div_le_div_of_nonneg_right cap (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) ng)
  rw [mul_sub, sub_div, padCost,
    show 26 * (r : ℝ) * a / (N * γ) = 26 * ((r : ℝ) * a / (N * γ)) by ring]
  linarith only [bias, base, qcap, lcap, scale.cost steps,
    mul_nonneg en (Nat.cast_nonneg (α := ℝ) d)]

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Graph V E} {F : SimpleGraph V} {T : Finset (Finset V)}
    {L Z : I → Finset V} {a : I → ℝ} {U : Fin r → SimpleGraph V} {b w q l : V → ℕ}

theorem FirstOutput.difference (o : FirstOutput G F T L Z a U b w d N n γ)
    (scale : DifferenceScale d N γ) (gp : 0 < γ) (gl : γ ≤ 1) (np : 2 ≤ N)
    (ng : 8 ≤ (N : ℝ) * γ) (rd : r ≤ d) (steps : n ≤ 2 * ticks d + 1)
    (hq : ∀ x, w x ≤ q x + l x) (i : I) (left : L i ∈ T) (right : Z i ∈ T)
    (dis : Disjoint (L i) (Z i)) (order : (Z i).card ≤ (L i).card)
    (offset : ((L i).card : ℝ) - (Z i).card ≤ a i * d + 2) (an : 0 ≤ a i) (ah : a i ≤ η)
    (qcap : (∑ x ∈ L i ∪ Z i, (q x : ℝ)) ≤ 6 * η * d + err d)
    (lcap : (∑ x ∈ L i ∪ Z i, (l x : ℝ)) ≤ 2003 * (N : ℝ) * TotalColoring.EvenHost.scale d) :
    |(∑ x ∈ L i, (requests U x : ℝ)) - (∑ x ∈ Z i, (requests U x : ℝ))| ≤
      10 * η * d + (d : ℝ) ^ ((9 : ℝ) / 10) := by
  have raw := o.miss_balance (q := fun x => q x + l x) hq i left right dis order
  simp only [Nat.cast_add, sum_add_distrib, ← add_assoc] at raw
  exact raw.trans (scale.bound gp gl np ng rd steps order offset an ah qcap lcap)

theorem FirstOutput.difference_loss (o : FirstOutput G F T L Z a U b w d N n γ)
    (scale : DifferenceScale d N γ) (gp : 0 < γ) (gl : γ ≤ 1) (np : 2 ≤ N)
    (ng : 8 ≤ (N : ℝ) * γ) (rd : r ≤ d) (steps : n ≤ 2 * ticks d + 1)
    (hq : ∀ x, w x ≤ q x) (l : V → ℕ) (i : I) (left : L i ∈ T) (right : Z i ∈ T)
    (dis : Disjoint (L i) (Z i)) (order : (Z i).card ≤ (L i).card)
    (offset : ((L i).card : ℝ) - (Z i).card ≤ a i * d + 2) (an : 0 ≤ a i) (ah : a i ≤ η)
    (qcap : (∑ x ∈ L i ∪ Z i, (q x : ℝ)) ≤ 6 * η * d + err d)
    (lcap : (∑ x ∈ L i ∪ Z i, (l x : ℝ)) ≤ 2003 * (N : ℝ) * TotalColoring.EvenHost.scale d) :
    |(∑ x ∈ L i, ((requests U x + l x : ℕ) : ℝ)) -
      (∑ x ∈ Z i, ((requests U x + l x : ℕ) : ℝ))| ≤
      10 * η * d + (d : ℝ) ^ ((9 : ℝ) / 10) := by
  exact (o.miss_balance_loss hq i left right dis order l).trans
    (scale.bound gp gl np ng rd steps order offset an ah qcap lcap)

end
end MultiTotal.Stage
