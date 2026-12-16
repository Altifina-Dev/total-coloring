import MultiTransition.Signed

/-! The trim contributes its signed error divided by the factor
degree. The extra deficit from the rounding law costs the previous
signed imbalance times the ratio of the stage width to the test
size. -/

namespace MultiTotal.Transition

open Finset Division Division.Frame TotalColoring.Split

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E] {T : Frame P C}
    {k q N g j : ℕ} {A B : Finset E} {b η e z : ℝ}

theorem signed_mean (trim : P.Good A B g (q*k) T.n z) (tr : T.Track A g j b e)
    (gr : T.Ground j b η) (kp : 0 < k) (gp : 0 < g) (qd : q ≤ T.D)
    (sz : T.n = N*T.D) (np : 0 < N) (zp : 0 < z) (slack : b+e ≤ 1)
    (i : J) (ne : (part P i false).Nonempty) :
    |(1-1/(T.n:ℝ))/k * P.signed B i - (q:ℝ)/g * P.signed A i| ≤
      a₁ p z + 2*η*q/N + 1 := by
  have nt : 0 < T.n := sz.symm ▸ Nat.mul_pos np gr.dp
  have cn := (Plan.cost_pos p zp).le
  refine (pool_error kp gp nt cn rfl (trim.signs i)).trans ?_
  have amount : |P.signed A i/g| ≤ 1 + 2*η*T.D := by
    have split := abs_add_le (P.signed A i/g - P.signed T.A i/T.D) (P.signed T.A i/T.D)
    rw [sub_add_cancel] at split
    exact split.trans (add_le_add ((tr.signs i ne).trans slack) (gr.imbalance i ne))
  have cap : (q:ℝ)/T.n ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr (qd.trans gr.dn)) (Nat.cast_nonneg _)
  have pay : (q:ℝ)*|P.signed A i|/(T.n*g) ≤ 1 + 2*η*q/N := by
    calc
      _ = (q:ℝ)/T.n * |P.signed A i/g| := by
        have abs_g : |(g:ℝ)| = g := abs_of_nonneg (Nat.cast_nonneg _)
        rw [abs_div,abs_g,div_mul_div_comm]
      _ ≤ (q:ℝ)/T.n * (1 + 2*η*T.D) := mul_le_mul_of_nonneg_left amount (by positivity)
      _ = (q:ℝ)/T.n + 2*η*q/N := by
        rw [mul_add,mul_one,sz,Nat.cast_mul,← div_div]
        congr 1
        calc
          _ = ((q:ℝ)/N/T.D * T.D)*(2*η) := by ring
          _ = _ := by
            rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr gr.dp.ne')]
            ring
      _ ≤ _ := add_le_add cap le_rfl
  have cost : a₁ p z / k ≤ a₁ p z :=
    div_le_self cn (by exact_mod_cast (show 1 ≤ k from kp))
  exact (add_le_add cost pay).trans_eq (by ring)

variable {F : Fin q → Finset E} {H : Finset (Finset V)} {W U : Finset (Finset E)}

theorem signed_bound (s : T.Selection F k N H W U) (h : T.Supply A F k)
    (trim : P.Good A (univ.biUnion F) g (q*k) T.n z) (tr : T.Track A g j b e)
    (gr : T.Ground j b η) (kp : 0 < k) (gp : 0 < g) (qd : q ≤ T.D)
    (sz : T.n = N*T.D) (np : 0 < N) (zp : 0 < z) (slack : b+e ≤ 1)
    (i : J) (ne : (part P i false).Nonempty)
    (l : part P i true ∈ H) (r : part P i false ∈ H) :
    |P.signed (univ.biUnion s.kept) i - (q:ℝ)/g * P.signed A i| ≤
      34*err T.D + (a₁ p z + 2*η*q/N + 1) :=
  (abs_sub_le _ _ _).trans (add_le_add (signed_selection s h i ne l r)
    (signed_mean trim tr gr kp gp qd sz np zp slack i ne))

end MultiTotal.Transition
