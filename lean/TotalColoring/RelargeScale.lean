import TotalColoring.SlotsMixed

/-! Section 11. Choose the degree deficit for each type before extracting
a family. Only the degree threshold uses the upper bound on the types. -/

namespace TotalColoring

open Finset LargeCore

structure RelargeScale (a : CoreAllowances) (L : ℝ) (α : ℕ → ℝ) : Prop where
  positive : ∀ j, 3 ≤ j → 0 < α j
  tiny : ∀ j, a.η j ≤ 1/100
  small : ∀ j, 3 ≤ j → α j ≤ a.η j
  margin : ∀ j, 3 ≤ j → α j * (L+2) ≤ a.η j / 100
  thin : ∀ j, 3 ≤ j → α j * (⌈40 * (L+2)⌉₊ : ℝ) ≤ 1/100
  sparse : ∀ j, 3 ≤ j → 10 * α j * j ≤ 1
  save : ∀ j, 3 ≤ j → 4 * α j ≤ savings (L+2) j

theorem relarge_scale {L s : ℝ} (a : CoreAllowances) (tiny : ∀ j, a.η j ≤ 1/100)
    (big : 100 ≤ L+2) (sp : 0 < s) :
    ∃ α : ℕ → ℝ, RelargeScale a L α ∧ ∀ j, 3 ≤ j → α j * (L+2) ≤ L/s := by
  let k := (⌈40 * (L+2)⌉₊ : ℝ)
  have kp : 0 < k := lt_of_lt_of_le (by linarith only [big]) (Nat.le_ceil (40 * (L+2)))
  have lp : 0 < L := by linarith only [big]
  let α (j : ℕ) := min (a.η j) (min ((a.η j/100)/(L+3)) (min ((1/100)/k)
    (min (1/(10*(j:ℝ))) (min (savings (L+2) j / 4) ((L/s)/(L+2))))))
  have pos (j : ℕ) (hj : 3 ≤ j) : 0 < α j := by
    have jpos : 0 < j := by omega
    have ep := a.pos j
    have save := savings_pos big jpos
    unfold α
    positivity
  have limits (j : ℕ) : α j ≤ a.η j ∧ α j ≤ (a.η j/100)/(L+3) ∧ α j ≤ (1/100)/k ∧
      α j ≤ 1/(10*(j:ℝ)) ∧ α j ≤ savings (L+2) j / 4 ∧ α j ≤ (L/s)/(L+2) := by
    rw [← le_min_iff, ← le_min_iff, ← le_min_iff, ← le_min_iff, ← le_min_iff]
  refine ⟨α, ⟨pos, tiny, fun j _ => (limits j).1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj
    linarith only [(le_div_iff₀ (by positivity)).mp (limits j).2.1, pos j hj]
  · exact fun j _ => (le_div_iff₀ kp).mp (limits j).2.2.1
  · intro j hj
    have : 0 < j := by omega
    linarith only [(le_div_iff₀ (by positivity)).mp (limits j).2.2.2.1]
  · intro j _
    linarith only [(limits j).2.2.2.2.1]
  · exact fun j _ => (le_div_iff₀ (by positivity)).mp (limits j).2.2.2.2.2

structure RelargeBound (a : CoreAllowances) (J d : ℕ) : Prop where
  pos : 0 < (d:ℝ)
  error : ∀ j ≤ J, (d:ℝ)^((19:ℝ)/20) ≤ a.η j / 2 * d

theorem CoreAllowances.relarge_bound (a : CoreAllowances) (J : ℕ) :
    ∃ D : ℕ, ∀ d ≥ D, RelargeBound a J d := by
  obtain ⟨i, _, lo⟩ := exists_min_image (range (J+1)) a.η
    ⟨0, mem_range.mpr (by omega)⟩
  have ip := a.pos i
  refine ⟨max 1 ⌈(2/a.η i)^20⌉₊, ?_⟩
  intro d hd
  obtain ⟨one, high⟩ := max_le_iff.mp hd
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  have root : 2/a.η i ≤ (d:ℝ)^((1:ℝ)/20) := by
    calc
      _ = ((2/a.η i)^20)^((1:ℝ)/20) := by
        rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 2/a.η i)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity)
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr high)) (by norm_num)
  refine ⟨dp, ?_⟩
  intro j hj
  have pay : 1 ≤ a.η j / 2 * (d:ℝ)^((1:ℝ)/20) := by
    have cmp := mul_le_mul_of_nonneg_right (lo j (mem_range.mpr (Nat.lt_succ_of_le hj)))
      (by positivity : 0 ≤ (d:ℝ)^((1:ℝ)/20))
    linarith only [cmp, (div_le_iff₀ ip).mp root]
  calc
    _ ≤ (a.η j / 2 * (d:ℝ)^((1:ℝ)/20)) * (d:ℝ)^((19:ℝ)/20) :=
      le_mul_of_one_le_left (by positivity) pay
    _ = _ := by rw [mul_assoc, ← Real.rpow_add dp]; norm_num

theorem relarge_size {d j n : ℕ} (hj : 3 ≤ j)
    (large : (1 + 1 / (j:ℝ)) * d ≤ (n:ℝ)) : d ≤ j * (n - d) := by
  have jp : 0 < (j:ℝ) := Nat.cast_pos.mpr (by omega)
  have extra : (d:ℝ) / j ≤ (n:ℝ) - d := by
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul] at large
    linarith only [large]
  have low : d ≤ n := Nat.cast_le.mp (sub_nonneg.mp
    ((by positivity : 0 ≤ (d:ℝ) / j).trans extra))
  have claim : (d:ℝ) ≤ j * ((n - d : ℕ) : ℝ) := by
    rw [Nat.cast_sub low, mul_comm]
    exact (div_le_iff₀ jp).mp extra
  exact_mod_cast claim

end TotalColoring
