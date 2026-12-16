import MultiGroup.Counts

/-! A common multiplicity on all allowed pairs. At each representative
the number of partners lies between 0.999k and k. Rounding down
therefore uses between 88% and 90% of the palette at that vertex. -/

namespace MultiTotal.Group
noncomputable section

def layer (p k : ℕ) := ⌊0.9*(p:ℝ)/k⌋₊

theorem layer_bounds {p k t : ℕ} (big : 1000 ≤ k) (small : 100*k ≤ p)
    (low : 999*k ≤ 1000*t) (high : t ≤ k) :
    88*p ≤ 100*(t*layer p k) ∧ 100*(t*layer p k) ≤ 90*p := by
  have pos : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have pay : (layer p k : ℝ)*k ≤ 0.9*p :=
    (le_div_iff₀ pos).mp (Nat.floor_le (by positivity))
  have top : 0.9*(p:ℝ) < ((layer p k : ℝ)+1)*k :=
    (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  have hk : 100*(k:ℝ) ≤ p := by exact_mod_cast small
  have lt : 999*(k:ℝ) ≤ 1000*(t:ℝ) := by exact_mod_cast low
  have lo := mul_le_mul_of_nonneg_left lt (Nat.cast_nonneg (α := ℝ) (layer p k))
  have hi := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr high)
    (Nat.cast_nonneg (α := ℝ) (layer p k))
  have result : 88*(p:ℝ) ≤ 100*((t:ℝ)*layer p k) ∧
      100*((t:ℝ)*layer p k) ≤ 90*(p:ℝ) := by
    constructor <;> linarith only [pay,top,hk,lo,hi,Nat.cast_nonneg (α := ℝ) p]
  exact_mod_cast result

theorem ordinary_neighbors {k : ℕ} (big : 1000 ≤ k) :
    999*k ≤ 1000*(k-1) ∧ k-1 ≤ k := by omega

theorem count_gap (b p s : ℕ) : 1000*s ≤ count b p s := by
  unfold count
  omega

theorem side_neighbors (b p : ℕ) (s : ℤ) :
    let k := count b p s.natAbs
    (999*k ≤ 1000*leftCount b p s ∧ leftCount b p s ≤ k) ∧
    (999*k ≤ 1000*rightCount b p s ∧ rightCount b p s ≤ k) := by
  obtain ⟨_,mx,mn⟩ := side_counts b p s
  have gap := count_gap b p s.natAbs
  dsimp only
  omega

end
end MultiTotal.Group
