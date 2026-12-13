import TotalColoring.Contacts

/-! Contact weights for the waiting vertices. Reversing the incidence
count at a part converts the per-vertex waiting bound into a bound on
the total weight of its test. -/

namespace TotalColoring.Extraction

open Finset
noncomputable section

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

def contactWeight (d : ℕ) (parts : Finset (Finset V)) (S : ↥parts) (x : V) :=
  degreeTo G S.val x / d

theorem contactWeight_nonneg (d : ℕ) (parts : Finset (Finset V)) (S : ↥parts) (x : V) :
    0 ≤ contactWeight G d parts S x :=
  div_nonneg (degreeTo_nonneg G S.val x) (Nat.cast_nonneg _)

theorem Contacts.weight_row [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {w : ℝ} {X : Finset V} {parts : Finset (Finset V)}
    (h : Contacts G d w X parts) (hd : 0 < d) (x : V) :
    ∑ S : parts, contactWeight G d parts S x ≤ 1 := by
  have pos : 0 < (d : ℝ) := by exact_mod_cast hd
  apply le_of_mul_le_mul_right _ pos
  rw [sum_mul, one_mul]
  simp only [contactWeight, div_mul_cancel₀ _ pos.ne']
  exact (sum_attach parts (fun S => degreeTo G S x)).trans_le (h.row x)

theorem contactWeight_mass (d : ℕ) (parts : Finset (Finset V)) (Y : Finset V)
    (S : ↥parts) {ε : ℝ} (hd : 0 < d) (size : S.val.card ≤ 2 * d) (eps : 0 ≤ ε)
    (waiting : ∀ v ∈ S.val, degreeTo G Y v ≤ ε * d) :
    ∑ x : Y, contactWeight G d parts S x.val ≤ 2 * ε * d := by
  have pos : 0 < (d : ℝ) := by exact_mod_cast hd
  have cap : (S.val.card : ℝ) ≤ 2 * d := by exact_mod_cast size
  apply le_of_mul_le_mul_right _ pos
  rw [sum_mul]
  simp only [contactWeight, div_mul_cancel₀ _ pos.ne']
  calc
    _ = ∑ x ∈ Y, degreeTo G S.val x := sum_attach Y (degreeTo G S.val)
    _ = ∑ v ∈ S.val, degreeTo G Y v := sum_degreeTo_comm G Y S.val
    _ ≤ ∑ _v ∈ S.val, ε * d := sum_le_sum waiting
    _ ≤ 2 * d * (ε * d) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right cap (by positivity)
    _ = _ := by ring

theorem induced_degree (Y : Finset V) (x : Y) :
    ((G.induce (Y : Set V)).degree x : ℝ) = degreeTo G Y x.val :=
  (degreeTo_eq_induce G Y x).symm

end
end TotalColoring.Extraction
