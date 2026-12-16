import MultiProjection.Cost

/-! The auxiliary ports cost at most twice the degree and cancel
when the two parts belong to the same bipartite core. -/

namespace MultiTotal.Restriction

theorem pad_bound {h a t k x y w d δ : ℝ} (eq : h+a = t*k-(x-y))
    (ports : 0 ≤ a) (few : a ≤ 2*d) (lo : w*d ≤ k) (hi : k ≤ w*d+2)
    (xn : 0 ≤ x) (yn : 0 ≤ y)
    (xl : x ≤ (1100+4100/δ)*d) (yl : y ≤ (1100+4100/δ)*d)
    (tn : 0 ≤ t) (td : t ≤ d) (dp : 0 < δ) :
    |h-t*w*d| ≤ (2300+8200/δ)*d := by
  have dn := tn.trans td
  have slack : 0 ≤ 1/δ*d := by positivity
  have low := mul_le_mul_of_nonneg_left lo tn
  have high := mul_le_mul_of_nonneg_left hi tn
  rw [abs_le]
  simp only [div_eq_mul_inv] at slack xl yl ⊢
  constructor
  · linarith only [eq,few,low,xl,yn,dn,slack]
  · linarith only [eq,ports,high,yl,xn,td,dn,slack]

theorem pad_signed {h h' a a' t k k' x x' w d η δ : ℝ}
    (l : h+a = t*k-x) (r : h'+a' = t*k'-x') (aux : a = a')
    (diff : k-k' = w)
    (lo : |x| ≤ 2*η*d/δ+2*d^((4:ℝ)/5)) (hi : |x'| ≤ 2*η*d/δ+2*d^((4:ℝ)/5)) :
    |h-h'-t*w| ≤ 4*η*d/δ+4*d^((4:ℝ)/5) := by
  have eq : h-h'-t*w = x'-x := by
    rw [← diff,mul_sub]
    linarith only [l,r,aux]
  rw [eq]
  exact (abs_sub _ _).trans ((add_le_add hi lo).trans_eq (by ring))

end MultiTotal.Restriction
