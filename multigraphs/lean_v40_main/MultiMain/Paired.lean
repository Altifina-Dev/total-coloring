import MultiMain.Geometry
import MultiMain.Scope

/-! A paired side has many incident edges to its partner. They are
retained and cannot incur charges from any undersized ordinary part.
For the small mean use only the incidences left on that side. -/

namespace MultiTotal.Protect

open Finset TotalColoring.Host TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) (d : ℕ)

theorem paired_fees {i : I} (ne : P.opposite i ≠ i) {x : V} (hx : x ∈ P.part i) :
    (fees G (fun j => G.boundary (pieces P d j)) x : ℝ) ≤
      (G.star (G.keptEdges P) x).card := by
  have far (j : ShortIndex P d) : x ∉ pieces P d j := by
    intro hit
    have eq := P.unique hx (show x ∈ P.part j.val from hit)
    exact ne (eq.symm ▸ j.property.1)
  rw [fees_outside_eq (pieces_disjoint P d) G far, G.edgeTo_star]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro e he
  obtain ⟨inc,hit⟩ := mem_filter.mp he
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hit
  have h := (G.mem_star.mp inc).2
  exact G.mem_star.mpr ⟨G.kept_entering P j.property.1 (far j) h hj,h⟩

def PairedFee (η : ℝ) (f : V → ℕ) :=
  ∀ i, P.opposite i ≠ i → ∑ x ∈ P.part i, (f x:ℝ) ≤ 6*η*d + err d

theorem paired_test [Fintype V] {N : ℕ} {θ₁ η : ℝ}
    (geom : G.Geometry P N d θ₁ η) (hd : 2 ≤ d) (cap : (N+2)*d ≤ d^2)
    (ep : 0 ≤ η) (es : η ≤ 1) :
    Testable G (pieces P d) d 2 (6*((N:ℝ)+2)) (PairedFee P d η) := by
  let T (i : {i : I // P.opposite i ≠ i}) := P.part i.val
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine testable_sets T (fun _ => False) (fun _ => 6*η*d)
    (fun i => (geom.size i.val).trans cap) ?_ ?_ ?_ ?_
  · intro x
    have one : (univ.filter fun i => x ∈ T i).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      exact Subtype.ext (P.unique (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    exact one.trans (Nat.one_le_pow _ _ (by omega))
  · intro i
    have sub := sum_le_sum (s := P.part i.val) fun x hx => paired_fees G P d i.property hx
    have lim := (sub.trans (geom.paired i.val i.property)).trans
      (show η*(d:ℝ)^2 ≤ 2*(η*(d:ℝ)^2) by linarith [show 0 ≤ η*(d:ℝ)^2 by positivity])
    apply (mul_le_mul_of_nonneg_left lim (by positivity : 0 ≤ 3 / (d:ℝ))).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ dp]
    exact le_of_eq (by ring)
  · intro i
    rw [ite_false]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) N]) dp.le
  · intro f h i ne
    simpa [T,error] using h ⟨i,ne⟩

end
end MultiTotal.Protect
