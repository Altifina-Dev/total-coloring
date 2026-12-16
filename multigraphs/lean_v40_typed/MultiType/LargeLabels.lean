import MultiType.LargePairs

/-! Local vertex coloring of ordinary cores of order at least q. -/

namespace MultiTotal.Typed

open Finset TotalColoring TotalColoring.LargeCore
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (H : SimpleGraph V) [DecidableRel H.Adj] {K b a : ℝ} {d : ℕ}

set_option maxHeartbeats 2500000 in
theorem large_labels (ban : V → Finset C) (card : Fintype.card C = d+2)
    (kp : 1 ≤ K) (bp : 0 < b) (bs : b ≤ 1/100) (big : 100 ≤ d)
    (low : d+2 ≤ Fintype.card V) (size : (Fintype.card V : ℝ) ≤ K*d)
    (high : 20 ≤ saving K b*d) (grow : K ≤ (saving K b/150)^3*d)
    (many : ∀ x, (1-b)*d ≤ (H.degree x : ℝ) →
      40*b*d^2 ≤ ((missingPairs H (H.neighborFinset x)).card:ℝ))
    (thin : 4*a ≤ saving K b) (ap : 0 ≤ a)
    (few : ∀ x, ((ban x).card:ℝ) ≤ 2*a*d)
    (degree : ∀ x, H.degree x ≤ d) :
    ∃ f : V → C, (∀ x, f x ∉ ban x) ∧ (∀ x y, H.Adj x y → f x ≠ f y) ∧
      ∀ c, ((univ.filter fun x => f x = c).card:ℝ) ≤ 5*K^3/b := by
  obtain ⟨M,short,cover⟩ := large_pairs H kp bp big low size high grow many
  have pos : 0 < K := by linarith
  have sp : 0 < saving K b := by unfold saving; positivity
  have sb : saving K b ≤ b := div_le_self bp.le (one_le_pow₀ kp)
  let r := ⌊2*a*d⌋₊
  let k := ⌈saving K b*d/4⌉₊
  let v := ⌈4*K/saving K b⌉₊
  let e := Fintype.equivFin C
  have rare (x) : ((ban x).image e).card ≤ r :=
    card_image_le.trans (Nat.le_floor (few x))
  have price : (r:ℝ) ≤ 2*a*d := Nat.floor_le (by positivity)
  have quota : (k:ℝ) < saving K b*d/4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have tiny := mul_le_mul_of_nonneg_right thin (Nat.cast_nonneg (α := ℝ) d)
  have spare : 2*r + M.t < Fintype.card C := by
    have mt : 4*(M.t:ℝ) ≤ d := by exact_mod_cast short
    have slim : saving K b ≤ 1/2 := by linarith only [sb,bs]
    rw [card]
    have bound : 2*(r:ℝ)+M.t < (d:ℝ)+2 := by
      linarith only [mt,price,tiny,mul_le_mul_of_nonneg_right slim (Nat.cast_nonneg (α := ℝ) d),
        Nat.cast_nonneg (α := ℝ) d]
    exact_mod_cast bound
  have slack (x) (_ : x ∉ M.paired) :
      H.degree x + r + k ≤ Fintype.card C + (M.common x).card := by
    rw [card]
    have h : (H.degree x:ℝ)+r+k ≤ (d:ℝ)+2+(M.common x).card := by
      by_cases good : (1-b)*d ≤ (H.degree x:ℝ)
      · linarith only [price,quota,high,tiny,cover x good,
          show (H.degree x:ℝ) ≤ d by exact_mod_cast degree x]
      · linarith only [price,quota,high,tiny,good,
          mul_le_mul_of_nonneg_right sb (Nat.cast_nonneg (α := ℝ) d),
          Nat.cast_nonneg (α := ℝ) (M.common x).card]
    exact_mod_cast h
  have cap : 4*K ≤ (v:ℝ)*saving K b := (div_le_iff₀ sp).mp (Nat.le_ceil _)
  have two : 2 ≤ v := by
    by_contra! h
    have c : (v : ℝ) ≤ 1 := by exact_mod_cast (show v ≤ 1 by omega)
    linarith only [cap,sb,bs,kp,mul_le_mul_of_nonneg_right c sp.le]
  have budget : Fintype.card V ≤ k*v := by
    have kl : saving K b*d/4 ≤ (k:ℝ) := Nat.le_ceil _
    have bound : (Fintype.card V:ℝ) ≤ (k:ℝ)*v := by
      linarith only [size,mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α := ℝ) d),
        mul_le_mul_of_nonneg_right kl (Nat.cast_nonneg (α := ℝ) v)]
    exact_mod_cast bound
  obtain ⟨f,ok,_,count⟩ := M.vertex_assignment (fun x => (ban x).image e) r k v rare spare slack two budget
  refine ⟨fun x => e.symm (f x),fun x hx => ok x ?_,fun x y h =>
    fun eq => f.valid h (e.symm.injective eq),fun c => ?_⟩
  · exact mem_image.mpr ⟨_,hx,e.apply_symm_apply _⟩
  have cnt : (univ.filter fun x => e.symm (f x) = c).card ≤ v := by
    simpa only [Equiv.symm_apply_eq] using count (e c)
  have ceil : (v:ℝ) < 4*K/saving K b + 1 := Nat.ceil_lt_add_one (by positivity)
  have ratio : 4*K/saving K b = 4*K^3/b := by unfold saving; field_simp
  rw [ratio] at ceil
  have cube : 1 ≤ K^3/b := (le_div_iff₀ bp).mpr (by linarith only [bs,show 1 ≤ K^3 from one_le_pow₀ kp])
  rw [mul_div_assoc] at ceil ⊢
  exact (Nat.cast_le.mpr cnt).trans (by linarith only [ceil,cube])

end
end MultiTotal.Typed
