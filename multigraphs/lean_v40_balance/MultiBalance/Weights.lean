import MultiBalance.Lift

/-! Raise the three identical weight tests to the simple graph and
restrict all the conclusions to the original vertices. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Oriented.System TotalColoring.Spread
open scoped Classical
noncomputable section

variable {V W E : Type} {G : Graph V E} {K : SimpleGraph W} {r d : ℕ}

def Painting.freeCount (A : G.Painting (Fin r)) (x : V) :=
  (univ.filter fun i => ¬ A.hit i x).card

structure Painting.Distributed (A : G.Painting (Fin r)) (U : Finset V)
    (w : V → V → ℝ) (T : Finset (Finset V)) (d : ℕ) : Prop where
  rows : ∀ i, ∀ x ∈ U, ¬ A.hit i x →
    (∑ y ∈ U.filter (fun y => ¬ A.hit i y), w x y) ≤ 2 * 10^8
  size : ∀ i, ∀ S ∈ T, ((S.filter fun x => ¬ A.hit i x).card : ℝ) ≤
    2 * 10^8 * (d : ℝ)^((1:ℝ)/3)

namespace Transport

variable (u : V ↪ W) {w : V → V → ℝ} {M : Classes K (Fin r)}
    {A : G.Painting (Fin r)} {U : Finset V} {T : Finset (Finset V)}

def matrix (w : V → V → ℝ) (x y : W) :=
  if h : x ∈ Set.range u then
    if k : y ∈ Set.range u then w h.choose k.choose else 0
  else 0

theorem at_pair (w : V → V → ℝ) (x y : V) : matrix u w (u x) (u y) = w x y := by
  have a : u x ∈ Set.range u := ⟨x,rfl⟩
  have b : u y ∈ Set.range u := ⟨y,rfl⟩
  rw [matrix,dite_eq_left a,dite_eq_left b,u.injective a.choose_spec,u.injective b.choose_spec]

theorem symmetric (sym : ∀ x y, w x y = w y x) (x y : W) :
    matrix u w x y = matrix u w y x := by
  by_cases a : x ∈ Set.range u <;> by_cases b : y ∈ Set.range u <;>
    simp only [matrix, a, b, dite_eq_right, dite_eq_left, not_false_eq_true]
  exact sym _ _

theorem valid (rng : ∀ x y, 0 ≤ w x y ∧ w x y ≤ 1) (x y : W) :
    0 ≤ matrix u w x y ∧ matrix u w x y ≤ 1 := by
  unfold matrix
  split_ifs
  · exact rng _ _
  all_goals exact ⟨le_rfl,zero_le_one⟩

variable (link : ∀ i x, ¬ M.free i (u x) ↔ A.hit i x)

include link

theorem missed (i : Fin r) (x) : M.free i (u x) ↔ ¬ A.hit i x := by
  rw [← link,not_not]

theorem total (x : V) : misses M (u x) = A.freeCount x := by
  unfold misses Painting.freeCount
  exact congrArg Finset.card (filter_congr fun i _ => missed u link i x)

theorem weighted
    (rows : ∀ x ∈ U, 0 < A.freeCount x → (∑ y ∈ U, (A.freeCount y : ℝ) * w x y) ≤ d)
    (x : W) (hx : x ∈ U.map u) (pos : 0 < misses M x) :
    (∑ _i : Fin 3, mass M (U.map u) (matrix u w x)) ≤ 3 * d := by
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  rw [total u link] at pos
  simp only [mass, sum_map, total u link, at_pair, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (rows a ha pos) (by norm_num)

theorem watch [Fintype W]
    (extra : ∀ S ∈ T, (∑ x ∈ S, (A.freeCount x : ℝ)) * (1 / (d:ℝ)^((1:ℝ)/3)) ≤ 3*d)
    (X : Finset W) (hx : X ∈ push u T) :
    (∑ y, (misses M y : ℝ) * watchWeight d X y) ≤ 3 * d := by
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
  simpa only [watchWeight, mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter,
    univ_inter, sum_map, total u link, ← sum_mul] using extra S hs

theorem restrict
    (result : Bounds M (U.map u) (fun _ => matrix u w) (push u T) d) :
    A.Distributed U w T d := by
  constructor
  · intro i x hx hm
    have le := result.rows i (u x) (mem_map.mpr ⟨_,hx,rfl⟩) ((missed u link i x).mpr hm)
    rw [filtered u U _ _ (missed u link i)] at le
    simp only [sum_map, at_pair, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at le
    linarith only [le]
  · intro i S hs
    have le := result.size i (S.map u) (mem_image.mpr ⟨S,hs,rfl⟩)
    rw [filtered u S _ _ (missed u link i),card_map] at le
    exact le.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end Transport
end
end MultiTotal.Graph
