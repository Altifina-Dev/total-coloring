import MultiFactors.Relative
import MultiFactors.Divide

/-! A common large-degree threshold for all temporary divisions
at all stages, independent of the order of the graph. -/

namespace MultiTotal.Division

open Finset Plan TotalColoring.Split
open scoped Classical
noncomputable section

def tolerance (D : ℕ) := 1 / (2 * Real.log D)

structure Large (p j D : ℕ) (z L : ℝ) : Prop where
  pos : 0 < D
  log : 0 < Real.log D
  small : tolerance D ≤ z
  power : (Real.log D)^5 ≤ z * (Real.log D)^6
  cost : ∀ k : ℕ, z * (Real.log D)^6 ≤ k →
    32 * err k ≤ tolerance D*k ∧ 2 * price p j z ≤ tolerance D*k
  splits : ∀ d k N : ℕ, z * (Real.log D)^6 ≤ k → d ≤ D → (N:ℝ) ≤ L*D →
    ∀ {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      [Fintype J] [DecidableEq J] {G : Graph V E} (P : Plan G J p),
      P.Divisible d k N z

theorem large (p j : ℕ) {z L : ℝ} (zp : 0 < z) (le : z ≤ 1) (lp : 0 < L) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, Large p j D z L := by
  obtain ⟨B,split⟩ := lemma_14_2 p zp le lp
  obtain ⟨C,cost⟩ := rates zp (price_pos p j zp)
  refine ⟨max (max B C) ⌈Real.exp (1/z)⌉₊,?_⟩
  intro D hd
  obtain ⟨bc,limit⟩ := max_le_iff.mp hd
  have el : Real.exp (1/z) ≤ D := (Nat.le_ceil _).trans (by exact_mod_cast limit)
  have dp := (Real.exp_pos _).trans_le el
  have size : 1/z ≤ Real.log D := by
    apply Real.exp_le_exp.mp
    rwa [Real.exp_log dp]
  have pos : 0 < Real.log D := (by positivity : 0 < 1/z).trans_le size
  have budget := (div_le_iff₀ zp).mp size
  refine ⟨Nat.cast_pos.mp dp,pos,?_,?_,cost D ((le_max_right _ _).trans bc),?_⟩
  · rw [tolerance,div_le_iff₀ (by positivity)]
    linarith only [budget]
  · have h := mul_le_mul_of_nonneg_right budget (pow_nonneg pos.le 5)
    linarith only [h]
  · intro d k N low high cap V E J _ _ _ _ _ _ G P s m ks sd se pm A ready
    exact split D ((le_max_left _ _).trans bc) s m N (low.trans (Nat.cast_le.mpr ks))
      (sd.trans high) cap se pm P A ready

variable {p j D d k n N : ℕ} {z L : ℝ}

theorem Large.enough (h : Large p j D z L) (zp : 0 < z) (le : z ≤ 1)
    (low : z * (Real.log D)^6 ≤ k) :
    b₀ p z ≤ k ∧ 2 * a₁ p z ≤ z*k := by
  have cap := (h.cost k low).2.trans
    (mul_le_mul_of_nonneg_right h.small (Nat.cast_nonneg _))
  have price := price_large p j zp
  constructor
  · have zsmall := mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α := ℝ) k)
    apply Nat.cast_le (α := ℝ) |>.mp
    linarith only [cap,zsmall,price.2,Nat.cast_nonneg (α := ℝ) k]
  · linarith only [cap,price.1]

theorem Large.partition (h : Large p j D z L) (zp : 0 < z) (le : z ≤ 1)
    (low : z * (Real.log D)^6 ≤ k) (high : d ≤ D) (size : (N:ℝ) ≤ L*D)
    (de : Even d) (even : Even k) (kd : 2^n*k ≤ d) (trim : d ≤ 2*(2^n*k))
    (ok : Permitted p z d (2^n*k))
    {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J] {G : Graph V E} (P : Plan G J p) (A : Finset E)
    (old : P.Margins A d z) :
    ∃ F : Fin (2^n) → Finset E, (∀ i, P.Relative A (F i) d k N j (tolerance D)) ∧
      (Pairwise fun i j => Disjoint (F i) (F j)) ∧
      P.Good A (univ.biUnion F) d (2^n*k) N z ∧
      P.Good A (A \ univ.biUnion F) d (d-2^n*k) N z := by
  have kp := Nat.cast_pos.mp ((mul_pos zp (pow_pos h.log 6)).trans_le low)
  obtain ⟨bk,room⟩ := h.enough zp le low
  obtain ⟨F,close,pair,total,other⟩ := (h.splits d k N low high size P).factors old
    zp de kp even bk room kd trim ok
  have rates := h.cost k low
  exact ⟨F,fun i => (close i).relative zp kp rates.2 rates.1,pair,total,other⟩

end
end MultiTotal.Division
