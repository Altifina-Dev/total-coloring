import MultiDivision.Bip
import MultiDivision.Signed
import MultiAttach.Branch
import MultiLate.After

/-! Combine the early discrepancies with those of the late colors.
The late palette may be indexed by any finite type. -/

namespace MultiTotal.Bits

open Finset
noncomputable section

variable {C L : Type} [Fintype C] [Fintype L]

def halfSum (e : C → ℝ) (f : L → ℤ) : ℝ :=
  ((∑ c, |e c|) + signedMass f) / 2

structure BipBounds (e : C → ℝ) (f : L → ℤ) (d : ℕ) (m g : ℝ) : Prop where
  upper : halfSum e f ≤ 0.55*d + 0.01*m
  point : ∀ i, |(f i : ℝ)| ≤ 3 + m / d
  early : ∀ c, |e c| ≤ 40 * (g + 10) * ⌈m / d⌉₊
  late : ∀ i, |(f i : ℝ)| ≤ 40 * (g + 10) * ⌈m / d⌉₊

variable {d p z τ : ℕ} {m g κ δ θ γ η : ℝ} {e : C → ℝ} {f : L → ℤ}

private theorem degree (sc : Attach.Scale p d θ γ η) : 0 < (d:ℝ) := by
  linarith only [sc.large,mul_le_mul_of_nonneg_right sc.gl (Nat.cast_nonneg (α := ℝ) d)]

private theorem tiny (sc : Attach.Scale p d θ γ η) : 23*η ≤ γ / 10000 := by
  have pow : γ^4 ≤ γ := pow_le_of_le_one sc.gp.le sc.gl (by decide)
  linarith only [pow,sc.tiny,sc.gp]

theorem halfSum_upper (sc : Attach.Scale p d θ γ η)
    (pal : p + Fintype.card C = d + 2) (cost : κ + 4*δ ≤ γ/10000)
    (mp : 0 < m) (old : Walk.After e d η m κ δ g)
    (mass : signedMass f ≤ max (p:ℝ) ((κ+4*δ)*m + 23*η*d)) :
    halfSum e f ≤ 0.55*d + 0.01*m := by
  have eq : (p:ℝ) + Fintype.card C = d + (2:ℝ) := by exact_mod_cast pal
  have dd := (degree sc).le
  have big : 200200 ≤ (d:ℝ) := by
    linarith only [sc.large,mul_le_mul_of_nonneg_right sc.gl dd]
  have first := mul_le_mul_of_nonneg_right
    (show κ+4*δ ≤ 1/10000 by linarith only [cost,sc.gl]) mp.le
  have second := mul_le_mul_of_nonneg_right
    (show 23*η ≤ 1/10000 by linarith only [tiny sc,sc.gl]) dd
  have le : signedMass f ≤ (p:ℝ) + m/10000 + d/10000 := by
    apply mass.trans
    rw [max_le_iff]
    constructor <;> linarith only [first,second,dd,mp,Nat.cast_nonneg (α := ℝ) p]
  unfold halfSum
  linarith only [eq,big,le,old.total,mp,first]

private theorem combine (dp : 0 < (d:ℝ)) (mp : 0 < m) (gn : 0 ≤ g)
    (upper : halfSum e f ≤ 0.55*d + 0.01*m)
    (early : ∀ c, |e c| ≤ 2 + (11 + 2*g) * ⌈m/d⌉₊)
    (late : ∀ i, |(f i : ℝ)| ≤ 3 + m / d) : BipBounds e f d m g := by
  have one : (1:ℝ) ≤ ⌈m / d⌉₊ := by
    exact_mod_cast (show 1 ≤ ⌈m / d⌉₊ from Nat.ceil_pos.mpr (div_pos mp dp))
  have large := mul_nonneg gn (Nat.cast_nonneg (α := ℝ) ⌈m/d⌉₊)
  refine ⟨upper,late,?_,?_⟩
  · intro c
    linarith only [one,large,early c]
  · intro i
    linarith only [one,large,late i,Nat.le_ceil (m/(d:ℝ))]

theorem replaced_bip (h : ReplacementBounds f p z τ θ) (sc : Attach.Scale p d θ γ η)
    (pal : p + Fintype.card C = d + 2) (cost : κ + 4*δ ≤ γ/10000)
    (mp : 0 < m) (gn : 0 ≤ g) (old : Walk.After e d η m κ δ g) :
    BipBounds e f d m g ∧ θ*p/2 ≤ halfSum e f := by
  have dp := degree sc
  refine ⟨combine dp mp gn
    (halfSum_upper sc pal cost mp old (h.upper.trans (le_max_left _ _))) old.bound ?_,?_⟩
  · intro i
    have le : |(f i:ℝ)| ≤ 3 := by exact_mod_cast h.single i
    exact le.trans (le_add_of_nonneg_right (by positivity))
  · have nn : 0 ≤ ∑ c, |e c| := sum_nonneg fun c _ => abs_nonneg _
    unfold halfSum
    linarith only [nn,h.lower]

theorem offset_bound {sF : ℤ} {u : ℝ} (sc : Attach.Scale p d θ γ η)
    (cost : κ + 4*δ ≤ γ/10000) (mp : 0 < m)
    (signed : |(sF : ℝ)| ≤ (κ + 4*δ)*m + 23*η*d)
    (near : |u - (sF:ℝ)/p| ≤ 2) : |u| ≤ 3 + m/d := by
  have dp := degree sc
  have pp : (0:ℝ) < p := (mul_pos sc.gp dp).trans_le sc.pal
  have low := mul_le_mul_of_nonneg_right
    (show κ+4*δ ≤ γ by linarith only [sc.gp,cost]) mp.le
  have fee := mul_le_mul_of_nonneg_right
    (show 23*η ≤ γ by linarith only [sc.gp,tiny sc]) dp.le
  have avg : |(sF:ℝ)/p| ≤ 1 + m/d := by
    rw [abs_div,abs_of_pos pp,div_le_iff₀ pp]
    apply signed.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left sc.pal (by positivity))
    rw [add_mul 1,one_mul,show m/d * (γ*d) = m*γ by field_simp]
    linarith only [low,fee]
  have tri := abs_sub_le u ((sF:ℝ)/p) 0
  rw [sub_zero,sub_zero] at tri
  linarith only [tri,near,avg]

theorem unreplaced_bip {V E : Type} [Fintype E] {G : Graph V E} {M : G.Painting L}
    {F : Graph.PairedParts V} {S : Finset V} {bA bB : ℕ} {s : ℤ}
    (h : F.Balanced M) (hs : S ∈ F.parts)
    (left : ∑ x ∈ S, G.deg x = bA) (right : ∑ x ∈ F.mate S, G.deg x = bB)
    (card : Fintype.card L = p) (sc : Attach.Scale p d θ γ η)
    (pal : p + Fintype.card C = d + 2) (cost : κ + 4*δ ≤ γ/10000)
    (mp : 0 < m) (gn : 0 ≤ g) (old : Walk.After e d η m κ δ g)
    (signed : |(Group.signedLate p bA bB s : ℝ)| ≤ (κ + 4*δ)*m + 23*η*d) :
    BipBounds e (M.offset S (F.mate S) s) d m g := by
  have mass := h.offset_abs hs s left right
  rw [card] at mass
  have bound : signedMass (M.offset S (F.mate S) s) ≤
      max (p:ℝ) |(Group.signedLate p bA bB s : ℝ)| := by
    unfold signedMass
    exact_mod_cast mass
  refine combine (degree sc) mp gn
    (halfSum_upper sc pal cost mp old (bound.trans (max_le_max le_rfl signed))) old.bound ?_
  intro i
  have near := h.offset_mean hs s left right i
  rw [card] at near
  exact offset_bound sc cost mp signed near

theorem halfSum_changes (e : C → ℝ) {f' : L → ℤ}
    (change : ∀ i, f' i = f i ∨ (f i = 0 ∧ |f' i| = 2)) :
    halfSum e f' = halfSum e f + (univ.filter fun i => f' i ≠ f i).card := by
  have eq (i : L) : |f' i| = |f i| + (if f' i ≠ f i then (2:ℤ) else 0) := by
    by_cases same : f' i = f i
    · simp [same]
    obtain ⟨zero,two⟩ := (change i).resolve_left same
    rw [ite_eq_left same,two,zero,abs_zero,zero_add]
  have sumEq := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at sumEq
  unfold halfSum signedMass
  rw [sumEq]
  push_cast
  ring

/-- Numerical effect of interchanging two colors with zero discrepancy
at each step, using a fresh pair of colors every time. -/
theorem BipBounds.exchanged {f' : L → ℤ} (h : BipBounds e f d m g)
    (sc : Attach.Scale p d θ γ η) (pal : p + Fintype.card C = d + 2)
    (mp : 0 < m) (gn : 0 ≤ g) (small : halfSum e f < θ*p)
    (change : ∀ i, f' i = f i ∨ (f i = 0 ∧ |f' i| = 2))
    (count : (univ.filter fun i => f' i ≠ f i).card = 2 * ⌊θ*p⌋₊) :
    BipBounds e f' d m g ∧ θ*p/2 ≤ halfSum e f' ∧ halfSum e f' < 3*θ*p := by
  have dp := degree sc
  have eq := halfSum_changes e change
  rw [count,Nat.cast_mul,Nat.cast_ofNat] at eq
  have mass : 0 ≤ signedMass f := by
    unfold signedMass
    exact_mod_cast (show 0 ≤ ∑ i, |f i| from sum_nonneg fun i _ => abs_nonneg (f i))
  have nn : 0 ≤ halfSum e f :=
    div_nonneg (add_nonneg (sum_nonneg fun c _ => abs_nonneg (e c)) mass) (by norm_num)
  have up : halfSum e f' < 3*θ*p := by
    linarith only [eq,small,Nat.floor_le (show 0 ≤ θ*p by linarith only [sc.room])]
  have low : θ*p/2 ≤ halfSum e f' := by
    linarith only [eq,nn,Nat.lt_floor_add_one (θ*(p:ℝ)),sc.room]
  have scale : 3*θ*p ≤ 0.55*d + 0.01*m := by
    have eqp : (p:ℝ) + Fintype.card C = d + (2:ℝ) := by exact_mod_cast pal
    have big : 200200 ≤ (d:ℝ) := by
      linarith only [sc.large,mul_le_mul_of_nonneg_right sc.gl dp.le]
    linarith only [mul_le_mul_of_nonneg_right sc.small (Nat.cast_nonneg (α := ℝ) p),
      big,mp,eqp,Nat.cast_nonneg (α := ℝ) (Fintype.card C)]
  refine ⟨⟨up.le.trans scale,?_,h.early,?_⟩,low,up⟩
  · intro i
    rcases change i with same|⟨_,two⟩
    · rw [same]
      exact h.point i
    · have eq2 : |(f' i:ℝ)| = 2 := by exact_mod_cast two
      linarith only [eq2,div_pos mp dp]
  · intro i
    rcases change i with same|⟨_,two⟩
    · rw [same]
      exact h.late i
    · have eq2 : |(f' i:ℝ)| = 2 := by exact_mod_cast two
      have one : (1:ℝ) ≤ ⌈m / d⌉₊ := by
        exact_mod_cast (show 1 ≤ ⌈m / d⌉₊ from Nat.ceil_pos.mpr (div_pos mp dp))
      linarith only [eq2,one,mul_nonneg gn (Nat.cast_nonneg (α := ℝ) ⌈m/d⌉₊)]

end
end MultiTotal.Bits
