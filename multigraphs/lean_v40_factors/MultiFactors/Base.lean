import MultiFactors.Ground
import MultiFactors.Track
import MultiFactors.Gap
import MultiFactors.Names
import MultiFactors.Load

/-! Regularity, the regular-set gap and signed loads on the
temporary factor. -/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer Factor
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    {F : Finset E} {k : ℕ}


variable [Fintype E] {T} {j : ℕ} {b η : ℝ}

private theorem enough {μ r : ℕ} (mp : 0 < μ) (hr : 10000*μ ≤ r) :
    10000 ≤ r ∧ 4 ≤ (1/(20*(μ:ℝ)))*r := by
  refine ⟨by omega,?_⟩
  have large : 10000*(μ:ℝ) ≤ r := by exact_mod_cast hr
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [large,Nat.cast_nonneg (α := ℝ) μ]

theorem Track.gap (h : T.Track F k j b T.ε) (o : T.Ground j b η) (kp : 0 < k) :
    ∀ S ⊆ P.X ∪ P.W, S.card ≤ T.n →
      2 * ((G.inside S ∩ F).card:ℝ) ≤ (1-T.g)*k*S.card := by
  apply P.gap (P.gap_low h.induced o.gap o.room kp o.dp)
    (fun x hx => h.regular x (.inr hx)) _ o.small
  intro x hx
  apply (le_div_iff₀ (by positivity : 0 < (k:ℝ))).mp
  linarith only [(abs_le.mp (h.reps x (.inr hx))).1,o.heavy x hx,o.tiny]

theorem Track.base (h : T.Track F k j b T.ε) (o : T.Ground j b η) (legal : T.Legal F)
    (kp : 0 < k) (rate : (T.μ:ℝ) ≤ T.g*k) : (T.layer F k).Base := by
  have np : 1 ≤ T.n := o.dp.trans_le o.dn
  have one : (1:ℝ) ≤ T.n := by exact_mod_cast np
  have pos : 0 < (k:ℝ) := by positivity
  refine ⟨o.dp,np,kp,o.mp,o.gp,rate,(fun x hx => h.regular x (mem_union.mp hx)),
    legal.mult,h.gap o kp,T.groups,o.amt,o.cap,?_,?_,?_,o.ratio,?_,?_⟩
  · intro i
    apply disjoint_left.mpr
    intro x hx hy
    have bad : true = false := (mem_filter.mp hx).2.2.2.symm.trans (mem_filter.mp hy).2.2.2
    cases bad
  · exact fun i => enough o.mp (o.left i)
  · exact fun i hi => enough o.mp (o.right i hi)
  · intro i x hx
    obtain ⟨hw,hi⟩ := (T.mem_B i x).mp hx
    have low : x ∉ P.X := by
      intro hX
      have bad := hi.symm.trans ((P.cells x).mpr hX)
      cases bad
    refine load_small pos one (Nat.cast_nonneg _) (le_trans ?_ (o.rep x low hw))
    change ((G.star F x).card:ℝ)/k ≤ _
    linarith only [(abs_le.mp (h.degree x)).2]
  · intro i hi
    have bal := load_balance pos (Nat.cast_pos.mpr o.dp) (Nat.cast_le.mpr o.dn)
      one o.eta (o.imbalance i hi) (h.signs i hi) (o.budget i)
    rw [← o.diff i hi,signed_eq F i,mul_sub,mul_sum,mul_sum] at bal
    exact bal

end
end MultiTotal.Division.Frame
