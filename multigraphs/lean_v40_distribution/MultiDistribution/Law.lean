import MultiDistribution.Reduce
import MultiDistribution.Augment
import MultiDistribution.MissSystem
import MultiDistribution.Layer

/-! The matching law once the odd-set inequality has been checked
for unions of whole sets of representatives and regular vertices. -/

namespace MultiTotal.Distribution.Layer

open Finset TotalColoring.Edmonds
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
  {G : Graph V E} (P : Layer G I)

structure Law where
  m : V → ℝ
  assigned : P.LawMiss m
  a : V → V → ℝ
  pairs : ∀ x y, a x y ≠ 0 → ∃ i, x ∈ P.B i ∧ y ∈ P.B i ∧
    ((P.R i).Nonempty → (x ∈ P.L i ∧ y ∈ P.R i) ∨ (x ∈ P.R i ∧ y ∈ P.L i))
  prob : Finset (E ⊕ AugEdge a) → ℝ
  marg : Marginals (augWeight P.weight a) prob
  supp : ∀ T, 0 < prob T → (aug G a).Matching T
  miss : ∀ x, (∑ T, if (aug G a).star T x = ∅ then prob T else 0) = m x

variable {P}

omit [Fintype V] [Fintype I] [Fintype E] [DecidableEq E] in
theorem regular_miss {m : V → ℝ} (h : P.LawMiss m) {S : Finset V} (sub : S ⊆ P.M) :
    ∑ x ∈ S, m x = (S.card:ℝ) / P.n := by
  rw [sum_congr rfl fun x hx => h.regular x (sub hx),sum_const,nsmul_eq_mul,ρ]
  ring

theorem Base.law (h : P.Base)
    (test : ∀ m : V → ℝ, P.LawMiss m → (∀ x, 0 ≤ m x) →
      ∀ S : Finset V, Odd S.card → Whole P.B S → (∃ i, P.B i ⊆ S) →
      1 ≤ P.r * (G.boundary S ∩ P.F).card + ∑ x ∈ S, m x) :
    Nonempty P.Law := by
  have low (i) (x) (_ : x ∈ P.B i) : 0 ≤ P.load x := mul_nonneg h.rate_nn (Nat.cast_nonneg _)
  have size (i) : 500 ≤ (P.L i).card ∧ 4 ≤ P.δ * (P.L i).card :=
    ⟨le_trans (by decide : 500 ≤ 10000) (h.left i).1,(h.left i).2⟩
  have right (i) (hi : (P.R i).Nonempty) : 500 ≤ (P.R i).card ∧ 4 ≤ P.δ * (P.R i).card :=
    ⟨le_trans (by decide : 500 ≤ 10000) (h.right i hi).1,(h.right i hi).2⟩
  obtain ⟨m,hm⟩ := assign_family P.L P.R P.load P.mass P.δ P.ρ P.M h.groups h.delta_pos
    h.amt h.cap h.dis size right low h.rep h.diff
  obtain ⟨a,hs,opp⟩ := hm.system h.groups h.small (by unfold ρ; positivity)
    h.amt h.dis (fun i => (h.left i).1) (fun i hi => (h.right i hi).1) h.ratio low
  have wn (e : E) : 0 ≤ P.weight e := by
    unfold weight
    split
    · exact h.rate_nn
    exact le_rfl
  have degree (x) :
      (∑ e ∈ G.star univ x, P.weight e) + (∑ y, aggregate a x y) + m x = 1 := by
    rw [P.star_weight]
    by_cases hx : x ∈ P.M
    · have kp := h.kp
      rw [hs.reg hx,hm.regular x hx,load,h.reg x hx,r,ρ,div_mul_cancel₀ _ (by positivity)]
      ring
    · have ex : ∃ i, x ∈ P.B i := by
        by_contra! no
        exact hx ((h.groups.regular x).mpr no)
      obtain ⟨i,hi⟩ := ex
      rw [hs.rep i hi]
      ring
  have regular (S) (sub : S ⊆ P.M) (ne : S.Nonempty) : 1 ≤ bill G P.weight m S := by
    rw [bill,P.sum_weight,regular_miss (P := P) hm sub]
    exact regular_cost G P.F P.M h.rate h.reg h.mult h.gap h.kp h.np sub ne
  have whole (S) (odd : Odd S.card) (all : Whole P.B S) (hit : ∃ i, P.B i ⊆ S) :
      1 ≤ bill G P.weight m S := by
    rw [bill,P.sum_weight]
    exact test m hm hs.nn S odd all hit
  obtain ⟨p,hp,supp,miss⟩ := augmented_law G P.weight (aggregate a) m wn hs.nonneg hs.symm
    hs.diagonal hs.nn degree (hs.reduce G P.weight wn degree regular whole)
  refine ⟨⟨m,hm,_,?_,p,hp,supp,miss⟩⟩
  intro x y ne
  obtain ⟨i,hit,hx,hy⟩ := hs.supported ne
  exact ⟨i,hx,hy,fun present => opp i present x y hit⟩

end
end MultiTotal.Distribution.Layer
