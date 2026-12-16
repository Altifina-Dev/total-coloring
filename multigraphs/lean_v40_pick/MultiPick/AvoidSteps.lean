import MultiSelected.AvoidSteps
import MultiShortcut.Jump

/-! Proposition 14.7, Step 6. The visited vertices are closed under
the old matching, so only a shortcut can enter them on a matching step.
For an ordinary core the denominator excludes the departing vertex. -/

namespace MultiTotal.Shortcut

open Finset Matrix Walk
open private MultiTotal.Walk.avoid_sum MultiTotal.Walk.core_sum from MultiSelected.AvoidSteps
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R U : Finset E}
    {A B : I → Finset V} {S Z : Finset V} {W : Finset (Finset V)}
    {d γ u L η a : ℝ} {μ : ℕ} (p : Data G R A B S d γ u L μ)

local notation "l₀" => (1/(10*(μ:ℝ)))
local notation "P" => (100*(μ:ℝ)/(γ*d))

include p

theorem Data.free_cap (hm : G.Matching U)
    (occ : ∀ i, hits G U (A i ∪ B i) ≤ 2*η*d)
    (tiny : 2*η ≤ l₀) (room : 1 ≤ l₀*d)
    {i : I} {x y : V} (fx : G.star U x = ∅) (fy : G.star U y = ∅)
    (link : Link A B i x y) :
    matching G U A B x y ≤ 1/(4*l₀*d) := by
  have enough := p.free_lower hm occ tiny i
  have lp : 0 < 4*l₀*d := by linarith only [room]
  have cross := div_le_div_of_nonneg_left zero_le_one lp
    (show 4*l₀*d ≤ max (∑ z ∈ A i, freeMass G U z) (∑ z ∈ B i, freeMass G U z) by
      linarith only [room,enough])
  rcases link with ⟨left,right⟩ | ⟨right,left⟩ | ⟨ord,hx,hy,ne⟩
  · rw [matching_cross G U A B hm p.zones.dis left right fx fy]
    exact cross
  · have sym : (matching G U A B)ᵀ = matching G U A B := by
      rw [matching,matchMatrix,transpose_add,transpose_add,actual_sym,short_sym,clique_sym]
    change (matching G U A B)ᵀ y x ≤ _
    rw [sym,matching_cross G U A B hm p.zones.dis left right fy fx]
    exact cross
  · rw [matching_ordinary G U A B hm p.zones.dis ord hx hy ne fx fy]
    rw [mass_one ord (fun z => (freeMass_range G U hm z).1)] at enough
    exact div_le_div_of_nonneg_left zero_le_one lp (by linarith only [room,enough])

omit [Fintype I] in
theorem Data.free_cap_le : 1/(4*l₀*d) ≤ P := by
  have dp := p.dp
  have mp : 0 < (μ:ℝ) := Nat.cast_pos.mpr p.mp
  rw [div_le_div_iff₀ (by positivity) (mul_pos p.gp dp)]
  calc
    _ ≤ 40*d := by linarith only [dp,mul_le_mul_of_nonneg_right p.gl dp.le]
    _ = _ := by field_simp; ring

variable (tests : AvoidTests G A B W) (ap : 0 ≤ a)
    (few : ∀ Y ∈ W, ((Y ∩ Z).card:ℝ) ≤ a)

include tests ap few

theorem Data.avoid_first (hm : G.Matching U)
    (occ : ∀ i, hits G U (A i ∪ B i) ≤ 2*η*d)
    (tiny : 2*η ≤ l₀) (room : 1 ≤ l₀*d)
    (closed : ∀ e ∈ U, G.a e ∈ Z ↔ G.b e ∈ Z) (x : V) (out : x ∉ Z) :
    ∑ y ∈ Z, matching G U A B x y ≤ a*P := by
  have pp : 0 ≤ P := div_nonneg (by positivity) (mul_pos p.gp p.dp).le
  refine MultiTotal.Walk.core_sum p.zones Z x _ ap pp (tests.core_le few) ?_
  intro y hy pos
  rcases matching_support G U A B hm x y pos with ⟨e,⟨he,hb⟩,_⟩ | ⟨fx,fy,i,link⟩
  · simp only [Graph.bundle,mem_filter,mem_univ,true_and] at hb
    obtain ⟨ne,ax,ay⟩ := hb
    have eq := closed e he
    unfold Graph.Inc at ax ay
    grind
  change Link A B i x y at link
  exact ⟨(p.free_cap hm occ tiny room fx fy link).trans p.free_cap_le,
    i,link.start,link.reverse.start⟩

theorem Data.avoid_jump (x : V) :
    ∑ y ∈ Z, reserve A B (actual G R u) x y ≤ 2*a*P := by
  let K := extra A B (remain (actual G R u))
  have pp : 0 ≤ P := div_nonneg (by positivity) (mul_pos p.gp p.dp).le
  have real : ∑ y ∈ Z, actual G R u x y ≤ a*P := by
    obtain ⟨Y,hY,cover⟩ := tests.neighbors x
    refine MultiTotal.Walk.avoid_sum Z Y _ pp (few Y hY) ?_
    intro y _ pos
    have ne : (R ∩ G.bundle x y).Nonempty := by
      by_contra fail
      rw [actual_apply,not_nonempty_iff_eq_empty.mp fail,card_empty,Nat.cast_zero,zero_div] at pos
      exact lt_irrefl _ pos
    obtain ⟨e,he⟩ := ne
    exact ⟨cover y e (mem_inter.mp he).2,
      (le_add_of_nonneg_right (extra_nonneg A B _ p.nn x y)).trans (p.cap x y)⟩
  have shortcuts : ∑ y ∈ Z, K x y ≤ a*P := by
    refine MultiTotal.Walk.core_sum p.zones Z x _ ap pp (tests.core_le few) ?_
    intro y _ pos
    obtain ⟨i,link⟩ := support pos.ne'
    exact ⟨(le_add_of_nonneg_left (p.base_kernel.nn x y)).trans (p.cap x y),
      i,link.start,link.reverse.start⟩
  simp only [reserve,Matrix.add_apply,sum_add_distrib]
  exact (add_le_add real shortcuts).trans_eq (by ring)

end
end MultiTotal.Shortcut
