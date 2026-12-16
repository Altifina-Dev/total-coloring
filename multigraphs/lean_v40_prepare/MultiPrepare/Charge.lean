import MultiPrepare.Combine

/-! Losses summed over the representatives of a whole core.
The second matching has only regular ends. -/

namespace MultiTotal.Prepare

open Finset TotalColoring TotalColoring.EvenHost
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (R : Finset V) {d N μ : ℕ}

open Factor

variable {G R} {J : Type} {cell : V → Option J} {X Z : Finset V}
    {M B F : Finset E} {T : Finset (Finset V)} [DecidableEq E]

namespace Repair

variable (h : Repair G R cell M X T N μ d B F Z)
include h

omit [Fintype V] [DecidableEq E] in
theorem no_second {x : V} (hx : x ∉ R) : (G.star B x).card = 0 := by
  have off : x ∉ many G R d X ∪ Z := by
    intro hit
    rcases mem_union.mp hit with a | b
    · exact hx (h.sub (mem_filter.mp a).1)
    · exact hx (mem_sdiff.mp (h.second.sub b)).1
  simp only [h.second.deg,off,↓reduceIte]

omit [Fintype V] in
theorem core (i : J) (S : Finset V) (isRep : ∀ x ∈ S, x ∉ R)
    (label : ∀ x ∈ S, cell x = some i) :
    (∑ x ∈ S, ((G.star (M ∪ B ∪ F) x).card:ℝ)) ≤ S.card + 40*μ*error d := by
  have incl : X \ many G R d X ⊆ R := sdiff_subset.trans h.sub
  have vertex (x : V) (hx : x ∈ S) :
      ((G.star (M ∪ B ∪ F) x).card:ℝ) ≤ 1 + ((row (dst G R) F x).card:ℝ) := by
    rw [h.loss,h.no_second (isRep x hx),add_zero,incoming G R incl h.extra.sub (isRep x hx)]
    exact_mod_cast Nat.add_le_add (h.thin x) (le_refl (row (dst G R) F x).card)
  have old : (∑ x ∈ S, (row (dst G R) F x).card) ≤
      (row (cell ∘ dst G R) F (some i)).card := by
    have eq (x : V) : row (dst G R) F x = F.filter (fun e => dst G R e = x) := by
      ext e
      simp only [row,mem_filter]
    simp_rw [eq]
    rw [sum_card_fiberwise_eq_card_filter]
    refine card_le_card fun e he => ?_
    simp only [row,mem_filter] at he ⊢
    exact ⟨he.1,label _ he.2⟩
  apply (sum_le_sum vertex).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← Nat.cast_sum]
  exact add_le_add le_rfl ((Nat.cast_le.mpr old).trans (h.extra.group i))

end Repair
end
end MultiTotal.Prepare
