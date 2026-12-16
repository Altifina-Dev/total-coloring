import MultiTotalNext.ProtectCharges

/-! The reserve-class estimate pays for protecting either kind of edge.
There is enough room to round each individual replacement pool up. -/

namespace MultiTotal.Protect

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {G : Graph V E} {W R F : Finset E}
    {H L : Finset V} {d : ℕ} {z : ℝ} {f : V → ℕ}

theorem supply (x : H) (charge : (G.star F x.val).card ≤ f x.val)
    (fx : (f x.val:ℝ) ≤ 2*(Real.log d)^2)
    (room : 6 + 4*(Real.log d)^2 ≤ z*d/8)
    (split : z*d/4 - 6 ≤ ((available G R ∅ H L x).card:ℝ)) :
    z*d/8 + lost G W F x.val ≤ ((available G R F H L x).card:ℝ) := by
  have sub : available G R ∅ H L x ⊆ available G R F H L x ∪ G.star F x.val := by
    intro e he
    obtain ⟨hit,other⟩ := mem_filter.mp he
    obtain ⟨name,inc⟩ := G.mem_star.mp hit
    by_cases h : e ∈ F
    · exact mem_union_right _ (G.mem_star.mpr ⟨h,inc⟩)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨G.mem_star.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp name).1,h⟩,inc⟩,other⟩)
  have size : ((available G R ∅ H L x).card:ℝ) ≤
      ((available G R F H L x).card:ℝ) + f x.val := by
    exact_mod_cast (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left charge _))
  have loss : (lost G W F x.val:ℝ) ≤ f x.val := by
    refine Nat.cast_le.mpr ((card_le_card ?_).trans charge)
    intro e he
    obtain ⟨a,b⟩ := G.mem_star.mp he
    exact G.mem_star.mpr ⟨(mem_inter.mp a).2,b⟩
  linarith only [fx,room,split,size,loss]

variable {A : ↥H → Finset E}

theorem star_charge (x : V) :
    (G.star (incoming H A) x).card ≤ fees G A x := by
  simpa [lost,incoming] using fees_bound G (incoming H A) A x

end
end MultiTotal.Protect
