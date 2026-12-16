import MultiDivision.Ordinary
import MultiMain.FirstProperty
import MultiMain.Geometry
import MultiTotalNext.Protection

/-! The two inputs for undersized ordinary parts. The protected
names survive in the late set, and the original graph controls
the size of the quota on the scale of the late palette. -/

namespace MultiTotal

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] {G : Graph V E} {P : Parts I V}
    {d N p : ℕ} {i : I} {θ₁ θ₂ η γ : ℝ}

theorem Graph.Geometry.ordinary_upper (bounds : G.Geometry P N d θ₁ η)
    (reg : ∀ x, G.deg x = d) (mu : G.mu ≤ 2) (dp : 0 < d) (fixed : P.opposite i = i)
    (tp : 0 ≤ θ₂) (pal : γ*d ≤ p) (tiny : 6*η ≤ θ₂*γ) :
    ((d + 2 - 2*(P.part i).card : ℕ) : ℝ) ≤ θ₂*p/2 := by
  by_cases under : 2*(P.part i).card < d+2
  · obtain ⟨size,_,cut,_⟩ := bounds.ordinary i fixed under
    exact Ordinary.scale _ tp (quota_small (P.part i) reg mu dp size cut).1 pal tiny
  rw [Nat.sub_eq_zero_of_le (le_of_not_gt under),Nat.cast_zero]
  positivity

namespace Protect

variable [Fintype I] {Q : G.PadGraphs P N d} {F : Finset E}
    {R R' : Finset (G.padHost P Q).EdgeType} {j k : ℕ} {t : ℝ}

theorem FirstProperty.ordinary_lower [inst : DecidableEq E]
    (first : FirstProperty G P Q F R R' j k t) (fixed : P.opposite i = i)
    {D : Finset E} (kept : F ⊆ D) :
    d + 2 - 2*(P.part i).card ≤ (D ∩ G.boundary (P.part i)).card := by
  have eq := Subsingleton.elim inst (Classical.typeDecidableEq E)
  subst inst
  by_cases under : 2*(P.part i).card < d+2
  · refine (first.quota i ⟨fixed,under⟩).trans (card_le_card ?_)
    intro f hf
    obtain ⟨a,b⟩ := mem_inter.mp hf
    exact mem_inter.mpr ⟨kept a,b⟩
  rw [Nat.sub_eq_zero_of_le (le_of_not_gt under)]
  exact Nat.zero_le _

end Protect
end
end MultiTotal
