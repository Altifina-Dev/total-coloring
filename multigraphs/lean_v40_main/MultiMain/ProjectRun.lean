import MultiMain.Run
import MultiMain.ProjectStep

/-! Forget the intermediate host types by projecting each later
stage into one specified copy of its predecessor. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Restore
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {F : SimpleGraph V} {T : Finset (Finset V)} {L Z : I → Finset V}
    {a : I → ℝ} {D : Finset E} {d N j l t r n : ℕ} [NeZero d] {θ γ β : ℝ}

theorem Run.project (run : Run d N j θ γ β G D F T L Z a l t r n)
    (gp : 0 < γ) (pos : ∀ i, 0 ≤ a i) (sep : ∀ i, Disjoint (L i) (Z i))
    (sub : G.view univ ≤ F) :
    ∃ (M : Fin r → SimpleGraph V) (b : V → ℕ), Projected G F T L Z a M b d N n γ := by
  induction run with
  | last st short M pick =>
    exact ⟨_,_,pick.project gp pos⟩
  | @more V E I _ _ _ _ G D F T L Z a l t r n st long M Q K J adj q step tail ih =>
    have dis (z : Copies d × I) : Disjoint (parts (Copies d) L z) (parts (Copies d) Z z) := by
      refine disjoint_left.mpr fun x hx hy => disjoint_left.mp (sep z.2)
        ((mem_layer _ _ _).mp hx).2 ((mem_layer _ _ _).mp hy).2
    obtain ⟨U,b,later⟩ := ih (fun z => pos z.2) dis le_sup_right
    have result := step.combine st.reg st.td sep sub later (false,⟨0,NeZero.pos d⟩)
    rwa [Nat.add_sub_of_le long.le] at result

end
end MultiTotal.Stage
