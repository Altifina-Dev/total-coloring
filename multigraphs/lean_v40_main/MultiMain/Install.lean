import MultiMain.Iterate
import MultiMain.ProjectRun
import MultiMain.InitialPads
import MultiMain.FirstHistory
import MultiMain.RestrictCosts

/-! From a protected working factor to all the early colors on the
vertices present before its restoration. The tests refer to the
unmodified original names. Both the later and initial joining edges
are dropped, and the two costs are recorded separately. -/

namespace MultiTotal.Stage

open Finset Graph Factor Protect TotalColoring.Reserve TotalColoring.Restore
open scoped Classical
noncomputable section

variable {V E I K B : Type} [Fintype V] [Fintype E] [Fintype I]
    [dv : DecidableEq V] [DecidableEq E] {G : Graph V E} {layout : PadLayout G B}
    {D W R F : Finset E} {H Y : Finset V} {S : K → Finset V}
    {f : V → ℕ} {A : ↥H → Finset E} {T : Finset (Finset V)}
    {U : I → Finset E} {L Z : I → Finset V} {c : I → V → ℕ} {a : I → ℝ}
    {d N j p h k u r s : ℕ} [NeZero d] {θ η β : ℝ}

theorem install (sch : Schedule d N j p θ (4*share u) β)
    (deg : Degrees d u k h) (late : 4*share u*d ≤ s) (split : r + s = d + 2)
    (m : Restoration layout W R F H Y S f d N h (θ*(4*share u)) η β A)
    (bound : ∀ x, G.deg x ≤ d+1) (original : ∀ x, (G.star (univ \ D) x).card ≤ 1)
    (tests : Tests G D T U (whole L Z) c a d N p)
    (pads : Pads G D T U L Z a d N) :
    let C := surviving W F A m.removed
    ∃ (n : ℕ) (M : Fin r → SimpleGraph V) (b w : V → ℕ),
      0 < n ∧ n ≤ 2*ticks d+1 ∧
      FirstOutput (G.spanning C) (G.view univ) T L Z a M b w d N n (4*share u) ∧
      ∀ x, w x ≤ m.q x := by
  have eqV : dv = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst dv
  let C := surviving W F A m.removed
  have st := launch sch.plan deg late split m original
  have hist := first_history deg m bound
  have tests' := tests.initial_copies C m.q
  have eq : parts (Copies d) (whole L Z) =
      whole (parts (Copies d) L) (parts (Copies d) Z) := by
    funext z
    ext x
    simp only [parts,whole,mem_layer,mem_union]
    tauto
  rw [eq] at tests'
  have pads' := pads.initial_copies C m.q
  obtain ⟨n,np,lim,run⟩ := iterate sch r _ _ _ _ _ _ _ _ _ st hist tests' pads'
  have num := sch.plan.w.stages (n-1) (lim.trans (st.width.trans st.td))
  obtain ⟨M,b,later⟩ := run.project (by unfold share; positivity)
    (fun z => (tests'.param z).1) (fun z => pads'.sep z z) hist.1
  have low (x) : m.q x ≤ d := (Nat.le_add_left _ _).trans ((m.pruned.reg x).le.trans deg.hd)
  obtain ⟨M',b',w,out,paid⟩ := project_first (G.spanning C) low later (false,⟨0,NeZero.pos d⟩)
  exact ⟨n,M',b',w,np,by omega,out,paid⟩

end
end MultiTotal.Stage
