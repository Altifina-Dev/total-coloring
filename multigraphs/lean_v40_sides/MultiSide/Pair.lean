import MultiSide.Plain
import MultiSide.LocalReady

/-! Bounds on both sides of a single paired replacement. -/

namespace MultiTotal.Side

open Finset Attach MultiTotal.Group
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    {p d : ℕ} {θ γ η : ℝ} {S U W : Finset V} {s : ℤ} {paired : Prop}

theorem paired_plan (sc : Scale p d θ γ η) (pair : paired)
    (sets : S = U ∪ W) (apart : Disjoint U W)
    (mass : ((incidences G univ U + incidences G univ W : ℕ):ℝ) ≤ 2*η*d^2)
    (size : (s.natAbs:ℝ) ≤ η*d)
    (cap : ∀ v ∈ S, (G.deg v:ℝ) ≤ p/200)
    (enough : (p:ℝ)/50 ≤ (G.boundary S).card)
    (signed : 100 * |signedLate p (incidences G univ U) (incidences G univ W) s| ≤ p) :
    LocalPlan G S U W paired s p θ (limit d γ η) := by
  subst S
  have num := count_upper sc.gp sc.gl sc.en sc.tiny sc.large sc.pal mass size
  have bound := limit_count sc mass size
  obtain ⟨C,fin,f,F,inst,H,A,B,z,sep,h,test,a,b⟩ :=
    Side.ready_paired G apart sc.even sc.pos (by linarith only [sc.small]) num cap enough signed
  refine ⟨C,fin,f,F,inst,H,sep,h.model,fun no => (no pair).elim,
    fun _ => ⟨A,B,z,h,test,?_,?_⟩⟩
  · exact (Nat.cast_le.mpr a).trans ((le_add_of_nonneg_right zero_le_one).trans bound)
  · exact (Nat.cast_le.mpr b).trans ((le_add_of_nonneg_right zero_le_one).trans bound)

end
end MultiTotal.Side
