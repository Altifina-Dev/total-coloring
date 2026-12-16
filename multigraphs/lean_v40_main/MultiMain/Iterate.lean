import MultiMain.Run
import MultiMain.Inherit
import MultiMain.StageCopies

/-! Induction on the remaining number of early colors. All the
inherited tests are on individual copies of the original sets, so
the incidence exponent does not increase with the number of stages. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Restore
open scoped Classical
noncomputable section

variable {d N j p : ℕ} [NeZero d] {θ γ β : ℝ}

private theorem whole_copies {V I C : Type} [DecidableEq V] [DecidableEq C]
    (L Z : I → Finset V) :
    parts C (whole L Z) = whole (parts C L) (parts C Z) := by
  funext k
  ext x
  simp only [parts,whole,mem_layer,mem_union]
  tauto

theorem iterate (sch : Schedule d N j p θ γ β) (r : ℕ) :
    ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq E]
      (G : Graph V E) (D : Finset E) (F : SimpleGraph V) [DecidableRel F.Adj]
      (T : Finset (Finset V)) (B : I → Finset E) (L Z : I → Finset V)
      (c : I → V → ℕ) (a : I → ℝ) {l t : ℕ},
      State G D d N j l t r θ γ β → History G F d l θ γ →
      Tests G D T B (whole L Z) c a d N p → Pads G D T B L Z a d N →
      ∃ n : ℕ, 0 < n ∧ (n-1)*2^j ≤ r ∧ Run d N j θ γ β G D F T L Z a l t r n := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro V E I _ _ _ _ _ G D F _ T B L Z c a l t st hist tests pads
    by_cases small : r ≤ 2^j
    · obtain ⟨M,pick⟩ := st.choose sch.plan small tests.load_at tests.size
      exact ⟨1,by decide,by simp,.last st small M pick⟩
    have big := lt_of_not_ge small
    obtain ⟨M,Q,K,J,adj,q,step,next,hist'⟩ := st.step sch hist big.le tests pads
    let C := erasedSet (univ \ univ.biUnion M) Q
    have tests' := tests.copies C K (simpleNames J) q
    rw [whole_copies L Z] at tests'
    have pads' := pads.copies C K (simpleNames J) q
    have pos : 0 < (2:ℕ)^j := by positivity
    have less : r - 2^j < r := Nat.sub_lt (pos.trans big) pos
    obtain ⟨n,np,lim,tail⟩ := ih _ less _ _ _ _ _ _ _ _ _ next hist' tests' pads'
    refine ⟨n+1,by omega,?_,.more st big M Q K J q step tail⟩
    have eq : n * 2^j = (n-1) * 2^j + 2^j := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel np]
    rw [Nat.add_sub_cancel,eq]
    omega

end
end MultiTotal.Stage
