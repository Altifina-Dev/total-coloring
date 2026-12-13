import TotalColoring.ReturnRows
import TotalColoring.ReturnSettings
import TotalColoring.ReturnDiagonal
import TotalColoring.ReturnEnergy
import TotalColoring.KernelSystem
import TotalColoring.Balance

/-! The three matrices are determined before any matching is
selected. In particular the exceptional assignments are available
for the stage tests at the required time. -/

namespace TotalColoring.Host.Parts

open StoppedWalk Finset Round
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℝ} {d : ℕ}
    (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]

def tests (γ m e b l z : ℝ) :=
  triple (P.transition G Q) (P.liveZone G L d) (P.exception G Q z) d γ l (returnTime m γ e b l)

variable {P G Q} {γ s ε β m e b l z : ℝ} {N j : ℕ} {R : P.Rows G L d}
    (h : P.WalkInput G R Q N j γ (L/s))
    (t : Settings L γ s ε β m e b l z)

include h t

theorem WalkInput.test_range (rich : P.Rich G Q (P.liveZone G L d) m e b) :
    ∀ i x y, 0 ≤ P.tests G Q γ m e b l z i x y ∧ P.tests G Q γ m e b l z i x y ≤ 1 := by
  have large : 2.5*b ≤ min e m := le_min (by linarith only [t.ext,t.pos]) t.order
  have z0 : 0 ≤ z := by linarith only [t.exception,h.eta_pos]
  refine h.jump_law.triple_range _ _ _ _ _ _ h.ready.pos t.gp (zero_lt_one.trans_le t.width)
    h.jump_cap ?_
  intro x live regular
  exact h.return_diagonal rich t.pos z0 large t.width t.wide t.few t.low x live
    (P.exception_none G Q z live regular)

theorem WalkInput.assignment_input (S) (hs : S ∈ P.assignments G Q z) : S.card ≤ d :=
  h.assignments_size (by linarith only [t.exception,h.eta_pos] : 0 < z)
    (by linarith only [t.exception,h.eta_pos]) S hs

end
end TotalColoring.Host.Parts

namespace TotalColoring.Host

open Parts StoppedWalk Finset Round Stages
open scoped Classical

variable {L γ s ε β m e b l z : ℝ} (t : Settings L γ s ε β m e b l z)

include t

theorem Settings.select :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
      (G : SimpleGraph V) [DecidableRel G.Adj] (R : P.Rows G L d) (j r : ℕ),
      G.IsRegularOfDegree d → P.Bounds G d L → P.Realized G R β →
      P.Mixed G d L ε β → P.PairSizes G d (L/s) → Reserve.share j = γ / 4 →
      r ≤ d → d ≤ 2*r → (r:ℝ) + γ*d ≤ d + 2 → Supports P G R 0 j γ s →
      ∃ (Q : SimpleGraph (P.Vertex G L d)) (_ : DecidableRel Q.Adj)
        (J : Fin r → SimpleGraph (P.Vertex G L d))
        (B : Oriented.System.Classes (P.unionGraph G J) (Fin r)),
        P.WalkInput G R Q (window L d) j γ (L/s) ∧
        TestScale L γ (L/s) ε β m e b (window L d) d ∧
        P.Classes G R Q (P.assignments G Q z) J γ s ∧
        P.Early G R B (P.tests G Q γ m e b l z) γ s := by
  obtain ⟨A,high⟩ := t.enough
  obtain ⟨B,ready⟩ := eventually_ready t.height
  obtain ⟨C,select⟩ := balance_early L γ s t.height t.gp t.gl t.large
  refine ⟨max (max A B) C, ?_⟩
  intro d hd V I _ _ P G _ R j r reg bounds realized mixed sides eq rd half room supports
  obtain ⟨dab,dc⟩ := max_le_iff.mp hd
  obtain ⟨da,db⟩ := max_le_iff.mp dab
  obtain ⟨test,big,width,_,reserve⟩ := high d da
  obtain ⟨Q,dec,jump,offer⟩ := supports
  have h : P.WalkInput G R Q (window L d) j γ (L/s) :=
    ⟨reg,ready d db,bounds,sides,jump,eq,t.gp,t.gl,big,width⟩
  obtain ⟨J,a⟩ := offer (P.assignments G Q z) r (h.assignment_input t)
    (fun x => by
      rw [pow_zero]
      refine le_trans (le_of_eq (congrArg Finset.card ?_)) (P.assignments_few G Q z x)
      apply congrArg (fun inst => @Finset.filter _ (fun S => x ∈ S) inst (P.assignments G Q z))
      exact Subsingleton.elim (α := DecidablePred (fun S : Finset (P.Vertex G L d) => x ∈ S))
        _ _) rd room
  have rich := h.live_rich test realized mixed
  obtain ⟨M,early⟩ := select d dc P G R Q (P.assignments G Q z) r J reg bounds realized.regular
    rd half a (P.tests G Q γ m e b l z) (h.jump_law.triple_symm _ _ _ _ _ _)
    (h.test_range t rich) (fun x _ _ => h.triple_rows a t.width t.slope (returnTime_two _ _ _ _ _)
      t.exception reserve x)
  exact ⟨Q,dec,J,M,h,test,a,early⟩

end TotalColoring.Host
