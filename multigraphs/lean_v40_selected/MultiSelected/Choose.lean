import MultiSelected.Waiting
import MultiSelected.Screen
import MultiSelected.Tests
import MultiSelected.Contact
import MultiSelected.Open
import TotalColoring.FlowRunBudget

/-! Simultaneous path selection with the two waiting tests, the
light weights and the three types of opening test. This adapts
FlowChoose to the simple support and the named-edge setting. -/

namespace TotalColoring.Oriented.System

open Finset Selection Extraction Flow
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)

variable {I : Type} [Fintype I] (T : (D.multiMenu h).Parameters R) {L ν δ b : ℝ}
    (F : D.Zones b) (H : Transfers V C)
    (U : I → Finset (Trial V C n)) (k : I → ℕ)

def MultiContactReady (ν : ℝ) : Prop :=
  ∃ L' δ' E m H₀, (D.multiProcess h T).TailNumbers τ₁ θ ν (100*w) L' δ' E m H₀

set_option maxHeartbeats 3200000 in
theorem multi_choose_paths (ends : C → Finset V)
    (steps : (D.multiProcess h T).SmallSteps)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / d = 1 - T.epsilon / 8)
    (tp : 0 ≤ τ) (rd : Fintype.card C ≤ d)
    (screen : D.MultiScreened h T b) (roots : ∀ y, F.core y = ∅ ∨ y ∈ F.core y)
    (size : ∀ y, (F.core y).card ≤ 2*d)
    (mask : ∀ p, 1 + (D.interaction + b * F.cap p) ≤ 6 * d)
    (loss : ∀ v ∈ S, (∀ c, v ∉ ends c) →
      D.multi_transferMass h T H v ≤ Fintype.card C * τ + T.epsilon / 400 * d)
    (mean : 2 * (100*w) ≤ ν / 4) (contact : D.MultiContactReady h T ν)
    (support : D.RowSupport ((1+⌈L+2⌉₊)*d))
    (numbers : RunBudget L θ ν δ T.epsilon T.gamma n R d)
    (bounds : D.MultiOpenBounds h T U k (openMean L (lambdaBeta T.epsilon T.gamma) n) δ
      (⌈4002*L*(d:ℝ)⌉₊ * (Fintype.card C * routeCap n ((1+⌈L+2⌉₊)*d))) (2*(2*n+4)+2))
    : ∃ K, D.MultiRun h T F H (tests C n j X G (constraint G d θ X A)) U k ends
      (MultiTotal.First.Contacts.light G d θ X A j) ν θ K := by
  obtain ⟨c,e,poly,large,threshold⟩ := numbers.growth
  obtain ⟨t,le,cut,tiny,cutEq⟩ := numbers.cut
  obtain ⟨L',δ',E,m,H₀,tail⟩ := contact
  obtain ⟨nn,mass,rows,_⟩ := h.contacts.light_bounds j S (by have := h.big; omega) h.ht
  have nonneg : 0 ≤ 100 * w := mul_nonneg (by norm_num) h.pos
  have up : (∑ i, T.sigma i) * (100*w) ≤ ν / 4 :=
    (mul_le_mul_of_nonneg_right (D.multi_sigma_bound h T) nonneg).trans mean
  have mp : 0 ≤ openMean L (lambdaBeta T.epsilon T.gamma) n := by
    have lp := numbers.base
    have hp : 0 ≤ L := zero_le_one.trans lp
    have bn : 0 ≤ lambdaBeta T.epsilon T.gamma := (D.multiProcess h T).budget_nn
    unfold openMean
    positivity
  have p := poly _ rd
  exact D.multi_waiting h T F H (tests C n j X G (constraint G d θ X A)) U k ends
    steps tp endtime (le_refl (0:ℝ))
    screen.scale (by linarith only : T.epsilon / 100 + T.epsilon / 100 ≤ T.epsilon / 50)
    screen.pos screen.enough (fun i v hv => screen.miss v ((h.test_size i).1 hv))
    roots h.test_size (fun _ v hv _ out => loss v hv out)
    (MultiTotal.First.Contacts.light G d θ X A j) nn le cut tiny cutEq rows nonneg mass up tail
    h.light_parts h.light_touches support (fun q _ => size q.2.2.1) mask (fun v _ => h.test_load v)
    bounds.loads bounds.reverseLoads p.supportSize p.coreSize p.colors p.testSize p.loadSize p.uses
    large mp numbers.dp threshold bounds.caps

end
end TotalColoring.Oriented.System
