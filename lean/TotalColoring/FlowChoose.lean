import TotalColoring.FlowRunBudget
import TotalColoring.FlowOpenBounds
import TotalColoring.FlowScreen
import TotalColoring.FlowContact
import TotalColoring.FlowZonesHolders

/-! Selection on the two waiting tests and all three open-path tests
with the actual contact weights. The tentative set of a color is
read directly from the free sites of its current matching. -/

namespace TotalColoring.Oriented.System

open Finset Selection Extraction Flow
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)

variable {I : Type} [Fintype I] (T : D.Plan h R) {L ν δ b : ℝ}
    (F : D.Zones b) (H : Transfers V C)
    (U : I → Finset (Trial V C n)) (k : I → ℕ)
    {G₀ : SimpleGraph V} (old : Classes G₀ C) (mat : D.Realization H old)

def ContactReady (ν : ℝ) : Prop :=
  ∃ L' δ' E m H₀, (D.processData h T).TailNumbers τ₁ θ ν (100*w) L' δ' E m H₀

theorem choose_paths (timing : D.Timed h T) (tp : 0 ≤ τ) (rd : Fintype.card C ≤ d)
    (screen : D.Screened h T b) (roots : ∀ y, F.core y = ∅ ∨ y ∈ F.core y)
    (size : ∀ y, (F.core y).card ≤ 2*d)
    (mask : ∀ p, 1 + (D.interaction + b * F.cap p) ≤ 6 * d)
    (loss : ∀ v ∈ S, (∀ c, ¬old.free c v) →
      D.transferMass h T H v ≤ Fintype.card C * τ + T.epsilon / 400 * d)
    (mean : 2 * (100*w) ≤ ν / 4) (contact : D.ContactReady h T ν)
    (support : D.RowSupport ((1+⌈L+2⌉₊)*d))
    (numbers : RunBudget L θ ν δ T.epsilon T.gamma n R d)
    (bounds : D.OpenBounds h T U k (openMean L (lambdaBeta T.epsilon T.gamma) n) δ
      (⌈4002*L*(d:ℝ)⌉₊ * (Fintype.card C * routeCap n ((1+⌈L+2⌉₊)*d))) (2*(2*n+4)+2))
    (pre : Protected h T H old)
    (previous : ∀ c i, (∑ y ∈ S.filter (old.free c),
      if h.weight i y ≤ θ then h.weight i y else 0) ≤ ν) :
    ∃ (P₀ : Trial V C n → Prop) (Z₀ : D.Pack H P₀),
      D.AfterSwitch h T F H (tests C n j X G (constraint G d θ X A)) U k old
        h.weight θ ν P₀ (Z₀.switched mat) ∧
      ∀ c y, ((testsAt n c (endsIn (F.core y))).filter P₀).card ≤ F.k y := by
  obtain ⟨c,e,poly,large,threshold⟩ := numbers.growth
  obtain ⟨t,le,cut,tiny,cutEq⟩ := numbers.cut
  obtain ⟨L',δ',E,m,H₀,tail⟩ := contact
  let ends := fun c => S.filter (old.free c)
  have nonneg : 0 ≤ 100 * w := mul_nonneg (by norm_num) h.pos
  have up : (∑ i, T.sigma i) * (100*w) ≤ ν / 4 :=
    (mul_le_mul_of_nonneg_right (Plan.sigma_bound D h T) nonneg).trans mean
  have mp : 0 ≤ openMean L (lambdaBeta T.epsilon T.gamma) n := by
    have lp := numbers.base
    have hp : 0 ≤ L := zero_le_one.trans lp
    have nn : 0 ≤ lambdaBeta T.epsilon T.gamma := (D.processData h T).budget_nn
    unfold openMean
    positivity
  have p := poly _ rd
  refine D.holders_waiting_zones h T F H (tests C n j X G (constraint G d θ X A)) U k old mat ends
    (fun _ _ _ hit => (mem_filter.mp hit).2) timing.steps tp timing.endtime (le_refl (0:ℝ))
    screen.scale (by linarith only : T.epsilon / 100 + T.epsilon / 100 ≤ T.epsilon / 50)
    screen.pos screen.enough screen.miss roots h.test_size ?_ h.weight h.weight_nn le cut tiny
    cutEq h.weight_rows nonneg h.weight_mass up tail h.weight_parts h.weight_touches
    support (fun q _ => size q.2.2.1) mask (fun v _ => h.test_load v) bounds.loads
    bounds.reverseLoads p.supportSize p.coreSize p.colors p.testSize p.loadSize p.uses
    large mp numbers.dp threshold bounds.caps pre previous
  exact fun _ v hv _ out => loss v hv fun c free => out c (mem_filter.mpr ⟨hv,free⟩)

end
end TotalColoring.Oriented.System
