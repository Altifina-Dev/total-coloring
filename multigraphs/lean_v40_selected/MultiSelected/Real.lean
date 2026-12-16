import MultiSelected.Run
import MultiSelected.Counts
import MultiSelected.Mass
import TotalColoring.ContactBudget
import TotalColoring.OpenThreshold

/-! Selection on the multigraph paths. Adapted from RouteReal in v66,
with the forced contacts obtained from Claim 10.3. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C I J P : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [Fintype I] [Fintype J] [Fintype P]
    {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)
    (T : (D.multiMenu h).Parameters R) (F : D.Zones b) (H : Transfers V C)
    (Y : I → Finset (Site V C n)) (U : J → Finset (Trial V C n)) (k : J → ℕ)

theorem multi_real_run (steps : (D.multiProcess h T).SmallSteps) (htau : 0 ≤ τ)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / d = 1 - T.epsilon / 8)
    {err small core t : ℝ} (nonneg : 0 ≤ core)
    (scale : 2 * τ + ((D.multiProcess h T).badFactor + 1) * τ₁ + core ≤ T.epsilon / 6)
    (fine : err + small ≤ T.epsilon / 50) (pos : 0 ≤ D.interaction + b)
    (enough : D.multi_cost h T (b := b) + (∑ i, T.sigma i) / d * t ≤ τ + 3 * core / 10 + small)
    (miss : ∀ i, ∀ v ∈ Y i, (∑ j, T.sigma j) * ((D.multiMenu h).missedAt v).card / d ≤ err)
    (roots : ∀ y, F.core y = ∅ ∨ y ∈ F.core y)
    (sets : ∀ i, Y i ⊆ (D.multiMenu h).real ∧ ((Y i).card : ℝ) ≤ d)
    (transfer : let W := D.multiProcess h T
                ∀ i, ∀ v ∈ Y i, ∑ p ∈ (W.graph.incident v).filter
                  (fun p => ¬H.safe p), W.weight p ≤ t)
    (weight : P → V → ℝ) (nn : ∀ s v, 0 ≤ weight s v)
    {t₀ θ' ν a L δ E₀ m H₀ : ℝ} (le : t₀ ≤ θ') (cut : 0 < t₀)
    (tiny : 2 * t₀ ≤ 1) (cutEq : (d : ℝ) * t₀ ^ 16 = 1)
    (rows : ∀ v, ∑ s, weight s v ≤ 1)
    (ha : 0 ≤ a) (mass : ∀ s, ∑ v ∈ S, weight s v ≤ a * d)
    (mean : (∑ i, T.sigma i) * a ≤ ν / 4)
    (numbers : (D.multiProcess h T).TailNumbers τ₁ θ' ν a L δ E₀ m H₀)
    {K L₀ M N a₀ u u' : ℕ}
    (parts : ∀ s, (univ.filter fun v => weight s v ≠ 0).card ≤ M)
    (touches : ∀ v, (univ.filter fun s => weight s v ≠ 0).card ≤ N)
    (support : D.RowSupport K)
    (size : ∀ p ∈ (D.multiProcess h T).active, (F.core p.2.2.1).card ≤ L₀)
    (maskMass : ∀ p, 1 + (D.interaction + b * F.cap p) ≤ 6 * d)
    (vertices : ∀ v ∈ (D.multiMenu h).real, (readers univ Y v).card ≤ a₀)
    (loads : ∀ i, (U i ∩ (D.multiProcess h T).active).card ≤ u)
    (reverseLoads : ∀ p ∈ (D.multiProcess h T).active, (readers univ U p).card ≤ u')
    {c e : ℕ} (supportSize : K ≤ c * d ^ e)
    (coreSize : L₀ + 2 * N * M * Fintype.card C ≤ c * d ^ e)
    (colors : Fintype.card C ≤ c * d ^ e) (testSize : a₀ ≤ c * d ^ e)
    (loadSize : max u (M * (Fintype.card C * routeCap n K)) ≤ c * d ^ e)
    (uses : u' + 2 * N ≤ c * d ^ e)
    (large : ContactData.budgetThreshold R (Zones.growthExponent n R e) ν T.epsilon
      (lambdaBeta T.epsilon T.gamma) ((Zones.growthCoefficient n R c : ℝ) + 1) 6 ≤ d)
    {μ η : ℝ} (hμ : 0 ≤ μ) (hη : 0 < η) (threshold : openThreshold n R c e μ η ≤ d)
    (caps : ∀ i, OpenCap d (k i) μ η
      (lambdaBeta T.epsilon T.gamma * (∑ p ∈ U i, full S D.weights p) / d)) :
    let E := realContacts S n weight nn t₀ θ' ν le numbers.pos.le
    let W := D.multiProcess h T
    let K := D.multi_survivors h T F H E
    ∃ table, W.process.recipe.calibrated table ∧
      ∃ x, W.GoodRun table K Y U k x ∧
        (∀ c s, E.load K c s E.θ x ≤ E.ν) ∧
        (∀ c y, ((testsAt n c (endsIn (F.core y))).filter (fun p => K p x)).card ≤ F.k y) ∧
        (∀ p, K p x → H.safe p ∧ 0 < full S D.weights p) ∧
        ∀ p q, K p x → K q x → q ≠ p →
          (q.1 = p.1 → Disjoint (visits p) (visits q)) ∧
          ∀ e ∈ jumpsOf p, ∀ i, ¬StoppedWalk.sameEdge e.1 e.2
            (q.2.2.2.2 i).1 (q.2.2.2.2 i).2 := by
  intro E W K'
  have hd : 1 ≤ d := (by decide : 1 ≤ 5).trans h.big
  have growth := Zones.screenedLimit_growth_real n R hd supportSize coreSize colors
    testSize loadSize uses
  have risk := Zones.screened_risk n R hd supportSize coreSize colors testSize loadSize uses
  have counts := D.multi_real_counts h T F Y U E (fun _ => rfl) cut.le parts touches roots
    support size sets vertices loads reverseLoads
  have tails := D.multi_real_tails h T weight nn le numbers.pos.le cut mass numbers
  have dp : 0 < (d : ℝ) := W.positive
  refine D.multi_contact_run h T F H E Y U k steps htau endtime nonneg scale fine pos enough
    miss roots sets transfer tails counts (l := 6 * d) (m := a * d) ?_ ?_
  · refine E.budget_of_threshold W F.inspect cut tiny numbers.pos
      (by positivity) (by positivity) rows ?_ ?_ ?_ (mul_le_of_le_one_left dp.le
        numbers.cost.size) (B := 6) le_rfl cutEq growth (Nat.cast_le.mpr large)
    · intro col s
      exact (D.multi_real_charge_mass h T weight nn le numbers.pos.le col s θ').trans (mass s)
    · change (∑ i, T.sigma i) / (d : ℝ) * (a * d) ≤ ν / 4
      exact le_trans (le_of_eq (by field_simp)) mean
    · exact fun p => (D.multi_real_mask_mass h T F p).trans (maskMass p)
  · intro i
    obtain ⟨t, m', ht, bound, tail⟩ := openThreshold_spec hμ hη threshold (caps i)
    refine ⟨t, m', ht, ?_, tail.trans risk⟩
    refine le_trans ?_ bound
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sum_le_sum (fun p _ => ((D.multiMenu h).weight_bound p).2)) W.budget_nn) dp.le

end
end TotalColoring.Oriented.System
