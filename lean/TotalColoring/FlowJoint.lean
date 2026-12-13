import TotalColoring.FlowConflict
import TotalColoring.FlowGuard
import TotalColoring.FlowLight
import TotalColoring.FlowLoadsTable

/-! Section 7, Step 4. Choose all transfers at once under the
counting budgets, the two weighted budgets and the explicit
bounds on the probabilities of visits and jump insertions. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)
    {starts : C → Finset V} {n₀ : ℕ}

open Flow

def nearEnd (x y : V) := x ∈ S ∧ y ∈ D.protectNear h x

theorem nearEnd_sym (x y : V) (adj : D.nearEnd h x y) : D.nearEnd h y x := by
  have inside := D.protectNear_sub h x adj.2
  exact ⟨inside,(D.protectNear_flip h inside adj.1).mp adj.2⟩

theorem nearEnd_degree (x : V) (hx : x ∈ S) : (S.filter (D.nearEnd h x)).card ≤ d := by
  have sub : S.filter (D.nearEnd h x) ⊆ D.protectNear h x := fun _ h' => (mem_filter.mp h').2.2
  exact (card_le_card sub).trans (Nat.cast_le (α := ℝ) |>.mp (D.protectNear_size h x hx))

def SafeTransfers (x : Index starts → Pick V n₀) :=
  ∀ i j, i ≠ j → ¬ conflict S (D.nearEnd h) i (x i) j (x j)

variable {P : Type} [Fintype P]

theorem joint_transfers (U : Flow.Table starts n₀)
    (ht : 0 ≤ τ) (half : d ≤ 2 * Fintype.card C) (rd : Fintype.card C ≤ d)
    {τ₂ visit ins : ℝ} (tp : 0 ≤ τ₂) (cap : U.EndCap (τ₂ / d)) (hn : 0 < n₀)
    (vn : 0 ≤ visit) (jn : 0 ≤ ins)
    (clean : ∀ i a, 0 < U.law.atom i a → ∀ v ∈ Pick.tail a, v ∉ starts i.1)
    (off : ∀ i a, 0 < U.law.atom i a → a.2 = none → a.1 ∉ S)
    (visits : ∀ c v, U.visitLoad c v ≤ visit)
    (jumps : ∀ x y, U.insertLoad x y ≤ ins)
    (small : 2 * n₀ * visit + n₀ * ins ≤ 1/100) (low : τ₂ ≤ 1/100)
    {m k : ℕ} (inc : (1/2:ℝ)^m * d ≤ 1/128)
    (guard : 32 * (3 * (d:ℝ) / 5 * τ₂) + 2 * m + 6 ≤ (d:ℝ) / 5 * τ)
    {θ' ν a : ℝ} (f : P → V → ℝ) (pos : 0 < θ')
    (nn : ∀ s y, 0 ≤ f s y) (mass : ∀ s, ∑ y ∈ S, f s y ≤ a*d)
    (rows : ∀ y, ∑ s, f s y ≤ 1) (tiny : ∀ s y, f s y ≤ θ')
    (fee : (1/2:ℝ)^k * (1/θ') ≤ 1/128)
    (room : 32 * (a * τ₂ / θ') + 2*k + 6 ≤ ν / θ')
    {Watch Core : (Index starts → Pick V n₀) → Prop}
    (watch : Counts U.law (1/128) Watch) (cores : Counts U.law (1/128) Core) :
    ∃ x, (∀ i, 0 < U.law.atom i (x i)) ∧ D.SafeTransfers h x ∧
      (Watch x ∧ Core x) ∧ (Light S x f ν ∧ D.Guard h x) := by
  have dp : 0 < d := lt_of_lt_of_le (by decide : 0 < 5) h.big
  have light := light_tests S f pos nn U dp tp cap mass rows tiny fee room
  have protect := D.guard_tests h U ht half rd tp cap inc guard
  have un : 0 ≤ τ₂ / d := div_nonneg tp (Nat.cast_nonneg _)
  have cost := U.conflict_cost S (D.nearEnd h) hn un vn jn clean off cap visits jumps
    (D.nearEnd_degree h)
  refine Flow.choose (watch.add cores) (light.add protect) (conflict S (D.nearEnd h))
    (conflict_symm _ _ (D.nearEnd_sym h)) cost ?_
  have last : (Fintype.card C + d : ℝ) * (τ₂ / d) ≤ 2 * τ₂ := by
    refine (mul_le_mul_of_nonneg_right
      (show (Fintype.card C + d : ℝ) ≤ 2 * d by
        linarith only [Nat.cast_le (α := ℝ) |>.mpr rd]) un).trans_eq ?_
    field_simp
  linarith only [small,low,last]

end
end TotalColoring.Oriented.System
