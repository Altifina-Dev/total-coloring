import TotalColoring.FlowWaitingTests

/-! Every tentative color is an old free color on its vertex. The
switch retains all such colors, so all waiting vertices lie in the
restricted test. The other conclusions are independent of these tests. -/

namespace TotalColoring.Oriented.System

open Finset Selection Extraction
open scoped Classical
noncomputable section

variable {Z V C I J P : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C]
    {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)
    (T : (D.menu h).Parameters R) (F : D.Zones b) (H : Transfers V C)
    (Y : I → Finset (Site V C n)) (U : J → Finset (Trial V C n)) (k : J → ℕ)

variable {G₀ : SimpleGraph V} (old : Classes G₀ C) (mat : D.Realization H old)

theorem restore_waiting (ends : C → Finset V)
    (painted : ∀ x ∈ X, ∀ c, j x ∈ ends c → old.free c (j x))
    {weight : P → V → ℝ} {θ' ν : ℝ} {K : Trial V C n → Prop} (Z₀ : D.Pack H K)
    (after : D.AfterSwitch h T F H (waitingTests S ends Y) U k old weight θ' ν K
      (Z₀.switched mat)) :
    D.AfterSwitch h T F H Y U k old weight θ' ν K (Z₀.switched mat) := by
  refine ⟨after.separated, after.label, after.proper, after.light, ?_, after.stable,
    after.colors, after.part, after.discrepancy, after.total⟩
  intro i Y₀ sub eq
  have real (x) (hx : x ∈ Y₀) := h.incl x (sub hx)
  let Y' := Y₀.filter fun x => ∀ c, j x ∉ ends c
  have reduced : waitingTests S ends Y i = Y'.map (j.trans (embed V C (Route V n))) := by
    unfold Y'
    convert waitingTests_map S ends Y j i Y₀ real eq using 1
    congr 2
  have test := after.waiting i Y' (Subset.trans (filter_subset _ _) sub) reduced
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) test
  intro x hx
  obtain ⟨inside, free⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨inside, ?_⟩, free⟩
  intro c assigned
  have kept : (Z₀.switched mat).free c (j x) :=
    (Z₀.misses mat (real x inside)).mpr (.inl (painted x (sub inside) c assigned))
  have eq := (after.label _ (real x inside) c).mpr kept
  rw [free] at eq
  contradiction

end
end TotalColoring.Oriented.System
