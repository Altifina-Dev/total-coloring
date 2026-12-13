import TotalColoring.FlowProtectAverage
import TotalColoring.RouteTransfer

/-! Pass the endpoint test to oriented paths. Paths with a
private leaf can be excluded only at their real end. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)

def Transfers.badEnd (H : Transfers V C) (p : Trial V C n) :=
  p.2.1 ∈ H.ends p.1 ∨ p.2.2.1 ∈ H.ends p.1

theorem protect_row_loss (H : Transfers V C) (incl : ∀ c, H.ends c ⊆ S)
    (x : V) (hx : x ∈ S) (c : C) :
    ∑ p ∈ ((D.menu h).graph.row (.inl x) c).filter H.badEnd, full S D.weights p ≤
      (if x ∈ H.ends c then (1:ℝ) else 0) + ∑ y ∈ H.ends c, mass D.weights c x y := by
  let M := D.menu h
  let R := M.graph.row (.inl x) c
  have nn (p : Trial V C n) : 0 ≤ full S D.weights p := M.nonneg p
  by_cases hit : x ∈ H.ends c
  · rw [ite_eq_left hit]
    refine le_trans ?_ (le_add_of_nonneg_right
      (sum_nonneg fun y _ => D.protect_mass_nn c x y))
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => nn p).trans
      (M.upper (.inl x) c)
  rw [ite_eq_right hit, zero_add]
  let pieces (y : V) := R.filter fun p => M.other (.inl x) p = .inl y
  have sub (p) (hp : p ∈ R.filter H.badEnd) : ∃ y ∈ H.ends c, p ∈ pieces y := by
    obtain ⟨row, bad⟩ := mem_filter.mp hp
    have color : p.1 = c := (mem_filter.mp (mem_inter.mp row).2).2
    have charge (y : V) (hy : y ∈ H.ends c) (endpt : Sum.inl y ∈ M.graph.ends p) :
        ∃ v ∈ H.ends c, p ∈ pieces v := by
      rw [M.endpoints row, mem_insert, mem_singleton] at endpt
      have ne : Sum.inl y ≠ (Sum.inl x : Site V C n) := by
        intro eq
        exact hit (Sum.inl.inj eq ▸ hy)
      exact ⟨y, hy, mem_filter.mpr ⟨row, (endpt.resolve_left ne).symm⟩⟩
    unfold Transfers.badEnd at bad
    rw [color] at bad
    rcases bad with a | b
    · exact charge p.2.1 a (mem_insert_self _ _)
    · apply charge p.2.2.1 b
      change Sum.inl p.2.2.1 ∈ ({first p, last S p} : Finset (Site V C n))
      simp [last, incl c b]
  refine (protect_cover (R.filter H.badEnd) (H.ends c) pieces (full S D.weights) nn sub).trans ?_
  apply sum_le_sum
  intro y hy
  exact (real_entry S M.graph.closed D.weights D.symmetric x hx y (incl c hy) c).le

theorem protect_endpoint (H : Transfers V C) (U : C → Finset V) (incl : ∀ c, U c ⊆ S)
    (eq : H.ends = D.protectEnds h U) (x : V) (hx : x ∈ S) (outside : ∀ c, x ∉ U c)
    {t : ℝ} (test : ∑ c, ∑ y ∈ U c, D.protectCoef h x c y ≤ t) :
    ∑ p ∈ ((D.menu h).graph.incident (.inl x)).filter H.badEnd, full S D.weights p ≤
      (Fintype.card C : ℝ) * t := by
  let M := D.menu h
  let rows (c : C) := (M.graph.row (.inl x) c).filter H.badEnd
  have sub (p) (hp : p ∈ (M.graph.incident (.inl x)).filter H.badEnd) :
      ∃ c ∈ univ, p ∈ rows c := by
    obtain ⟨hit, bad⟩ := mem_filter.mp hp
    obtain ⟨c, hc, row⟩ := (M.graph.incident_rows (.inl x) p).mp hit
    exact ⟨c, hc, mem_filter.mpr ⟨row, bad⟩⟩
  have valid : ∀ c, H.ends c ⊆ S := by rw [eq]; exact D.protectEnds_sub h U incl
  refine (protect_cover _ univ rows (full S D.weights) M.nonneg sub).trans ?_
  refine le_trans ?_ (D.protect_avg h U x outside test)
  apply sum_le_sum
  intro c _
  have bound := D.protect_row_loss h H valid x hx c
  rw [eq] at bound
  exact bound

end
end TotalColoring.Oriented.System
