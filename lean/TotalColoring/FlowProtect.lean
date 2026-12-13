import TotalColoring.FlowProtectMass
import TotalColoring.FlowProtectEndpoint
import TotalColoring.SwitchSeparated

/-! Section 8. Transfer endpoints protect the colors already
assigned. At a vertex still waiting for a color, add the endpoint
loss to the separate loss from visits and inserted edges. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)

def Transfers.badRoute (H : Transfers V C) (p : Trial V C n) :=
  ¬Disjoint (visits p) (H.used p.1) ∨ ∃ e ∈ H.inserted, ∃ i,
    StoppedWalk.sameEdge e.1 e.2 (p.2.2.2.2 i).1 (p.2.2.2.2 i).2

variable (T : (D.menu h).Parameters R) (H : Transfers V C) (U : C → Finset V)

theorem protect_pre (eq : H.ends = D.protectEnds h U)
    {L : SimpleGraph V} {M : Classes L C} (sep : Separated h T M)
    (ends : ∀ x ∈ S, ∀ c, M.free c x → x ∈ U c) : Protected h T H M := by
  have all (x) (hx : x ∈ S) (c) (free : M.free c x) (e : C) : x ∈ H.ends e := by
    rw [eq]
    exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_univ _, ends x hx c free⟩)
  refine ⟨sep, all, ?_⟩
  intro x hx y hy c free near
  by_cases same : y = x
  · exact same.symm ▸ all x hx c free c
  rw [eq]
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨x, ends x hx c free, mem_filter.mpr ⟨hy, same, near⟩⟩)

theorem protect_transfer (incl : ∀ c, U c ⊆ S) (eq : H.ends = D.protectEnds h U)
    (x : V) (hx : x ∈ S) (outside : ∀ c, x ∉ U c)
    {t b : ℝ} (test : ∑ c, ∑ y ∈ U c, D.protectCoef h x c y ≤ t)
    (other : ∑ p ∈ ((D.menu h).graph.incident (.inl x)).filter H.badRoute,
      full S D.weights p ≤ b) :
    ∑ p ∈ ((D.processData h T).graph.incident (.inl x)).filter (fun p => ¬H.safe p),
      (D.processData h T).weight p ≤ (Fintype.card C : ℝ) * t + b := by
  let A := (D.menu h).graph.incident (.inl x)
  have sub : A.filter (fun p => ¬H.safe p) ⊆ A.filter H.badEnd ∪ A.filter H.badRoute := by
    intro p hp
    obtain ⟨hit, unsafePath⟩ := mem_filter.mp hp
    by_cases bad : H.badEnd p
    · exact mem_union_left _ (mem_filter.mpr ⟨hit, bad⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨hit, ?_⟩)
    by_contra good
    have right := not_or.mp good
    exact unsafePath ⟨(not_or.mp bad).1, (not_or.mp bad).2, not_not.mp right.1,
      fun e he i ins => right.2 ⟨e, he, i, ins⟩⟩
  refine le_trans (sum_le_sum (fun p _ => ((D.menu h).weight_bound p).2)) ?_
  exact (protect_union _ _ _ (full S D.weights) (D.menu h).nonneg sub).trans
    (add_le_add (D.protect_endpoint h H U incl eq x hx outside test) other)

end
end TotalColoring.Oriented.System
