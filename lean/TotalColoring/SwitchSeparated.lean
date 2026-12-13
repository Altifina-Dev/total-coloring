import TotalColoring.SwitchMisses

/-! The free vertices of the new family give partial vertex colors.
A real vertex receives at most one color. Within each color the
colored sites are independent in the constraint graph. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} {D : System C S n (τ₁ / d) τ} (h : D.Link G X A j w θ B)
    (T : (D.menu h).Parameters R) {H : Transfers V C}
    {L : SimpleGraph V} {M : Classes L C}

structure Separated (M : Classes L C) : Prop where
  unique : ∀ x ∈ S, ∀ c e, M.free c x → M.free e x → c = e
  apart : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ c, M.free c x → M.free c y →
    Sum.inl y ∉ (D.processData h T).graph.closed (Sum.inl x)

structure Protected (H : Transfers V C) (M : Classes L C) : Prop extends Separated h T M where
  all : ∀ x ∈ S, ∀ c, M.free c x → ∀ e, x ∈ H.ends e
  near : ∀ x ∈ S, ∀ y ∈ S, ∀ c, M.free c x →
    Sum.inl y ∈ (D.processData h T).graph.closed (Sum.inl x) → y ∈ H.ends c

theorem separated_switch (K : Trial V C n → Prop) (z : Run (Trial V C n) R)
    (F : D.Pack H K) (U : D.Realization H M) (pre : Protected h T H M)
    (sel : ∀ p, K p → (D.processData h T).schedule.selected R z p)
    (pos : ∀ p, K p → 0 < (D.processData h T).weight p) :
    Separated h T (F.switched U) := by
  constructor
  · intro x hx c e b a
    rcases (F.misses U hx).mp b with old | ⟨p, hp, rfl, he⟩ <;>
      rcases (F.misses U hx).mp a with prev | ⟨q, hq, rfl, hf⟩
    · exact pre.unique x hx c e old prev
    · exact (F.permitted hq hf (pre.all x hx c old q.1)).elim
    · exact (F.permitted hp he (pre.all x hx e prev p.1)).elim
    · exact congrArg Prod.fst (D.realEnd_unique h T K z sel hp hq he hf)
  · intro x hx y hy ne c b a adj
    rcases (F.misses U hx).mp b with old | ⟨p, hp, hc, he⟩ <;>
      rcases (F.misses U hy).mp a with prev | ⟨q, hq, hd, hf⟩
    · exact pre.apart x hx y hy ne c old prev adj
    · subst c
      exact F.permitted hq hf (pre.near x hx y hy _ old adj)
    · subst c
      have sym := (D.menu h).closed_symm adj
      exact F.permitted hp he (pre.near y hy x hx _ prev sym)
    · exact D.realEnd_apart h T K z sel hp hq (pos p hp) (hc.trans hd.symm) he hf ne adj

end
end TotalColoring.Oriented.System
