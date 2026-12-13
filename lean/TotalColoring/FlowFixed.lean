import TotalColoring.FlowFree
import TotalColoring.FlowJoint
import TotalColoring.FlowAvoidTrace

/-! Mark all chosen vertices, jumps and endpoint exclusions.
Marking even the shortcut jumps is allowed by the visit estimates. -/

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

def fixed (x : Index starts → Pick V n₀) : Transfers V C where
  ends := D.protectEnds h (Flow.ends S x)
  used := Flow.used x
  inserted := univ.biUnion fun i => Pick.jumps i.2.val (x i)

theorem fixed_at (x : Index starts → Pick V n₀) (u v) :
    (D.fixed h x).insertedAt u v ↔ ∃ i, moves x i u v := by
  constructor
  · rintro ⟨e,he,eq⟩
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp he
    exact ⟨i,e,hit,eq⟩
  rintro ⟨i,e,hit,eq⟩
  exact ⟨e,mem_biUnion.mpr ⟨i,mem_univ _,hit⟩,eq⟩

variable {D h} {x : Index starts → Pick V n₀}
    {L F : SimpleGraph V} {M : Classes F C} (H : Batch L S M x)
    (safe : D.SafeTransfers h x) {R : ℕ} (T : (D.menu h).Parameters R)

include safe H

theorem SafeTransfers.separated : Separated h T H.switched := by
  constructor
  · intro v hv c e mc me
    obtain ⟨i,hi,eq,_⟩ := ends_cover S x c v ((H.free hv c).mp mc)
    obtain ⟨j,hj,ej,_⟩ := ends_cover S x e v ((H.free hv e).mp me)
    by_cases ne : i = j
    · subst j
      exact hi.symm.trans hj
    exact (safe i j ne (.inr (.inr (.inl
      ⟨eq.symm ▸ hv,ej.symm ▸ hv,eq.trans ej.symm⟩)))).elim
  intro v hv u hu ne c mv mu close
  obtain ⟨i,hi,eq,_⟩ := ends_cover S x c v ((H.free hv c).mp mv)
  obtain ⟨j,hj,ej,_⟩ := ends_cover S x c u ((H.free hu c).mp mu)
  have diff : i ≠ j := by
    intro same
    subst j
    exact ne (eq.symm.trans ej)
  refine safe i j diff (.inr (.inr (.inr ⟨hi.trans hj.symm,eq.symm ▸ hv,ej.symm ▸ hu,?_⟩)))
  rw [eq,ej]
  exact ⟨hv,mem_filter.mpr ⟨hu,ne.symm,close⟩⟩

theorem SafeTransfers.protected : Protected h T (D.fixed h x) H.switched :=
  D.protect_pre h T _ (Flow.ends S x) rfl (safe.separated H T)
    (fun _ hv c => (H.free hv c).mp)

end
end TotalColoring.Oriented.System
