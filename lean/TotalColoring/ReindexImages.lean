import TotalColoring.FlowPaint
import TotalColoring.HostFamily

/-! Reindex the original edges deleted from the host. A deleted edge
belongs to the piece indexed by its core even when either orientation
of the ordered sides represents it. -/

namespace TotalColoring.Host.PairFamily

open Finset
open scoped Classical
noncomputable section

variable {V I J : Type} [Fintype V] [Fintype I] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {L μ : ℝ} {C : I → Finset V × Finset V} {U : I → Finset V}
    (f : PairFamily G d L C U) (piece : I → Piece G)
    (vertex : ∀ i v, (∃ x, (piece i).inclusion x = v) ↔ v ∈ (C i).1 ∪ (C i).2)
    (edge : ∀ i (e : G.edgeSet) u v, e.val = s(u,v) →
      ((∃ x, (piece i).inclusion.toLineGraphEmbedding x = e) ↔
       (u ∈ (C i).1 ∧ v ∈ (C i).2) ∨ (u ∈ (C i).2 ∧ v ∈ (C i).1)))
    {X : Finset V} {A : Finset (Finset V)} (B : f.family.Painted G d X A μ)
    (z : J → I)

omit [Fintype V] [Fintype I] in
include vertex f in
theorem piece_disjoint (inj : Function.Injective z) (i j : J) (x y)
    (eq : (piece (z i)).inclusion x = (piece (z j)).inclusion y) : i = j := by
  have cover (k : I) (t) : (piece k).inclusion t ∈ U k := by
    rw [← f.union k]
    exact (vertex k _).mp ⟨t,rfl⟩
  apply inj
  exact by_contra fun ne => disjoint_left.mp (f.disjoint (z i) (z j) ne)
    (cover (z i) x) (eq.symm ▸ cover (z j) y)

omit [Fintype I] in
include vertex in
theorem piece_remaining (onto : Function.Surjective z)
    (ext : ∀ x, f.family.exterior x ↔ x ∈ X) (v) :
    B.paint.vertex v = none ↔ ∃ i x, (piece (z i)).inclusion x = v := by
  rw [B.remaining,← ext,f.exterior,not_forall]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,rfl⟩ := onto i
    exact ⟨j,(vertex (z j) v).mpr ((f.union _).symm ▸ not_not.mp hi)⟩
  rintro ⟨j,x,eq⟩
  refine ⟨z j,not_not.mpr ?_⟩
  rw [← f.union]
  exact (vertex _ v).mp ⟨x,eq⟩

omit [Fintype I] in
include edge in
theorem piece_blank (onto : Function.Surjective z) (e : G.edgeSet) :
    B.paint.edge e = none ↔ ∃ i x, (piece (z i)).inclusion.toLineGraphEmbedding x = e := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.inductionOn with
  | _ u v =>
    let e : G.edgeSet := ⟨s(u,v),he⟩
    rw [B.blank e u v rfl]
    have adj : G.Adj u v := he
    change ¬(G.Adj u v ∧ ∀ i : Index C, u ∈ i.2.val.1 → v ∉ i.2.val.2) ↔ _
    rw [and_iff_right adj,not_forall]
    constructor
    · rintro ⟨⟨i,p,hp⟩,no⟩
      obtain ⟨j,rfl⟩ := onto i
      refine ⟨j,(edge _ e u v rfl).mpr ?_⟩
      change ¬(u ∈ p.1 → v ∉ p.2) at no
      have yes : u ∈ p.1 ∧ v ∈ p.2 := by tauto
      rcases hp with rfl|rfl
      · exact .inl yes
      exact .inr yes
    rintro ⟨i,x,eq⟩
    rcases (edge (z i) e u v rfl).mp ⟨x,eq⟩ with a|a
    · exact ⟨⟨z i,C (z i),.inl rfl⟩,fun h => h a.1 a.2⟩
    exact ⟨⟨z i,(C (z i)).swap,.inr rfl⟩,fun h => h a.1 a.2⟩

end
end TotalColoring.Host.PairFamily
