import TotalColoring.SlotsMixed
import TotalColoring.Extracted

/-! The boundary construction can end as soon as the exterior and
tight vertices have colors. Large ordinary and bipartite pieces can be
handled in a single sequence, even with edges between those pieces. -/

namespace TotalColoring

open Conformability SimpleGraph Extraction LargeCore


structure BeforeLarge {V : Type} (G : SimpleGraph V) (d : ℕ)
    (a : CoreAllowances) (w L : ℝ) (J : ℕ) (A : Finset (Finset V)) where
  paint : Paint G d
  I : Type
  O : Type
  finite : Fintype O
  piece : (↥A ⊕ I ⊕ O) → Piece G
  disjoint : ∀ i j x y, (piece i).inclusion x = (piece j).inclusion y → i = j
  blank : ∀ e, paint.edge e = none ↔ ∃ i x, (piece i).inclusion.toLineGraphEmbedding x = e
  remaining : ∀ v, paint.vertex v = none ↔ ∃ i x, (piece (.inr (.inr i))).inclusion x = v
  large : ∀ i : O, (piece (.inr (.inr i))).Large paint a L J
  first : ∀ (Q : PartialTotalColoring G (Fin (d + 2))), Q.edge = paint.edge →
    (∀ v c, paint.vertex v = some c → Q.vertex v = c) →
    ∀ {u : V → Fin (d + 2)} (ok : ∀ x, Q.Free x (u x)) (S : A),
      ((piece (.inl S)).assign ok).FirstInput S.val w
  tight : ∀ (Q : PartialTotalColoring G (Fin (d + 2))), Q.edge = paint.edge →
    (∀ v c, paint.vertex v = some c → Q.vertex v = c) →
    ∀ {u : V → Fin (d + 2)} (ok : ∀ x, Q.Free x (u x)) (i : I),
      ((piece (.inr (.inl i))).assign ok).BipartiteInput a L J

theorem BeforeLarge.complete {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {a : CoreAllowances} {w L : ℝ} {J : ℕ} {A : Finset (Finset V)}
    (B : BeforeLarge G d a w L J A) (reg : G.IsRegularOfDegree d)
    (big : 100 ≤ L + 2) (large : uniformThreshold (L + 2) J ≤ d) (enough : a.Enough L J d) :
    Nonempty (VertexStage G d a w L J A) := by
  let _ := B.finite
  let C := fun i : B.O => B.piece (.inr (.inr i))
  have disjoint (i j : B.O) (x : Fin (C i).n) (y : Fin (C j).n)
      (eq : (C i).inclusion x = (C j).inclusion y) : i = j :=
    Sum.inr.inj (Sum.inr.inj (B.disjoint (.inr (.inr i)) (.inr (.inr j)) _ _ eq))
  have blank (i : B.O) (e : (C i).H.edgeSet) :
      B.paint.edge ((C i).inclusion.toLineGraphEmbedding e) = none :=
    (B.blank _).mpr ⟨.inr (.inr i), e, rfl⟩
  have closed (i : B.O) (x : Fin (C i).n) (e : G.edgeSet)
      (inc : (C i).inclusion x ∈ e.val) (free : B.paint.edge e = none) :
      ∃ f, (C i).inclusion.toLineGraphEmbedding f = e := by
    obtain ⟨j, f, rfl⟩ := (B.blank e).mp free
    obtain ⟨y, _, same⟩ : ∃ y ∈ f.val, (B.piece j).inclusion y = (C i).inclusion x :=
      Sym2.mem_map.mp inc
    obtain rfl := B.disjoint j (.inr (.inr i)) y x same
    exact ⟨f, rfl⟩
  obtain ⟨Q, eq, old, largeInputs⟩ := B.paint.large_mixed C B.large reg big large enough
    blank closed disjoint B.remaining
  refine ⟨⟨Q, B.I ⊕ B.O, B.piece, B.disjoint, ?_, B.first Q eq old, ?_⟩⟩
  · rw [eq]
    exact B.blank
  · intro u ok i
    cases i with
    | inl j => exact Or.inr (B.tight Q eq old ok j)
    | inr j => exact largeInputs ok j

/-- Outstanding uniform construction through the tight pieces. -/
def TightColoring : Prop :=
  ∃ (a : CoreAllowances) (w L ε : ℝ) (α : ℕ → ℝ),
    0 < w ∧ 160 * w ≤ a.μ ∧ 100 ≤ L + 2 ∧ 0 < ε ∧ 8 * ε ≤ a.μ ∧
    (∀ j, 3 ≤ j → 0 < α j) ∧
    ∀ (K J : ℕ) (σ : ℕ → ℝ) (r : ℝ), Scales L ε α σ K J r →
      ∃ D : ℕ, ∀ (d : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        D ≤ d → 2 * d + 1 < Fintype.card V → G.Connected → G.IsRegularOfDegree d →
        ∀ A P parts, Extracted G d a.μ w L r ε σ α K J A P parts →
          Nonempty (BeforeLarge G d a w L J A)

theorem packing_of_tight (h : TightColoring) : ColoringAfterPacking := by
  obtain ⟨a, w, L, ε, α, hw, scale, big, ep, small, pos, build⟩ := h
  refine ⟨a, w, L, ε, α, hw, scale, by linarith only [big], ep, pos, ?_⟩
  intro K J σ r s
  obtain ⟨D, make⟩ := build K J σ r s
  obtain ⟨H, enough⟩ := a.exists_threshold L J
  refine ⟨max (max D 1) (max H (uniformThreshold (L + 2) J)), ?_⟩
  intro d V _ G _ large sparse conn reg A P pack
  obtain ⟨first, last⟩ := max_le_iff.mp large
  obtain ⟨threshold, hd⟩ := max_le_iff.mp first
  obtain ⟨parts, data⟩ := Extraction.extract reg hd s small (by linarith only [a.small]) pack
  obtain ⟨B⟩ := make d V G threshold sparse conn reg A P parts data
  exact B.complete reg big (max_le_iff.mp last).2 (enough d (max_le_iff.mp last).1)

theorem bound_of_tight (h : TightColoring) : LargeDegreeBound :=
  bound_of_packing (packing_of_tight h)

end TotalColoring
