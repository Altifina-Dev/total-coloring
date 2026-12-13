import TotalColoring.Ordinary
import TotalColoring.Extracted

/-! Composition from the color classes before processing large ordinary
cores. We can put these last by requiring the bipartite choices to
respect the vertices colored at earlier stages. -/

namespace TotalColoring

open Conformability SimpleGraph Extraction LargeCore

/-- All pieces are disjoint. The index types distinguish the first
ordinary family, the bipartite and other already treated pieces, and
the large ordinary pieces that will receive their vertex colors last. -/
structure BeforeOrdinary {V : Type} (G : SimpleGraph V) (d : ℕ)
    (a : CoreAllowances) (w L : ℝ) (J : ℕ) (A : Finset (Finset V)) where
  paint : Paint G d
  I : Type
  O : Type
  finite : Fintype O
  piece : (↥A ⊕ I ⊕ O) → Piece G
  disjoint : ∀ i j x y, (piece i).inclusion x = (piece j).inclusion y → i = j
  blank : ∀ e, paint.edge e = none ↔ ∃ i x, (piece i).inclusion.toLineGraphEmbedding x = e
  remaining : ∀ v, paint.vertex v = none ↔ ∃ i x, (piece (.inr (.inr i))).inclusion x = v
  ordinary : ∀ i : O, (piece (.inr (.inr i))).Ordinary paint a L J
  first : ∀ (Q : PartialTotalColoring G (Fin (d + 2))), Q.edge = paint.edge →
    (∀ v c, paint.vertex v = some c → Q.vertex v = c) →
    ∀ {u : V → Fin (d + 2)} (ok : ∀ x, Q.Free x (u x)) (S : A),
      ((piece (.inl S)).assign ok).FirstInput S.val w
  paired : ∀ (Q : PartialTotalColoring G (Fin (d + 2))), Q.edge = paint.edge →
    (∀ v c, paint.vertex v = some c → Q.vertex v = c) →
    ∀ {u : V → Fin (d + 2)} (ok : ∀ x, Q.Free x (u x)) (i : I),
      ((piece (.inr (.inl i))).assign ok).BipartiteInput a L J

theorem BeforeOrdinary.complete {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {a : CoreAllowances} {w L : ℝ} {J : ℕ} {A : Finset (Finset V)}
    (B : BeforeOrdinary G d a w L J A) (reg : G.IsRegularOfDegree d)
    (big : 100 ≤ L + 2) (large : uniformThreshold (L + 2) J ≤ d) :
    Nonempty (VertexStage G d a w L J A) := by
  let _ := B.finite
  let C := fun i : B.O => B.piece (.inr (.inr i))
  have disjoint (i j : B.O) (x : Fin (C i).n) (y : Fin (C j).n)
      (eq : (C i).inclusion x = (C j).inclusion y) : i = j :=
    Sum.inr.inj (Sum.inr.inj (B.disjoint (.inr (.inr i)) (.inr (.inr j)) _ _ eq))
  have blank (i : B.O) (e : (C i).H.edgeSet) :
      B.paint.edge ((C i).inclusion.toLineGraphEmbedding e) = none :=
    (B.blank _).mpr ⟨.inr (.inr i), e, rfl⟩
  obtain ⟨Q, eq, old, largeInputs⟩ := Paint.large_ordinary reg big large B.paint C
    B.ordinary blank disjoint B.remaining
  refine ⟨⟨Q, B.I ⊕ B.O, B.piece, B.disjoint, ?_, B.first Q eq old, ?_⟩⟩
  · rw [eq]
    exact B.blank
  · intro u ok i
    cases i with
    | inl j => exact Or.inr (B.paired Q eq old ok j)
    | inr j => exact Or.inl (largeInputs ok j)

/-- The outstanding part of the proof. Starting with the two extracted
families, build the host and the colors up through the bipartite choices.
The thresholds may depend on the constants of extraction. -/
def HostColoring : Prop :=
  ∃ (a : CoreAllowances) (w L ε : ℝ) (α : ℕ → ℝ),
    0 < w ∧ 160 * w ≤ a.μ ∧ 100 ≤ L + 2 ∧ 0 < ε ∧ 8 * ε ≤ a.μ ∧
    (∀ j, 3 ≤ j → 0 < α j) ∧
    ∀ (K J : ℕ) (σ : ℕ → ℝ) (r : ℝ), Scales L ε α σ K J r →
      ∃ D : ℕ, ∀ (d : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        D ≤ d → 2 * d + 1 < Fintype.card V → G.Connected → G.IsRegularOfDegree d →
        ∀ A P parts, Extracted G d a.μ w L r ε σ α K J A P parts →
          Nonempty (BeforeOrdinary G d a w L J A)

theorem packing_of_host (h : HostColoring) : ColoringAfterPacking := by
  obtain ⟨a, w, L, ε, α, hw, scale, big, ep, small, pos, build⟩ := h
  refine ⟨a, w, L, ε, α, hw, scale, by linarith only [big], ep, pos, ?_⟩
  intro K J σ r s
  obtain ⟨D, make⟩ := build K J σ r s
  refine ⟨max (max D 1) (uniformThreshold (L + 2) J), ?_⟩
  intro d V _ G _ large sparse conn reg A P pack
  obtain ⟨first, last⟩ := max_le_iff.mp large
  obtain ⟨threshold, hd⟩ := max_le_iff.mp first
  obtain ⟨parts, data⟩ := Extraction.extract reg hd s small (by linarith only [a.small]) pack
  obtain ⟨B⟩ := make d V G threshold sparse conn reg A P parts data
  exact B.complete reg big last

theorem bound_of_host (h : HostColoring) : LargeDegreeBound :=
  bound_of_packing (packing_of_host h)

end TotalColoring
