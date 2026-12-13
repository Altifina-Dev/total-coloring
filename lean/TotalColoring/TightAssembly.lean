import TotalColoring.Prepared
import TotalColoring.SlotsPairLayout
import TotalColoring.SlotsFirstLayout
import TotalColoring.SlotsMove

/-! Composition from the boundary edge colors and the colors of the
exterior vertices. No vertex colors are required on any retained piece. -/

namespace TotalColoring

open Conformability SimpleGraph Finset Extraction Tight
open scoped Classical

structure BeforeTight {V : Type} (G : SimpleGraph V) (d : ℕ)
    (a : CoreAllowances) (w L : ℝ) (J : ℕ) (A : Finset (Finset V)) where
  paint : Paint G d
  I : Type
  O : Type
  tightFinite : Fintype I
  largeFinite : Fintype O
  piece : (↥A ⊕ I ⊕ O) → Piece G
  disjoint : ∀ i j x y, (piece i).inclusion x = (piece j).inclusion y → i = j
  blank : ∀ e, paint.edge e = none ↔ ∃ i x, (piece i).inclusion.toLineGraphEmbedding x = e
  remaining : ∀ v, paint.vertex v = none ↔ ∃ i x, (piece i).inclusion x = v
  large : ∀ i : O, (piece (.inr (.inr i))).Large paint a L J
  p : ℕ
  u : ℝ
  scale : PlacementScale d (p + 6) a.μ u w
  first : ∀ S : A, (piece (.inl S)).First paint S.val w
  old : ∀ (S : A) c, ((S.val.filter fun v => paint.adjacentColor v c).card : ℝ) ≤
    (1 - u / 2) * d
  pair : ∀ i : I, (piece (.inr (.inl i))).TightPair paint a w p
  contact : ∀ i : I, (pair i).Contacts u

namespace BeforeTight

variable {V : Type} {G : SimpleGraph V} {d J : ℕ} {a : CoreAllowances} {w L : ℝ}
    {A : Finset (Finset V)} (B : BeforeTight G d a w L J A)

def index : (↥A ⊕ B.I) → (↥A ⊕ B.I ⊕ B.O)
  | .inl S => .inl S
  | .inr i => .inr (.inl i)

theorem index_inj : Function.Injective B.index := by
  rintro (i | i) (j | j) eq <;> simp_all [index]

def test : (↥A ⊕ B.I) → PartialTotalColoring G (Fin (d + 2)) → Prop
  | .inl S, Q => ∀ {g : V → Fin (d + 2)} (ok : ∀ x, Q.Free x (g x)),
    ((B.piece (.inl S)).assign ok).FirstInput S.val w
  | .inr i, Q => ∀ {g : V → Fin (d + 2)} (ok : ∀ x, Q.Free x (g x)),
    ((B.piece (.inr (.inl i))).assign ok).BipartiteInput a L J

include B in
theorem finish [Fintype V] [DecidableRel G.Adj] (reg : G.IsRegularOfDegree d)
    (hd : 100 ≤ d) (scale : 160 * w ≤ a.μ) (first : FirstFamily G d w a.μ A) :
    Nonempty (BeforeLarge G d a w L J A) := by
  let _ := B.tightFinite
  let C := fun i => B.piece (B.index i)
  have sep (i j) (x : Fin (C i).n) (y : Fin (C j).n)
      (eq : (C i).inclusion x = (C j).inclusion y) : i = j :=
    B.index_inj (B.disjoint (B.index i) (B.index j) x y eq)
  have empty (i x) : B.paint.vertex ((C i).inclusion x) = none :=
    (B.remaining _).mpr ⟨B.index i, x, rfl⟩
  have blank (i e) : B.paint.edge ((C i).inclusion.toLineGraphEmbedding e) = none :=
    (B.blank _).mpr ⟨B.index i, e, rfl⟩
  have closed (i x) (e : G.edgeSet) (inc : (C i).inclusion x ∈ e.val) (free : B.paint.edge e = none) :
      ∃ f, (C i).inclusion.toLineGraphEmbedding f = e := by
    obtain ⟨j, f, rfl⟩ := (B.blank e).mp free
    obtain ⟨y, _, same⟩ : ∃ y ∈ f.val, (B.piece j).inclusion y = (C i).inclusion x :=
      Sym2.mem_map.mp inc
    obtain rfl := B.disjoint j (B.index i) y x same
    exact ⟨f, rfl⟩
  have localPlans (i) : Nonempty ((C i).Layout B.paint a.μ B.u w (B.p + 6) (B.test i)) := by
    cases i with
    | inl S =>
      exact (B.first S).layout (first.core S.val S.property) scale B.scale reg hd
        (blank (.inl S)) (empty (.inl S)) (B.old S)
    | inr j =>
      exact (B.pair j).layout (L := L) (J := J) (B.contact j) B.scale reg hd
        (blank (.inr j)) (empty (.inr j))
  obtain ⟨paint, eq, left, _, inputs⟩ := Piece.Layout.realize C B.test
    (fun i => Classical.choice (localPlans i)) B.scale sep empty closed
  refine ⟨⟨paint, B.I, B.O, B.largeFinite, B.piece, B.disjoint, ?_, ?_,
    fun i => (B.large i).move eq, ?_, ?_⟩⟩
  · rw [eq]
    exact B.blank
  · intro v
    rw [left, B.remaining]
    constructor
    · rintro ⟨⟨S | i | j, x, hx⟩, outside⟩
      · exact (outside ⟨.inl S, x, hx⟩).elim
      · exact (outside ⟨.inr i, x, hx⟩).elim
      · exact ⟨j, x, hx⟩
    · rintro ⟨j, x, rfl⟩
      refine ⟨⟨.inr (.inr j), x, rfl⟩, ?_⟩
      rintro ⟨i, y, hy⟩
      have clash := B.disjoint (B.index i) (.inr (.inr j)) y x hy
      cases i <;> simp [index] at clash
  · intro Q same old g ok S
    exact inputs Q same old (.inl S) ok
  · intro Q same old g ok i
    exact inputs Q same old (.inr i) ok

end BeforeTight

/-- The outstanding construction through the late colors. It includes
the estimates on exposed vertices, discrepancies and retained graphs. -/
def ExteriorColoring : Prop :=
  ∃ (a : CoreAllowances) (w L ε : ℝ) (α : ℕ → ℝ),
    0 < w ∧ 160 * w ≤ a.μ ∧ 100 ≤ L + 2 ∧ 0 < ε ∧ 8 * ε ≤ a.μ ∧
    a.μ ≤ 1 / 10000 ∧ 2 * ε ≤ 100 * w ∧ (∀ j, 3 ≤ j → 0 < α j) ∧
    ∀ (K J : ℕ) (σ : ℕ → ℝ) (r : ℝ), Scales L ε α σ K J r →
      ∃ D : ℕ, ∀ (d : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        D ≤ d → 2 * d + 1 < Fintype.card V → G.Connected → G.IsRegularOfDegree d →
        ∀ A P parts, Prepared G d a.μ w L r ε σ α K J A P parts →
          Nonempty (BeforeTight G d a w L J A)

theorem bound_of_exterior (h : ExteriorColoring) : LargeDegreeBound := by
  obtain ⟨a, w, L, ε, α, hw, scale, big, ep, small, cap, fine, pos, build⟩ := h
  refine bound_of_prepared ⟨a, w, L, ε, α, hw, scale, big, ep, small, cap, fine, pos, ?_⟩
  intro K J σ r s
  obtain ⟨D, make⟩ := build K J σ r s
  refine ⟨max D 100, ?_⟩
  intro d V _ G _ hd sparse conn reg A P parts prep
  obtain ⟨threshold, high⟩ := max_le_iff.mp hd
  obtain ⟨data⟩ := make d V G threshold sparse conn reg A P parts prep
  exact data.finish reg high scale prep.data.pack.first

end TotalColoring
