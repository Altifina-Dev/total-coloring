import TotalColoring.FlowFinish
import TotalColoring.PhysicalResult

/-! Express every boundary estimate in the original vertex and
color names. No numbering of the retained graphs has to be chosen
before the exterior is colored. -/

namespace TotalColoring.Host.Parts

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V I C : Type} [Fintype V] [Fintype I] [Fintype C] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℝ} {d : ℕ}

structure Painted (d : ℕ) (X : Finset V) (A : Finset (Finset V)) (μ : ℝ) where
  paint : Paint G d
  blank : ∀ (e : G.edgeSet) x y, e.val = s(x,y) → (paint.edge e = none ↔ ¬(P.keep G).Adj x y)
  remaining : ∀ x, paint.vertex x = none ↔ x ∉ X
  old : ∀ U ∈ A, ∀ c, ((U.filter fun v => paint.adjacentColor v c).card : ℝ) ≤
    (1 - μ/2)*d
  ordinary : ∀ (Z : Piece G) (S : Finset (Fin Z.n)) i, S.map Z.inclusion.toEmbedding = P.part i →
    P.opposite i = i → ∀ c, (Z.boundaryCount paint S c : ℝ) ≤
      (P.load G i : ℝ) / d + (d:ℝ)^((19:ℝ)/20)
  all : ∀ (Z : Piece G) (S : Finset (Fin Z.n)) i, S.map Z.inclusion.toEmbedding = P.part i →
    ∀ c, (Z.boundaryCount paint S c : ℝ) ≤
      2*((P.load G i : ℝ) / d) + (d:ℝ)^((19:ℝ)/20)
  signed : ∀ (Z : Piece G) (S T : Finset (Fin Z.n)) i,
    S.map Z.inclusion.toEmbedding = P.part i →
    T.map Z.inclusion.toEmbedding = P.part (P.opposite i) →
    P.opposite i ≠ i →
    ((∑ c, (Z.discrepancy paint S T c).natAbs : ℕ) : ℝ) ≤
      11 / 10 * d + 1 / 100 * (max S.card T.card : ℕ) ∧
    ((max S.card T.card : ℕ) ≤ 2*d → ∀ c, (Z.discrepancy paint S T c).natAbs ≤ pairCap)

variable {P G} {X : Finset V} {A : Finset (Finset V)} {μ : ℝ}
    {M : Oriented.System.Classes (P.physical G L d) C}
    {f : ↥X → C} {e : C ≃ Fin (d+2)}

def FinalCounts.paint (h : P.FinalCounts G M)
    (Z : Rendering G (P.keep G) (.inl : V ↪ P.Vertex G L d) M X f e)
    (old : ∀ U ∈ A, ∀ c, ((U.filter fun v => Z.paint.adjacentColor v c).card : ℝ) ≤
      (1 - μ/2)*d) : P.Painted G d X A μ := by
  refine ⟨Z.paint,Z.blank,Z.remaining,old,?_,?_,?_⟩
  · intro W S i eq fixed c
    obtain ⟨x,rfl⟩ := e.surjective c
    rw [Z.count,eq]
    exact h.ordinary i fixed x
  · intro W S i eq c
    obtain ⟨x,rfl⟩ := e.surjective c
    rw [Z.count,eq]
    exact h.all i x
  intro W S T i eq eq' hi
  let φ := M.discrepancy (P.originalPart G L d i) (P.originalPart G L d (P.opposite i))
  have dif (c : C) : ((W.discrepancy Z.paint S T (e c)).natAbs : ℝ) = |φ c| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Z.discrepancy, eq, eq']
    rfl
  have wid : ((max S.card T.card : ℕ) : ℝ) = P.width i := by
    rw [width,← eq,← eq',card_map,card_map,Nat.cast_max]
  obtain ⟨total,single⟩ := h.signed i hi
  constructor
  · rw [wid,Nat.cast_sum,← Equiv.sum_comp e]
    exact (sum_congr rfl fun c _ => dif c).trans_le total
  intro small c
  obtain ⟨x,rfl⟩ := e.surjective c
  have low : P.width i ≤ 2*d := by rw [← wid]; exact_mod_cast small
  exact Nat.cast_le (α := ℝ) |>.mp ((dif x).trans_le (single low x))

end
end TotalColoring.Host.Parts
