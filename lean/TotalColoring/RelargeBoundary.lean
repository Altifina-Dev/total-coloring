import TotalColoring.RelargeScale
import TotalColoring.FlowPaint

/-! A retained vertex has at most αd neighbors outside the opposite
side. Sum these deficits over the side and use the physical painting
bound. The margin also pays for the side imbalance of a paired core. -/

namespace TotalColoring

open Finset SimpleGraph Extraction Host
open scoped Classical

variable {V I : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Parts I V} {U : Finset V} {A : Finset (Finset V)} {μ : ℝ}
    {d j J : ℕ} {a : CoreAllowances} {L : ℝ} {α : ℕ → ℝ}

theorem RelargeScale.boundary (h : RelargeScale a L α) (bound : RelargeBound a J d)
    (reg : G.IsRegularOfDegree d) (painted : F.Painted G d U A μ)
    (lo : 3 ≤ j) (hi : j ≤ J) (C : Piece G) (X : Finset (Fin C.n)) (i : I)
    (side : X.map C.inclusion.toEmbedding = F.part i)
    (order : (X.card : ℝ) ≤ (L+2) * d)
    (degree : let _ := C.adj
              ∀ x, (1 - α j)*d ≤ (C.H.degree x : ℝ))
    (cross : ∀ x ∈ X, ∀ y, C.H.Adj x y → C.inclusion y ∈ F.part (F.opposite i)) :
    ∀ c, (C.boundaryCount painted.paint X c : ℝ) + α j * (L+2) * d ≤ a.η j * d := by
  let _ := C.adj
  have pos := h.positive j lo
  have dp := bound.pos
  have deficit (x : V) (hx : x ∈ F.part i) :
      (d:ℝ) - degreeTo G (F.part (F.opposite i)) x ≤ α j * d := by
    rw [← side] at hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
    have sub : (C.H.neighborFinset v).map C.inclusion.toEmbedding ⊆
        (F.part (F.opposite i)).filter (G.Adj (C.inclusion v)) := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hy
      have adj := (C.H.mem_neighborFinset v w).mp hw
      exact mem_filter.mpr ⟨cross v hv w adj, C.inclusion.toHom.map_adj adj⟩
    have cmp := card_le_card sub
    rw [card_map, card_neighborFinset_eq_degree] at cmp
    have near : (1 - α j)*d ≤ degreeTo G (F.part (F.opposite i)) (C.inclusion v) :=
      (degree v).trans (Nat.cast_le.mpr cmp)
    change (d:ℝ) - degreeTo G _ (C.inclusion v) ≤ _
    linarith only [near]
  have load : (F.load G i : ℝ) / d ≤ α j * (L+2) * d := by
    rw [div_le_iff₀ dp]
    calc
      _ = ∑ x ∈ F.part i, ((d:ℝ) - degreeTo G (F.part (F.opposite i)) x) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
        linarith only [F.load_eq G reg i]
      _ ≤ ∑ _x ∈ F.part i, α j * d := sum_le_sum deficit
      _ = (X.card:ℝ) * (α j * d) := by rw [sum_const, nsmul_eq_mul, ← side, card_map]
      _ ≤ (L+2) * d * (α j * d) := mul_le_mul_of_nonneg_right order (by positivity)
      _ = _ := by ring
  intro c
  have margin := mul_le_mul_of_nonneg_right (h.margin j lo) dp.le
  have ep := mul_nonneg (a.pos j).le dp.le
  linarith only [margin, load, ep, painted.all C X i side c, bound.error j hi]

end TotalColoring
