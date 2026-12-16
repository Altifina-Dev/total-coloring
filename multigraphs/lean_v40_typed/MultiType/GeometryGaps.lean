import MultiTotalNext.FirstShort

/-! Failure of the missing-pair test. Below the size threshold the
test itself counts the required gaps. Above it the smaller side
sees at most the maximum degree many neighbors per vertex. -/

namespace MultiTotal.Typed

open Finset TotalColoring.Extraction
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableRel G.underlying.Adj] {A B : Finset V} {D : ℕ} {ρ : ℝ}

private theorem gap_cost (bound : G.delta ≤ D) (dis : Disjoint A B) :
    ((B.card:ℝ)-D)*A.card ≤ ((G.gaps A B).card:ℝ) := by
  let miss x := B.filter fun y => x ≠ y ∧ ¬G.underlying.Adj x y
  have count : (∑ x ∈ A, (miss x).card) = (G.gaps A B).card := by
    simp only [miss,Graph.gaps,card_filter,sum_product]
  have low (x) (hx : x ∈ A) : (B.card:ℝ)-D ≤ (miss x).card := by
    have cap : degreeTo G.underlying B x ≤ (D:ℝ) :=
      (G.degreeTo_le_edges B x).trans
        ((G.edgeTo_le_deg B x).trans (Nat.cast_le.mpr ((G.deg_le x).trans bound)))
    have eq : miss x = B.filter fun y => ¬G.underlying.Adj x y := by
      ext y
      simp only [miss,mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h =>
        ⟨h.1,fun e => disjoint_left.mp dis hx (e.symm ▸ h.1),h.2⟩⟩
    have sum : degreeTo G.underlying B x + (miss x).card = (B.card:ℝ) := by
      rw [eq]
      unfold degreeTo
      exact_mod_cast card_filter_add_card_filter_not (s := B) (G.underlying.Adj x)
    linarith only [cap,sum]
  have all := sum_le_sum (s := A) low
  rw [← Nat.cast_sum,count,sum_const,nsmul_eq_mul,mul_comm] at all
  exact all

private theorem broad (bound : G.delta ≤ D) (dis : Disjoint A B)
    (large : 100 ≤ (D:ℝ)*ρ) (pos : 0 < D)
    (low : 0.49*D ≤ (A.card:ℝ)) (high : (1+ρ)*D < (B.card:ℝ)) :
    ρ/3*D^2 < ((G.gaps A B).card:ℝ) := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr pos
  have width : ρ*D ≤ (B.card:ℝ)-D := by linarith only [high]
  have size := mul_le_mul width low (by positivity) (by linarith only [large,high])
  refine lt_of_lt_of_le ?_ (gap_cost bound dis)
  linarith only [size,mul_le_mul_of_nonneg_right large dp.le,dp]

omit [Fintype V] [Fintype E] in
private theorem reverse_gaps : (G.gaps A B).card = (G.gaps B A).card := by
  have swap {S T : Finset V} (z : V × V) (hz : z ∈ G.gaps S T) :
      z.swap ∈ G.gaps T S := by
    obtain ⟨mem,ne,na⟩ := mem_filter.mp hz
    obtain ⟨a,b⟩ := mem_product.mp mem
    exact mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,ne.symm,fun h => na h.symm⟩
  apply card_bij (fun z _ => z.swap)
  · exact fun z hz => swap z hz
  · exact fun _ _ _ _ eq => Prod.swap_injective eq
  · exact fun z hz => ⟨z.swap,swap z hz,Prod.swap_swap z⟩

theorem rejected (bound : G.delta ≤ D) (pos : 0 < D) (large : 100 ≤ (D:ℝ)*ρ)
    (left : 0.49*D ≤ (A.card:ℝ)) (right : 0.49*D ≤ (B.card:ℝ))
    (skip : ((max A.card B.card : ℕ):ℝ) ≤ (1+ρ)*D →
      (if A = B then 2*ρ else ρ)*D^2 < ((G.gaps A B).card:ℝ)) :
    (A = B → A.card < D+2 → 2*ρ*D^2 < ((G.gaps A A).card:ℝ)) ∧
    (Disjoint A B → ρ/3*D^2 < ((G.gaps A B).card:ℝ)) := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr pos
  constructor
  · rintro rfl small
    rw [max_self,ite_eq_left rfl] at skip
    exact skip (by linarith only [large,show (A.card:ℝ) < D+2 by exact_mod_cast small])
  intro dis
  by_cases size : ((max A.card B.card : ℕ):ℝ) ≤ (1+ρ)*D
  · have cost := skip size
    split at cost <;> linarith only [cost,mul_le_mul_of_nonneg_right large dp.le,dp]
  rw [Nat.cast_max,not_le,lt_max_iff] at size
  rcases size with wide | wide
  · rw [reverse_gaps]
    exact broad bound dis.symm large pos right wide
  · exact broad bound dis large pos left wide

end MultiTotal.Typed
