import MultiSplit.Ordinary
import MultiSplit.Edges
import MultiSplit.Patterns
import MultiSplit.CellSparse

/-! Apply the ordinary selection to the complete family of tests. -/

namespace MultiTotal.Division.Plan

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Graph V E} {p k m d N n : ℕ} {s z : ℝ} (P : Plan G J p)

theorem initial {A : Finset E}
    (sc : Scale (2^p) d k N s n) (ready : P.Ready A k z)
    (kp : 0 < k) (even : Even k) (me : Even m) (mk : m ≤ k) :
    ∃ D, P.Initial A D k m N := by
  let a := vertexWeight G P.X P.W P.cell P.side P.lab
  let b := cellWeight G P.X P.W P.cell P.side P.realEdge
  let w := Sum.elim a b
  have sparse (e) (_ : e ∈ P.rest A) : ∑ i, |w i e| ≤ 2*(p:ℝ)+24 := by
    rw [Fintype.sum_sum_type]
    simp only [w,Sum.elim_inl,Sum.elim_inr,a,b]
    linarith only [vertex_bound G P.X P.W P.cell P.side P.lab e,
      cell_sparse G P.X P.W P.cell P.side P.realEdge e]
  have zero (e) (_ : e ∈ P.rest A) (hit : inSet G P.X e) : ∀ i, w i e = 0 := by
    rintro (i|i)
    · exact vertex_zero G P.X P.W P.cell P.side P.lab P.sep P.cells hit i
    · exact cell_zero G P.X P.W P.cell P.side P.realEdge P.cells e hit i
  have cap (x) : (G.star (P.rest A) x).card ≤ k :=
    (card_le_card (star_sub G sdiff_subset x)).trans (ready.bound x)
  have full (x) (hx : x ∈ P.X) : (G.star (P.rest A) x).card = k :=
    (P.in_X A hx).trans (ready.regular x (.inl hx))
  have card : Scale (Fintype.card (Pattern p)) d k N s n := by rwa [patterns]
  obtain ⟨D,sub,fixed,h,classes,inside⟩ :=
    ordinary G card cap P.X full P.lab w (by positivity) sparse zero kp even me mk
  rw [show 4*(2*(p:ℝ)+24)+1 = a₀ p by unfold a₀; ring] at h
  refine ⟨D,sub,fixed,fun x hx => P.cl_error x (classes x hx),?_,?_,
    fun i => h (.inl (.inr (.inr i))),?_,inside⟩
  · intro x hx j
    have q := h (.inl (.inr (.inl (x,j))))
    simp only [w,Sum.elim_inl,a,vertex_class G P.X P.W P.cell P.side P.lab _ hx j] at q
    exact q
  · intro x hx
    have q := h (.inl (.inl x))
    simp only [w,Sum.elim_inl,a,vertex_degree G P.X P.W P.cell P.side P.lab _ hx] at q
    exact q
  · intro t
    have q := h (.inr t)
    simp only [w,Sum.elim_inr,b,cell_count] at q
    exact q

end
end MultiTotal.Division.Plan
