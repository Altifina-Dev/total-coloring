import MultiComparison.Layout
import MultiComparison.Union
import MultiComparison.Fibers
import MultiComparison.Regular
import MultiComparison.Start
import MultiComparison.Numeric

/-! Initial estimates for the same extraction and grouped host.
In the regular-set bound, first work within copies, sum over
the copy tags and finally include the padding vertices. -/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer
open scoped Classical
noncomputable section

variable {V E J C U B : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    [Fintype U] (H : Graph U B)

variable {T H} {c : C} {I : Finset J} {X : Finset V}
    [Fintype B] [DecidableRel H.underlying.Adj]
    {d n N m : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ}
    [Fintype E] [Fintype J] {j : ℕ} {b η : ℝ}
    {Y : H.Extraction T.D n N m α r a β γ} {L : Y.later.Tests}


variable [Fintype C] {θ z : ℝ}

omit [Fintype J] in
theorem Layout.outer (h : T.Layout Y L η θ) (bound : T.n ≤ N*T.D) (small : 2*T.g ≤ β) :
    ∀ S ⊆ P.X \ T.pad, S.card ≤ T.n →
      2*((G.inside S ∩ T.A).card:ℝ) ≤ (1-2*T.g)*T.D*S.card := by
  apply T.outer_union β (fun e he => (h.legal.tags e he).mp (h.real e he)) _ small
  intro c S hs size
  obtain ⟨Z,hz,cover⟩ := h.trace c
  exact Z.outer_gap Y L hz.exterior cover S hs (size.trans bound)

omit [Fintype J] in
theorem Layout.ground (h : T.Layout Y L η θ) (v : T.Values N j b η β)
    (s : Parameters T.μ N j T.g b η θ z β γ) (q : T.Bounds b η θ z) :
    T.Ground j b η := by
  have other (x : V) (hx : x ∈ T.pad) :
      ((G.star (T.A \ T.virtual) x).card:ℝ) ≤ 0.01*T.D := by
    refine (h.other x hx).trans ?_
    have mp : (1:ℝ) ≤ T.μ := by exact_mod_cast s.mp
    rw [div_le_iff₀ (by linarith only [mp])]
    linarith only [mul_le_mul_of_nonneg_right mp (Nat.cast_nonneg (α := ℝ) T.D)]
  have gap := T.regular_gap (h.outer v.size.le s.gap) h.inside other h.ends s.small
  have sparse := T.padding_sparse h.inside other h.ends q.tiny
  have large := T.padding_large q.dp s.mp h.pad h.regular h.other q.large
  obtain ⟨amt,cap,budget⟩ := T.initial_mass q.dp s.mp h.size h.up q.budget
  have dn : T.D ≤ T.n := (Nat.le_mul_of_pos_left _ s.np).trans_eq v.size.symm
  refine ⟨q.dp,dn,s.mp,s.gp,s.small.trans (by norm_num),q.en,q.room,q.loss,q.quant,q.tiny,
    s.en,s.bn,s.many,v.signed.ge,v.links.ge,h.regular,h.legal.mult,gap,h.heavy,h.home,h.pad,
    h.ends,large,sparse,h.real,h.same,amt,cap,h.left,h.right,h.ratio,?_,h.diff,
    fun i _ => T.initial_imbalance q.dp h.total i,budget⟩
  intro x nx nw
  exact (add_le_add ((div_le_iff₀ (Nat.cast_pos.mpr q.dp)).mpr (h.rep x nx nw)) le_rfl).trans q.rep

theorem Layout.inputs (h : T.Layout Y L η θ) (v : T.Values N j b η β)
    (s : Parameters T.μ N j T.g b η θ z β γ) (q : T.Bounds b η θ z)
    (degree : H.delta = T.D) (reg : ∀ x, H.deg x = T.D) (odd : H.OddCuts) :
    T.Ground j b η ∧ T.Original := by
  obtain ⟨low,wide⟩ := v.cost s
  have o := h.ground v s q
  exact ⟨o,(h.geometry v.size.le v.high.ge v.cap.ge low wide s.few).original o
    degree reg (by linarith only [s.gp,s.gap]) odd⟩

end
end MultiTotal.Division.Frame
