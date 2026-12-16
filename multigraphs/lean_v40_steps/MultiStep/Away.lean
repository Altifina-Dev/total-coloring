import MultiBalance.StripGeometry
import MultiWalk.Actual

/-!
## Actual steps into the live set

The port matching preserves the distinction between ordinary and
paired parts. Each virtual edge lies in a single padding block. Hence
an edge incident to a live vertex has both endpoints active, even
before imposing any degree or expansion conditions on the padding.
-/

namespace MultiTotal.Stage

open Finset Graph Protect TotalColoring.Host Walk
open scoped Classical

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {N d : ℕ} (Q : G.PadGraphs P N d)

local notation "H" => G.padHost P Q

private theorem keep_nonvirtual (e : (G.nonvirtual P N d).EdgeType) :
    keepVertex G P ((H).a (.inl e)) ↔ keepVertex G P ((H).b (.inl e)) := by
  let C := (univ : Finset (H).EdgeType)
  let J : SimpleGraph (G.PadVertex P N d) := ⊥
  let t : ↥C := ⟨.inl e, mem_univ _⟩
  have he : Sum.inl t ∈ baseNames G P Q C J :=
    (base_mem G P Q C J).mpr ⟨t, rfl, rfl⟩
  exact base_keep G P Q C J he

private theorem live_virtual (e : (TotalColoring.Host.join (G.padEmbed P N d) Q).edgeSet) :
    (H).a (.inr e) ∈ live G P N d ↔ (H).b (.inr e) ∈ live G P N d := by
  let A := G.padEmbed P N d
  let K := TotalColoring.Host.join A Q
  obtain ⟨i, x, y, hx, hy, _⟩ := simpleNames_adj K e
  have same : atBlock G P N d ((H).a (.inr e)) = atBlock G P N d ((H).b (.inr e)) := by
    change padIndex A ((simpleNames K).a e) = padIndex A ((simpleNames K).b e)
    rw [← hx, ← hy, padIndex_at A (G.padEmbed_sep P N d),
      padIndex_at A (G.padEmbed_sep P N d)]
  simp only [live, mem_filter, mem_univ, true_and, visible, same]

theorem live_edge {y : G.PadVertex P N d} (hy : y ∈ live G P N d)
    {e : (H).EdgeType} (inc : (H).Inc y e) :
    keepVertex G P ((H).a e) ∧ keepVertex G P ((H).b e) := by
  rcases e with e | e
  · have eq := keep_nonvirtual G P Q e
    rcases inc with h | h
    · have a : keepVertex G P ((H).a (.inl e)) := Or.inl (h.symm ▸ hy)
      exact ⟨a, eq.mp a⟩
    · have b : keepVertex G P ((H).b (.inl e)) := Or.inl (h.symm ▸ hy)
      exact ⟨eq.mpr b, b⟩
  · have eq := live_virtual G P Q e
    rcases inc with h | h
    · have a : (H).a (.inr e) ∈ live G P N d := h.symm ▸ hy
      exact ⟨Or.inl a, Or.inl (eq.mp a)⟩
    · have b : (H).b (.inr e) ∈ live G P N d := h.symm ▸ hy
      exact ⟨Or.inl (eq.mpr b), Or.inl b⟩

private theorem inside_of_mem {W F : Type} [Fintype F] (B : Graph W F) {e : F} {S : Finset W}
    (ha : B.a e ∈ S) (hb : B.b e ∈ S) : e ∈ B.inside S :=
  mem_filter.mpr ⟨mem_univ _, ha, hb⟩

private theorem inc_of_bundle {W F : Type} [Fintype F] (B : Graph W F) {e : F} {x y : W}
    (he : e ∈ B.bundle x y) : B.Inc x e ∧ B.Inc y e :=
  (mem_filter.mp he).2.2

theorem live_star_subset (R : Finset (H).EdgeType) {L : Finset (G.PadVertex P N d)}
    (keep : ∀ x, keepVertex G P x → x ∈ L) {y : G.PadVertex P N d}
    (hy : y ∈ live G P N d) : (H).star R y ⊆ (H).inside L := by
  intro e he
  obtain ⟨a, b⟩ := live_edge G P Q hy (((H).mem_star).mp he).2
  exact inside_of_mem (H) (keep _ a) (keep _ b)

theorem away_bundle (x : G.PadVertex P N d) (hx : ¬ keepVertex G P x)
    (y : G.PadVertex P N d) (hy : y ∈ live G P N d) :
    (H).bundle x y = ∅ := by
  refine eq_empty_of_forall_notMem fun e he => ?_
  obtain ⟨inc, he'⟩ := inc_of_bundle (H) he
  obtain ⟨a, b⟩ := live_edge G P Q hy he'
  rcases inc with h | h
  · exact hx (h ▸ a)
  · exact hx (h ▸ b)

theorem actual_away [DecidableEq (H).EdgeType] (R : Finset (H).EdgeType) (u : ℝ)
    (x : G.PadVertex P N d) (hx : ¬ keepVertex G P x)
    (y : G.PadVertex P N d) (hy : y ∈ live G P N d) :
    actual (H) R u x y = 0 := by
  rw [actual_apply, away_bundle G P Q x hx y hy, inter_empty, card_empty, Nat.cast_zero, zero_div]

end MultiTotal.Stage
