import MultiContacts.Pick
import MultiContacts.Trace

/-! Distinct exterior neighbors give a lower bound for the
actual boundary of the whole core after early coloring. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical Division
open scoped Classical
noncomputable section

private theorem to_boundary {U F : Type} [Fintype F] [DecidableEq U] [DecidableEq F] (H : Graph U F)
    (D A : Finset F) (x : U) (S T : Finset U) (out : x ∉ T) (sub : S ⊆ T)
    (keep : H.star D x ⊆ A) :
    ((H.star D x).filter fun e => H.other x e ∈ S) ⊆ H.boundary T ∩ A := by
  intro e he
  obtain ⟨inc,hit⟩ := mem_filter.mp he
  refine mem_inter.mpr ⟨?_,keep inc⟩
  simp only [Graph.boundary,mem_filter,mem_univ,true_and]
  have inside := sub hit
  have side := (H.mem_star.mp inc).2
  unfold Graph.other at inside
  split at inside <;> grind [Graph.Inc]

theorem cut_lower {V E I U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] [DecidableRel G.underlying.Adj] [Fintype F] [DecidableEq U] [DecidableEq F]
    (H : Graph U F) (D A : Finset F) (v : V ↪ U) {d late : ℕ} {t : ℝ} (i : I)
    (vis : Visible G P t d i) (tp : 0 < t)
    (keep : ∀ x, P.exterior x → H.star D (v x) ⊆ A)
    (amount : ∀ x, P.exterior x → ∀ a, 2*t*d ≤ G.edgeTo (P.part a) x →
      t*late/5 ≤ (((H.star D (v x)).filter fun e => H.other (v x) e ∈ (P.part a).map v).card : ℝ)) :
    t*late/8 ≤ (H.boundary ((P.part i ∪ P.part (P.opposite i)).map v) ∩ A).card := by
  obtain ⟨x,hx,high⟩ := vis
  let S := P.part i ∪ P.part (P.opposite i)
  have out : v x ∉ S.map v := by
    simp only [S,mem_map',mem_union]
    exact not_or.mpr ⟨hx i,hx (P.opposite i)⟩
  have side : ∃ a : I, P.part a ⊆ S ∧ 2*t*d ≤ G.edgeTo (P.part a) x := by
    rcases high with h₁ | h₂
    · exact ⟨i,subset_union_left,h₁.trans (G.degreeTo_le_edges _ x)⟩
    · exact ⟨_,subset_union_right,h₂.trans (G.degreeTo_le_edges _ x)⟩
  obtain ⟨a,sub,many⟩ := side
  have step := amount x hx a many
  refine le_trans ?_ (step.trans (Nat.cast_le.mpr (card_le_card
    (to_boundary H D A (v x) _ _ out (map_subset_map.mpr sub) (keep x hx)))))
  linarith only [mul_nonneg tp.le (Nat.cast_nonneg (α := ℝ) late)]

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N p k j : ℕ} {θ z τ : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} [Fintype J] {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

local notation "M" => expanded C G Q
local notation "v" => orig C G N d
local notation "D" => reserved C G Q

variable {r late : ℕ} {t : ℝ} {Y Y₂ : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E)}

local notation "L" => Residual.left C G Q Y₂

variable [DecidableRel G.underlying.Adj]

set_option maxHeartbeats 420000 in
theorem exposed (h : Entry.Reserved R.frame O k N j z) (labels : ShoreLabels R τ)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (i : I) (vis : Visible G P t d i) (test : τ/100 ≤ 2*t)
    (loss : ∀ x, (((M).star (D O ∩ (univ.biUnion Y ∪ univ.biUnion Y₂)) x).card:ℝ) ≤
      2*(d:ℝ)^((7:ℝ)/8))
    (tp : 0 < t) (dp : 0 < d) (size : (late:ℝ) ≤ 2*(20*z)*d)
    (cost : 2*t+(a₁ p z+5) + 2*(d:ℝ)^((7:ℝ)/8) ≤ t*(20*z)*d/10)
    (A : Finset (Edge (activeGraph C G Q) (vertices C G N d) E)) (keep : ∀ x, P.exterior x → (M).star L (v x) ⊆ A) :
    t*late/8 ≤ ((M).boundary ((P.part i ∪ P.part (P.opposite i)).map v) ∩ A).card := by
  apply cut_lower M L A v i vis tp keep
  exact fun x hx a many => survive R h labels pads x hx a many test (loss _) tp dp size cost

end
end MultiTotal.Contacts
