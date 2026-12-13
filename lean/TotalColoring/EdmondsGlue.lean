import TotalColoring.EdmondsContract
import TotalColoring.EdmondsJoin

/-! Reassemble perfect matchings using the same edge of the tight cut.
Each retained vertex gets its unique incident edge from its own side. -/

namespace TotalColoring.Edmonds

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {l r : E → V} {w : E → ℝ} {S T : Finset V} {M N : Finset E}

def OnSide (l r : E → V) (w : E → ℝ) (S : Finset V) (M : Finset E) :=
  Perfect (project S ∘ l) (project S ∘ r) (keep l r w S) M

theorem OnSide.pos (h : OnSide l r w S M) {e : E} (he : e ∈ M) :
    0 < w e ∧ (l e ∈ S ∨ r e ∈ S) := by
  have pos := h.1 e he
  unfold keep at pos
  split at pos
  · exact ⟨pos, by assumption⟩
  · exact False.elim (lt_irrefl _ pos)

theorem OnSide.hit (h : OnSide l r w S M) : (M ∩ cross l r S).card = 1 := by
  simpa only [cross_none] using h.2 none

theorem OnSide.vertex (h : OnSide l r w S M) (g : OnSide l r w T N)
    (comp : ∀ x, x ∈ T ↔ x ∉ S) (same : M ∩ cross l r S = N ∩ cross l r S)
    (x : V) (hx : x ∈ S) : ((M ∪ N) ∩ cross l r {x}).card = 1 := by
  have eq : (M ∪ N) ∩ cross l r {x} = M ∩ cross l r {x} := by
    refine le_antisymm ?_ (inter_subset_inter (subset_union_left) (Subset.refl _))
    intro e he
    obtain ⟨hp, hc⟩ := mem_inter.mp he
    refine mem_inter.mpr ⟨?_, hc⟩
    rcases mem_union.mp hp with a | b
    · exact a
    have inS : l e ∈ S ∨ r e ∈ S := by
      simp only [mem_cross, mem_singleton] at hc
      by_cases hl : l e = x
      · exact .inl (hl.symm ▸ hx)
      have hr : r e = x := by tauto
      exact .inr (hr.symm ▸ hx)
    have inT := (g.pos b).2
    rw [comp, comp] at inT
    have hit : e ∈ cross l r S := mem_cross.mpr (by tauto)
    have eh : e ∈ M ∩ cross l r S := same.symm ▸ mem_inter.mpr ⟨b, hit⟩
    exact (mem_inter.mp eh).1
  rw [eq]
  simpa only [cross_some] using h.2 (some ⟨x, hx⟩)

variable [Fintype V]

theorem glue (S : Finset V)
    (a : Decomposes (project S ∘ l) (project S ∘ r) (keep l r w S))
    (b : Decomposes (project Sᶜ ∘ l) (project Sᶜ ∘ r) (keep l r w Sᶜ)) :
    Decomposes l r w := by
  obtain ⟨p, hp, ca⟩ := a
  obtain ⟨q, hq, cb⟩ := b
  have ma (M) (pos : 0 < p M) : OnSide l r w S M := ca M pos
  have mb (N) (pos : 0 < q N) : OnSide l r w Sᶜ N := cb N pos
  have hit (N) (pos : 0 < q N) : (N ∩ cross l r S).card = 1 := by
    simpa only [cross_compl] using (mb N pos).hit
  have common (e) (he : e ∈ cross l r S) :
      keep l r w S e = w e ∧ keep l r w Sᶜ e = w e := by
    simp only [mem_cross] at he
    have h₁ : l e ∈ S ∨ r e ∈ S := by tauto
    have h₂ : l e ∉ S ∨ r e ∉ S := by tauto
    simp [keep, h₁, h₂]
  have apart (e) (he : e ∉ cross l r S) :
      (keep l r w S e = w e ∧ keep l r w Sᶜ e = 0) ∨
      (keep l r w S e = 0 ∧ keep l r w Sᶜ e = w e) := by
    simp only [mem_cross, not_not] at he
    by_cases u : r e ∈ S <;> simp [keep, he, u]
  obtain ⟨t, ht, support⟩ := Edmonds.join hp hq (fun M z => (ma M z).hit) hit common apart
  refine ⟨t, ht, ?_⟩
  intro U pos
  obtain ⟨M, N, hm, hn, same, rfl⟩ := support U pos
  constructor
  · intro e he
    exact (mem_union.mp he).elim (fun h => ((ma M hm).pos h).1) (fun h => ((mb N hn).pos h).1)
  · intro x
    by_cases hx : x ∈ S
    · exact (ma M hm).vertex (mb N hn) (fun _ => mem_compl) same x hx
    · rw [union_comm]
      exact (mb N hn).vertex (ma M hm) (by simp) (by rw [cross_compl, same]) x (mem_compl.mpr hx)

end
end TotalColoring.Edmonds
